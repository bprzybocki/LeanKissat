import LeanKissat.Proofs.Analysis
import LeanKissat.Proofs.FailedLit
import LeanKissat.Proofs.Loop
import LeanKissat.Proofs.Eager
import LeanKissat.Proofs.OtfsStep
import LeanKissat.Proofs.SizesAnalyze

/-!
# Conflict analysis (`analyze`)
-/

namespace LeanKissat
namespace Solver
open Arena

/-- `clearBitsUp` for any analysis bit: frame and cleared bits. -/
theorem clearBitsUp_gen (v : U32Vec) (b : UInt8) (hb : AnaBit b) (n : Nat) :
    ∀ (s : Solver) (k : Nat),
    AF (s.clearBitsUp v b k n) s ∧ anaSide (s.clearBitsUp v b k n) = anaSide s ∧
    (∀ i, (s.clearBitsUp v b k n).abit i b = true → s.abit i b = true ∧ ∀ j, k ≤ j → j < n → v.get! j ≠ i) ∧
    (∀ i c, c ≠ b → AnaBit c → (s.clearBitsUp v b k n).abit i c = s.abit i c) := by
  have hbin : b &&& ABits.binary = 0 := by rcases hb with rfl | rfl | rfl | rfl <;> decide
  intro s k
  fun_induction clearBitsUp s v b k n with
  | case1 s k hk ih =>
    have f := setABit_af s (v.get! k) b false hbin
    obtain ⟨a1, a2, a3, a4⟩ := ih
    by_cases hsz : (v.get! k).toNat < s.asg.aBits.size
    · have hab : ∀ i c, AnaBit c → (s.setABit (v.get! k) b false).abit i c =
          if v.get! k = i ∧ b = c then false else s.abit i c :=
        fun i c hc => setABit_abit' s _ i b c false hsz hb hc
      refine ⟨a1.trans f, by rw [a2]; rfl, fun i hi => ?_, fun i c hc hc' => ?_⟩
      · obtain ⟨h1, h2⟩ := a3 i hi
        rw [hab i _ hb] at h1
        by_cases e : v.get! k = i
        · simp [e] at h1
        · simp [e] at h1
          refine ⟨h1, fun j hj1 hj2 => ?_⟩
          by_cases ej : j = k
          · subst ej; exact e
          · exact h2 j (by omega) hj2
      · rw [a4 i c hc hc', hab i c hc']
        simp [Ne.symm hc]
    · have hsame : ∀ i c, (s.setABit (v.get! k) b false).abit i c = s.abit i c := by
        intro i c
        unfold abit abits
        rw [setABit_bits]
        congr 1
        rw [ite_eq_right (fun h => hsz h.2)]
      refine ⟨a1.trans f, by rw [a2]; rfl, fun i hi => ?_, fun i c hc hc' => by rw [a4 i c hc hc', hsame]⟩
      obtain ⟨h1, h2⟩ := a3 i hi
      rw [hsame] at h1
      refine ⟨h1, fun j hj1 hj2 => ?_⟩
      by_cases ej : j = k
      · subst ej
        intro e
        apply hsz
        have : s.abit i b = true := h1
        unfold abit abits at this
        rw [e]
        apply Classical.byContradiction
        intro hn
        rw [ByteArray.get!_oob _ _ hn] at this
        simp at this
      · exact h2 j (by omega) hj2
  | case2 s k hk =>
    exact ⟨AF.refl _, rfl, fun i hi => ⟨hi, fun j hj1 hj2 => absurd hj2 (by omega)⟩, fun _ _ _ _ => rfl⟩

/-- Resetting an analysis bit through a stack recording all its variables clears it. -/
theorem clearByList (s : Solver) (v : U32Vec) (b : UInt8) (hb : AnaBit b)
    (hv : ∀ i, s.abit i b = true → i ∈ v.view) :
    AF (s.clearBitsUp v b 0 v.size) s ∧ anaSide (s.clearBitsUp v b 0 v.size) = anaSide s ∧
    (∀ i, (s.clearBitsUp v b 0 v.size).abit i b = false) ∧
    (∀ i c, c ≠ b → AnaBit c → (s.clearBitsUp v b 0 v.size).abit i c = s.abit i c) := by
  obtain ⟨a1, a2, a3, a4⟩ := clearBitsUp_gen v b hb v.size s 0
  refine ⟨a1, a2, fun i => ?_, a4⟩
  cases e : (s.clearBitsUp v b 0 v.size).abit i b
  · rfl
  · exfalso
    obtain ⟨h1, h2⟩ := a3 i e
    obtain ⟨j, hj, hji⟩ := U32Vec.mem_view_pos _ _ (hv i h1)
    exact h2 j (Nat.zero_le _) hj hji

theorem resetOnlyAnalyzed_size (s : Solver) : s.resetOnlyAnalyzedLiterals.analyzed.size = 0 := by
  simp [resetOnlyAnalyzedLiterals, U32Vec.clear, U32Vec.size_shrink]

theorem resetOnlyAnalyzed_spec (s : Solver) (hl : Listed s) :
    AF s.resetOnlyAnalyzedLiterals s ∧ (∀ i, s.resetOnlyAnalyzedLiterals.isAnalyzed i = false) ∧
    (∀ i c, c ≠ ABits.analyzed → AnaBit c → s.resetOnlyAnalyzedLiterals.abit i c = s.abit i c) ∧
    s.resetOnlyAnalyzedLiterals.clause = s.clause := by
  obtain ⟨a1, a2, a3, a4⟩ := clearByList s s.analyzed ABits.analyzed anaBit_analyzed
    (fun i hi => by have := hl _ anaBit_analyzed i hi; simpa [anaList] using this)
  have hcl : (s.clearBitsUp s.analyzed ABits.analyzed 0 s.analyzed.size).clause = s.clause := by
    have := a2; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  exact ⟨AF.trans_left a1 af_rfl, a3, a4, hcl⟩

theorem resetRemovable_spec (s : Solver) (hl : Listed s) :
    AF s.resetRemovable s ∧ (∀ i, s.resetRemovable.isRem i = false) ∧
    (∀ i c, c ≠ ABits.removable → AnaBit c → s.resetRemovable.abit i c = s.abit i c) ∧
    s.resetRemovable.clause = s.clause ∧ s.resetRemovable.analyzed = s.analyzed ∧
    s.resetRemovable.poisoned = s.poisoned ∧ s.resetRemovable.shrinkable = s.shrinkable ∧
    s.resetRemovable.levels = s.levels := by
  obtain ⟨a1, a2, a3, a4⟩ := clearByList s s.removable ABits.removable anaBit_removable
    (fun i hi => by
      have := hl _ anaBit_removable i hi
      simpa [anaList, show ABits.removable ≠ ABits.analyzed by decide, show ABits.removable ≠ ABits.poisoned by decide]
        using this)
  have := a2; simp only [anaSide, Prod.mk.injEq] at this
  exact ⟨AF.trans_left a1 af_rfl, a3, a4, this.1, this.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.2.1⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-! ### Bumping keeps the decision structures -/

theorem isActive_actF (s : Solver) (x : UInt32) : s.isActive x = actF s.flags x.toNat := rfl

theorem foldl_mtf_ok {G : UInt32 → Prop} (act : UInt32 → Bool) (val : UInt32 → Bool)
    (hG : ∀ x, act x = true → G x) : ∀ (L : List (UInt32 × UInt32)) (q : Queue), Queue.QOK G q →
    Queue.QOK G (L.foldl (fun q x => if act x.1 then q.moveToFrontP x.1 (val x.1) else q) q) ∧
      (L.foldl (fun q x => if act x.1 then q.moveToFrontP x.1 (val x.1) else q) q).prev.size = q.prev.size ∧
      (L.foldl (fun q x => if act x.1 then q.moveToFrontP x.1 (val x.1) else q) q).next.size = q.next.size := by
  intro L
  induction L with
  | nil => intro q h; exact ⟨h, rfl, rfl⟩
  | cons x L ih =>
    intro q h
    simp only [List.foldl]
    by_cases hx : act x.1 = true
    · rw [ite_eq_left hx]
      obtain ⟨m1, m2⟩ := Queue.moveToFrontP_sizes q x.1 (val x.1)
      obtain ⟨k1, k2, k3⟩ := ih _ (Queue.moveToFrontP_ok h (hG _ hx) _)
      exact ⟨k1, k2.trans m1, k3.trans m2⟩
    · rw [ite_eq_right hx]; exact ih q h

theorem foldl_mtf_qva {A : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} (act : UInt32 → Bool)
    (val : UInt32 → Bool) (hG : ∀ x, act x = true → x.toNat < n ∧ A x.toNat = true)
    (hval : ∀ x, act x = true → x.toNat < 2 ^ 31 → val x = S x.toNat) : ∀ (L : List (UInt32 × UInt32)) (q : Queue),
    Queue.QVA A n S stb q →
      Queue.QVA A n S stb (L.foldl (fun q x => if act x.1 then q.moveToFrontP x.1 (val x.1) else q) q) := by
  intro L
  induction L with
  | nil => intro q h; exact h
  | cons x L ih =>
    intro q h
    simp only [List.foldl]
    by_cases hx : act x.1 = true
    · rw [ite_eq_left hx]
      exact ih _ (h.moveToFrontP (hG _ hx).1 (hG _ hx).2 (hval _ hx (h.small (hG _ hx).1 (hG _ hx).2)))
    · rw [ite_eq_right hx]; exact ih q h

theorem foldl_mtf_ssize (act : UInt32 → Bool) (val : UInt32 → Bool) : ∀ (L : List (UInt32 × UInt32)) (q : Queue),
    (L.foldl (fun q x => if act x.1 then q.moveToFrontP x.1 (val x.1) else q) q).stamps.size = q.stamps.size := by
  intro L
  induction L with
  | nil => intro q; rfl
  | cons x L ih =>
    intro q
    simp only [List.foldl]
    by_cases hx : act x.1 = true
    · rw [ite_eq_left hx, ih, Queue.moveToFrontP_ssize]
    · rw [ite_eq_right hx]; exact ih q

theorem dec_of_queue {f : U32Vec} {a : Asg} {n : Nat} {q q' : Queue} {h : Heap} {st : Bool}
    (hd : DecF f a n q h st) (hq : Queue.QOK (goodV f a n) q') (hp : q'.prev.size = q.prev.size)
    (hn : q'.next.size = q.next.size) (hl : Queue.QVA (actF f) n (asgF a) st q')
    (hs : q'.stamps.size = q.stamps.size) : DecF f a n q' h st :=
  ⟨hq, by rw [hp, hn]; exact hd.qsize, hd.wf, hd.hsize, hd.hvars, hd.sound, hd.complete, hl,
    by rw [hs, hp]; exact hd.ssize⟩

/-- `value (LIT i) != 0` is `asgF` on a variable index below `2^31`. -/
theorem value_asgF (s : Solver) (x : UInt32) (h : x.toNat < 2 ^ 31) :
    (s.value (LIT x) != 0) = asgF s.asg x.toNat := by
  unfold value asgF; rw [Queue.lit_toNat x h]

/-- The heap facts kept by score bumping. -/
def HOK (n : Nat) (h0 h : Heap) : Prop := Heap.WF h ∧ n ≤ h.pos.size ∧ h.vars ≤ n ∧ h.cont = h0.cont

theorem rescalePair_hok {n : Nat} {h0 h : Heap} (hh : HOK n h0 h) (f : Float) : HOK n h0 (rescalePair h f).1 := by
  unfold rescalePair
  dsimp only
  obtain ⟨e1, e2, e3, _⟩ := Heap.rescale_eq h (1.0 / (if h.maxScore < f then f else h.maxScore))
  exact ⟨Heap.WF.of_eq e1 e2 e3 hh.1, by rw [e2]; exact hh.2.1, by rw [e3]; exact hh.2.2.1,
    by rw [Heap.cont_of_eq e2 e3]; exact hh.2.2.2⟩

theorem bumpVarPair_hok {n : Nat} {h0 h : Heap} (hh : HOK n h0 h) (f : Float) {idx : UInt32}
    (hi : idx.toNat < n) : HOK n h0 (bumpVarPair h f idx).1 := by
  unfold bumpVarPair
  dsimp only
  obtain ⟨u1, u2, _, _, _, u6, u7⟩ := Heap.update_spec h hh.1 idx (h.getScore idx + f)
    (by have := hh.2.1; omega)
  have h1 : HOK n h0 (h.update idx (h.getScore idx + f)) :=
    ⟨u1, by rw [u2]; exact hh.2.1, by have := hh.2.2.1; omega, by funext v; rw [u6]; exact congrFun hh.2.2.2 v⟩
  split
  · exact rescalePair_hok h1 f
  · exact h1

theorem bumpScoresLoop_hok (s : Solver) {n : Nat} (hb : ∀ x, s.isActive x = true → x.toNat < n) (h0 : Heap)
    (m : Nat) : ∀ k i (h : Heap) (f : Float), m - i = k → HOK n h0 h → HOK n h0 (s.bumpScoresLoop h f i m).1 := by
  intro k
  induction k with
  | zero =>
    intro i h f hk hh
    unfold bumpScoresLoop
    rw [dite_eq_right (by omega)]; exact hh
  | succ k ih =>
    intro i h f hk hh
    unfold bumpScoresLoop
    rw [dite_eq_left (by omega)]
    dsimp only
    have key : ∀ p : Heap × Float, HOK n h0 p.1 → HOK n h0 (s.bumpScoresLoop p.1 p.2 (i + 1) m).1 :=
      fun p hp => ih (i + 1) p.1 p.2 (by omega) hp
    apply key
    split
    · rename_i ha; exact bumpVarPair_hok hh f (hb _ ha)
    · exact hh

theorem bumpIncPair_hok {n : Nat} {h0 h : Heap} (hh : HOK n h0 h) (d : Nat) (f : Float) :
    HOK n h0 (bumpIncPair d h f).1 := by
  unfold bumpIncPair
  dsimp only
  split
  · exact rescalePair_hok hh _
  · exact hh

/-- Bumping the analyzed variables keeps the decision structures. -/
theorem bumpAnalyzed_dec {s : Solver} {n : Nat} (hA : ActF s.flags s.asg n)
    (hd : DecF s.flags s.asg n s.queue s.scores s.stable) :
    DecF s.flags s.asg n s.bumpAnalyzedP.queue s.bumpAnalyzedP.scores s.stable := by
  have hb : ∀ x, s.isActive x = true → x.toNat < n := fun x hx => hA.bound _ hx
  unfold bumpAnalyzedP
  split
  · have hG : ∀ x, s.isActive x = true → goodV s.flags s.asg n x := fun x hx =>
      ⟨hb x hx, by unfold nvF; rw [← isActive_actF, hx]; rfl⟩
    unfold moveAnalyzedToFrontP
    dsimp only
    rw [← Array.foldl_toList]
    refine dec_of_queue hd ?_ ?_ ?_ ?_ ?_
    · exact (foldl_mtf_ok s.isActive (fun i => s.value (LIT i) != 0) hG _ _ hd.queue).1
    · exact (foldl_mtf_ok s.isActive (fun i => s.value (LIT i) != 0) hG _ _ hd.queue).2.1
    · exact (foldl_mtf_ok s.isActive (fun i => s.value (LIT i) != 0) hG _ _ hd.queue).2.2
    · exact foldl_mtf_qva s.isActive (fun i => s.value (LIT i) != 0) (fun x hx => ⟨hb x hx, hx⟩)
        (fun x _ h31 => value_asgF s x h31) _ _ hd.vq
    · exact foldl_mtf_ssize s.isActive (fun i => s.value (LIT i) != 0) _ _
  · unfold bumpAnalyzedVariableScores
    dsimp only
    have h1 := bumpScoresLoop_hok { s with scores := {} } hb s.scores s.analyzed.size _ 0 s.scores s.scinc rfl
      ⟨hd.wf, hd.hsize, hd.hvars, rfl⟩
    have h2 := bumpIncPair_hok h1 s.options.decay
      ({ s with scores := {} }.bumpScoresLoop s.scores s.scinc 0 s.analyzed.size).2
    generalize (bumpIncPair s.options.decay ({ s with scores := {} }.bumpScoresLoop s.scores s.scinc 0
      s.analyzed.size).1 ({ s with scores := {} }.bumpScoresLoop s.scores s.scinc 0 s.analyzed.size).2).1 = H at h2
    obtain ⟨w1, w2, w3, w4⟩ := h2
    refine ⟨hd.queue, hd.qsize, w1, w2, w3, fun v hv => hd.sound v (by rw [← w4]; exact hv),
      fun hst v hv ha hu => by rw [w4]; exact hd.complete hst v hv ha hu, hd.vq, hd.ssize⟩

theorem bumpAnalyzed_cases (s : Solver) :
    (∃ q, s.bumpAnalyzedP = { s with queue := q }) ∨ (∃ h f, s.bumpAnalyzedP = { s with scores := h, scinc := f }) := by
  unfold bumpAnalyzedP
  split
  · left; exact ⟨_, rfl⟩
  · right; exact ⟨_, _, rfl⟩

theorem bumpAnalyzed_frame (s : Solver) :
    AF s.bumpAnalyzedP { s with queue := s.bumpAnalyzedP.queue, scores := s.bumpAnalyzedP.scores } ∧ anaSide s.bumpAnalyzedP = anaSide s ∧ (∀ i b, s.bumpAnalyzedP.abit i b = s.abit i b) ∧
    Same s.bumpAnalyzedP s := by
  rcases bumpAnalyzed_cases s with ⟨q, e⟩ | ⟨h, f, e⟩
  · rw [e]; exact ⟨af_rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [e]; exact ⟨af_rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem finishAnalysis_spec (s : Solver) (hl : Listed s) :
    AF s.finishAnalysisP { s with queue := s.finishAnalysisP.queue, scores := s.finishAnalysisP.scores } ∧ (∀ i, s.finishAnalysisP.isAnalyzed i = false) ∧
    (∀ i c, c ≠ ABits.analyzed → AnaBit c → s.finishAnalysisP.abit i c = s.abit i c) ∧
    s.finishAnalysisP.clause = s.clause ∧ (anaSide s.finishAnalysisP).2.2 = (anaSide s).2.2 ∧
    s.finishAnalysisP.propagate = s.propagate := by
  unfold finishAnalysisP
  split
  · have hq : AF (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s)
        { s with queue := (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s).queue, scores := (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s).scores } ∧
        anaSide (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s) = anaSide s ∧
        (∀ i b, (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s).abit i b = s.abit i b) := by
      split
      · obtain ⟨a, b, c, _⟩ := bumpAnalyzed_frame s; exact ⟨a, b, c⟩
      · exact ⟨af_rfl, rfl, fun _ _ => rfl⟩
    obtain ⟨q1, q2, q3⟩ := hq
    generalize (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s) = s1 at q1 q2 q3
    have hl1 : Listed s1 := Listed.of_le hl (fun i b _ h => by rw [← q3]; exact h) (by rw [anaRest_of_ana q2])
    obtain ⟨r1, r2, r3, r4⟩ := resetOnlyAnalyzed_spec s1 hl1
    have hcl1 : s1.clause = s.clause := by have := q2; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
    refine ⟨by rw [r1.queue, r1.scores]; exact r1.trans q1, r2, fun i c hc hc' => by rw [r3 i c hc hc', q3],
      by rw [r4, hcl1], ?_, by rw [r1.propagate, q1.propagate]⟩
    have e : (anaSide s1.resetOnlyAnalyzedLiterals).2.2 = (anaSide s1).2.2 := by
      have := (clearBitsUp_gen s1.analyzed ABits.analyzed anaBit_analyzed s1.analyzed.size s1 0).2.1
      show (anaSide (s1.clearBitsUp s1.analyzed ABits.analyzed 0 s1.analyzed.size)).2.2 = _
      rw [this]
    rw [e, q2]
  · rename_i h0
    have hsz : s.analyzed.size = 0 := by simpa using h0
    refine ⟨af_rfl, fun i => ?_, fun _ _ _ _ => rfl, rfl, rfl, rfl⟩
    cases e : s.isAnalyzed i
    · rfl
    · exfalso
      have := hl _ anaBit_analyzed i e
      simp [anaList] at this
      have hv : s.analyzed.view = [] := List.eq_nil_of_length_eq_zero (by simp [hsz])
      rw [hv] at this; simp at this

theorem finishAnalysis_dec {s : Solver} {n : Nat} (hA : ActF s.flags s.asg n)
    (hd : DecF s.flags s.asg n s.queue s.scores s.stable) :
    DecF s.flags s.asg n s.finishAnalysisP.queue s.finishAnalysisP.scores s.stable := by
  unfold finishAnalysisP
  split
  · have hq : DecF s.flags s.asg n (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s).queue
        (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s).scores s.stable := by
      split
      · exact bumpAnalyzed_dec hA hd
      · exact hd
    generalize (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s) = s1 at hq
    have e := (clearBitsUp_gen s1.analyzed ABits.analyzed anaBit_analyzed s1.analyzed.size s1 0).1
    show DecF _ _ _ (s1.clearBitsUp s1.analyzed ABits.analyzed 0 s1.analyzed.size).queue
      (s1.clearBitsUp s1.analyzed ABits.analyzed 0 s1.analyzed.size).scores _
    rw [e.queue, e.scores]; exact hq
  · exact hd

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The analysis result (unless flagged): invariants, clean bookkeeping except `analyzed` marks. -/
structure AOut (Φ : (Nat → Bool) → Prop) (s0 t : Solver) : Prop where
  inv : SInv Φ t
  invS : ∀ c, t.InDB c → t.InvS c
  listed : Listed t
  others : ∀ i b, (b = ABits.poisoned ∨ b = ABits.removable ∨ b = ABits.shrinkable) → t.abit i b = false
  clauseEmpty : t.clause.size = 0
  incons : Flg t = Flg s0
  mono : IrrMono s0 t
  marks : t.marks = s0.marks
  ll : LLOK s0 → LLOK t
  refs : ∀ r ∈ s0.refsL, r ∈ t.refsL
  act : ActInv s0 → ActInv t
  x : XInv s0 → XInv t
  stable : t.stable = s0.stable
  /-- `reset_levels` -/
  levelsEmpty : t.levels.size = 0
  shrinkEmpty : t.shrinkable.size = 0
  /-- the array sizes -/
  sz : SzMono t s0

/-- Resetting after learning. -/
theorem zeroUsed_size (levels : U32Vec) (n : Nat) : ∀ (fu : U32Vec) (i : Nat),
    (zeroUsed levels fu i n).size = fu.size := by
  intro fu i
  fun_induction zeroUsed levels fu i n with
  | case1 fu i hi ih => rw [ih]; simp
  | case2 => rfl

/-- `zeroUsed` keeps a nonzero counter only off the cleared levels. -/
theorem zeroUsed_get (levels : U32Vec) (n v : Nat) : ∀ (fu : U32Vec) (i : Nat),
    (zeroUsed levels fu i n).get! v ≠ 0 → fu.get! v ≠ 0 ∧ ∀ j, i ≤ j → j < n → (levels.get! j).toNat ≠ v := by
  intro fu i
  fun_induction zeroUsed levels fu i n with
  | case1 fu i hi ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih h
    rw [U32Vec.get!_set!] at h1
    split at h1
    · exact absurd rfl h1
    · rename_i hne
      refine ⟨h1, fun j hj1 hj2 => ?_⟩
      by_cases e : j = i
      · subst e
        intro e'
        refine hne ⟨e', Classical.byContradiction fun hv => h1 ?_⟩
        rw [U32Vec.get!_eq, dite_eq_right hv]
      · exact h2 j (by omega) hj2
  | case2 => intro h; exact ⟨h, fun j hj1 hj2 => by omega⟩

/-- `reset_levels` clears every counted level, so no counter stays nonzero. -/
theorem resetLevels_usedIn (s : Solver) (h : s.UsedIn) : s.resetLevels.UsedIn := by
  intro v hv
  exfalso
  obtain ⟨h1, h2⟩ := zeroUsed_get s.levels s.levels.size v s.frameUsed 0 hv
  obtain ⟨y, hy, e⟩ := List.mem_map.mp (h v h1)
  obtain ⟨j, hj, hjy⟩ := mem_view_pos _ _ hy
  exact h2 j (Nat.zero_le _) hj (by rw [hjy, e])

theorem resetLevels_af (s : Solver) : AF s.resetLevels s :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, Arena.Same.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    zeroUsed_size _ _ _ _, resetLevels_usedIn s, rfl, rfl⟩, fun _ _ => rfl⟩

theorem resetLevels_levels (s : Solver) : s.resetLevels.levels.size = 0 := by
  unfold resetLevels; simp [U32Vec.clear, U32Vec.size_shrink]

theorem resetAnalysis_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (hinv : ∀ c, s.InDB c → s.InvS c)
    (hl : Listed s) (hother : ∀ i b, (b = ABits.poisoned ∨ b = ABits.shrinkable) → s.abit i b = false)
    (hse : s.shrinkable.size = 0) :
    AOut Φ s s.resetAnalysisButNotAnalyzedLiterals ∧
    (∀ i, s.resetAnalysisButNotAnalyzedLiterals.isAnalyzed i = s.isAnalyzed i) ∧
    s.resetAnalysisButNotAnalyzedLiterals.analyzed = s.analyzed ∧
    AF s.resetAnalysisButNotAnalyzedLiterals s := by
  obtain ⟨r1, r2, r3, _, r5, r6, r7, _⟩ := resetRemovable_spec s hl
  unfold resetAnalysisButNotAnalyzedLiterals
  generalize s.resetRemovable = s1 at r1 r2 r3 r5 r6 r7
  have e : AF ({ s1.resetLevels with clause := s1.resetLevels.clause.clear } : Solver) s1 :=
    AF.trans (b := s1.resetLevels) af_rfl (resetLevels_af s1)
  have hab : ∀ i b, ({ s1.resetLevels with clause := s1.resetLevels.clause.clear } : Solver).abit i b = s1.abit i b := by
    intro i b; unfold resetLevels; rfl
  have hana2 : ({ s1.resetLevels with clause := s1.resetLevels.clause.clear } : Solver).analyzed = s1.analyzed := by
    unfold resetLevels; rfl
  have hcl2 : ({ s1.resetLevels with clause := s1.resetLevels.clause.clear } : Solver).clause.size = 0 := by
    unfold resetLevels; simp [U32Vec.clear, U32Vec.size_shrink]
  have hlv2 : ({ s1.resetLevels with clause := s1.resetLevels.clause.clear } : Solver).levels.size = 0 :=
    resetLevels_levels s1
  have hsh2 : ({ s1.resetLevels with clause := s1.resetLevels.clause.clear } : Solver).shrinkable = s1.shrinkable := by
    unfold resetLevels; rfl
  generalize ({ s1.resetLevels with clause := s1.resetLevels.clause.clear } : Solver) = s2 at e hab hana2 hcl2 hlv2 hsh2
  have hAF : AF s2 s := e.trans r1
  have hbit : ∀ i b, AnaBit b → b ≠ ABits.removable → s2.abit i b = s.abit i b := by
    intro i b hb hne; rw [hab, r3 i b hne hb]
  have hrem : ∀ i, s2.abit i ABits.removable = false := by intro i; rw [hab]; exact r2 i
  refine ⟨⟨hAF.sinv hs, fun c hc => ?_, ?_, fun i b hb' => ?_, hcl2, hAF.flg, hAF.irrMono, hAF.marks, fun hl => hl.congr hAF.ll hAF.refsL,
    fun r hr => by rw [hAF.refsL]; exact hr, ActInv.of_key hAF.actKey, XInv.of_af hAF, hAF.stable, hlv2, by rw [hsh2, r7]; exact hse,
    hAF.sz⟩,
    fun i => hbit i _ anaBit_analyzed (by decide),
    by rw [hana2, r5], hAF⟩
  · unfold InvS; rw [hAF.invSAt, hAF.propagate]; exact hinv c ((hAF.inDB c).mp hc)
  · intro b hb i hi
    rcases hb with rfl | rfl | rfl | rfl
    · rw [hbit i _ anaBit_analyzed (by decide)] at hi
      have := hl _ anaBit_analyzed i hi
      simpa [anaList, hana2, r5] using this
    · rw [hbit i _ anaBit_poisoned (by decide), hother i _ (Or.inl rfl)] at hi; exact absurd hi (by simp)
    · rw [hrem] at hi; exact absurd hi (by simp)
    · rw [hbit i _ anaBit_shrinkable (by decide), hother i _ (Or.inr rfl)] at hi; exact absurd hi (by simp)
  · rcases hb' with rfl | rfl | rfl
    · rw [hbit i _ anaBit_poisoned (by decide)]; exact hother i _ (Or.inl rfl)
    · exact hrem i
    · rw [hbit i _ anaBit_shrinkable (by decide)]; exact hother i _ (Or.inr rfl)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem resetAnalysis_flags (s : Solver) :
    s.resetAnalysisButNotAnalyzedLiterals.overflowed = s.overflowed ∧
    s.resetAnalysisButNotAnalyzedLiterals.outOfResources = s.outOfResources := by
  have := (clearBitsUp_gen s.removable ABits.removable anaBit_removable s.removable.size s 0).2.1
  simp only [anaSide, Prod.mk.injEq] at this
  unfold resetAnalysisButNotAnalyzedLiterals resetRemovable resetLevels
  exact ⟨this.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem AF.qkey {s t : Solver} (h : AF t s) : QKey t = QKey s := by
  unfold QKey; rw [h.act, h.vars, h.queue]

theorem resetAnalysis_qkey (s : Solver) : QKey s.resetAnalysisButNotAnalyzedLiterals = QKey s := by
  have a1 := (clearBitsUp_gen s.removable ABits.removable anaBit_removable s.removable.size s 0).1
  unfold resetAnalysisButNotAnalyzedLiterals resetRemovable
  exact (resetLevels_af _).qkey.trans a1.qkey

/-! ### `analyze_reason_side_literals` (`bumpreasons`) -/

/-- What bumping reason-side literals preserves: everything but `analyzed`, its bits,
  the statistics and the delay counter. -/
structure BRInv (s t : Solver) : Prop where
  af : AF t s
  clause : t.clause = s.clause
  bits : ∀ i c, c ≠ ABits.analyzed → AnaBit c → t.abit i c = s.abit i c
  poisoned : t.poisoned = s.poisoned
  removable : t.removable = s.removable
  shrinkable : t.shrinkable = s.shrinkable
  listed : Listed t

theorem setABit_analyzed_other (s : Solver) (idx i : UInt32) (on : Bool) (c : UInt8) (hc : c ≠ ABits.analyzed)
    (hb : AnaBit c) : (s.setABit idx ABits.analyzed on).abit i c = s.abit i c := by
  by_cases hsz : idx.toNat < s.asg.aBits.size
  · rw [abit_setABit s idx i _ c on hsz]
    · have : ¬ (idx = i ∧ ABits.analyzed = c) := fun h => hc h.2.symm
      simp [this]
    · rcases hb with rfl | rfl | rfl | rfl
      · exact absurd rfl hc
      all_goals exact Or.inr ⟨by decide, by decide⟩
  · unfold abit abits; rw [setABit_bits]; simp [hsz]

theorem setABit_analyzed_true (s : Solver) (idx i : UInt32) (h : (s.setABit idx ABits.analyzed true).abit i ABits.analyzed = true) :
    idx = i ∨ s.abit i ABits.analyzed = true := by
  by_cases hsz : idx.toNat < s.asg.aBits.size
  · rw [abit_setABit s idx i _ _ true hsz (Or.inl ⟨rfl, by decide⟩)] at h
    by_cases e : idx = i
    · exact Or.inl e
    · simp [e] at h; exact Or.inr h
  · unfold abit abits at h ⊢; rw [setABit_bits] at h; simp [hsz] at h; exact Or.inr (by simpa using h)

theorem setABit_analyzed_false (s : Solver) (idx i : UInt32) (h : (s.setABit idx ABits.analyzed false).abit i ABits.analyzed = true) :
    idx ≠ i ∧ s.abit i ABits.analyzed = true := by
  by_cases hsz : idx.toNat < s.asg.aBits.size
  · rw [abit_setABit s idx i _ _ false hsz (Or.inl ⟨rfl, by decide⟩)] at h
    by_cases e : idx = i
    · simp [e] at h
    · simp [e] at h; exact ⟨e, h⟩
  · have h' := h
    unfold abit abits at h'; rw [setABit_bits] at h'; simp [hsz] at h'
    refine ⟨fun e => ?_, by unfold abit abits; simpa using h'⟩
    subst e
    have : s.asg.aBits.get! idx.toNat = 0 := by
      unfold ByteArray.get!; simp [hsz]; rfl
    rw [this] at h'; simp at h'

theorem BRInv.refl (s : Solver) (h : Listed s) : BRInv s s :=
  ⟨AF.refl _, rfl, fun _ _ _ _ => rfl, rfl, rfl, rfl, h⟩

theorem BRInv.quiet {s t u : Solver} (h : BRInv s t) (e1 : AF u t) (e2 : u.clause = t.clause)
    (e3 : u.asg = t.asg) (e4 : anaSide u = anaSide t) : BRInv s u := by
  have e4' := e4; simp only [anaSide, Prod.mk.injEq] at e4'
  refine ⟨e1.trans h.af, e2.trans h.clause, fun i c hc hb => ?_, e4'.2.2.2.1.trans h.poisoned,
    e4'.2.2.1.trans h.removable, e4'.2.2.2.2.1.trans h.shrinkable, ?_⟩
  · unfold abit abits; rw [e3]; exact h.bits i c hc hb
  · intro c hc i hi
    unfold abit abits at hi; rw [e3] at hi
    have := h.listed c hc i hi
    unfold anaList at this ⊢; rw [e4'.2.1, e4'.2.2.1, e4'.2.2.2.1, e4'.2.2.2.2.1]; exact this

theorem BRInv.push {s t : Solver} (h : BRInv s t) (idx : UInt32) : BRInv s (t.pushAnalyzed idx) := by
  refine ⟨(pushAnalyzed_af t idx).trans h.af, h.clause, fun i c hc hb => ?_, h.poisoned, h.removable,
    h.shrinkable, ?_⟩
  · show (t.setABit idx ABits.analyzed true).abit i c = _
    rw [setABit_analyzed_other t idx i true c hc hb]; exact h.bits i c hc hb
  · intro c hc i hi
    have e1 : (t.pushAnalyzed idx).analyzed = t.analyzed.push idx := rfl
    have e2 : (t.pushAnalyzed idx).poisoned = t.poisoned := rfl
    have e3 : (t.pushAnalyzed idx).shrinkable = t.shrinkable := rfl
    have e4 : (t.pushAnalyzed idx).removable = t.removable := rfl
    by_cases hca : c = ABits.analyzed
    · subst hca
      have hi' : (t.setABit idx ABits.analyzed true).abit i ABits.analyzed = true := hi
      simp only [anaList, e1, ite_true, U32Vec.view_push, List.mem_append, List.mem_singleton]
      rcases setABit_analyzed_true t idx i hi' with e | e
      · exact Or.inr e.symm
      · have := h.listed _ anaBit_analyzed i e; simp only [anaList, ite_true] at this; exact Or.inl this
    · have hi' : (t.setABit idx ABits.analyzed true).abit i c = true := hi
      rw [setABit_analyzed_other t idx i true c hca hc] at hi'
      have := h.listed c hc i hi'
      unfold anaList at this ⊢; simp only [hca, ite_false, e2, e3, e4] at this ⊢; exact this

theorem BRInv.pop {s t : Solver} (h : BRInv s t) :
    BRInv s { (t.setABit t.analyzed.back! ABits.analyzed false) with analyzed := t.analyzed.pop } := by
  have hq : AF { (t.setABit t.analyzed.back! ABits.analyzed false) with analyzed := t.analyzed.pop } t :=
    AF.trans_left (setABit_af t _ _ false analyzed_bin) af_rfl
  refine ⟨hq.trans h.af, h.clause, fun i c hc hb => ?_, h.poisoned, h.removable, h.shrinkable, ?_⟩
  · show (t.setABit _ ABits.analyzed false).abit i c = _
    rw [setABit_analyzed_other t _ i false c hc hb]; exact h.bits i c hc hb
  · intro c hc i hi
    by_cases hca : c = ABits.analyzed
    · subst hca
      have hi' : (t.setABit t.analyzed.back! ABits.analyzed false).abit i ABits.analyzed = true := hi
      obtain ⟨hne, hold⟩ := setABit_analyzed_false t _ i hi'
      have hm := h.listed _ anaBit_analyzed i hold
      simp only [anaList, ite_true] at hm ⊢
      show i ∈ (t.analyzed.shrink (t.analyzed.size - 1)).view
      rw [U32Vec.view_shrink]
      have hlen : t.analyzed.view.length = t.analyzed.size := U32Vec.length_view _
      have hpos : 0 < t.analyzed.size := by
        rcases Nat.eq_zero_or_pos t.analyzed.size with e | e
        · rw [e] at hlen; rw [List.eq_nil_of_length_eq_zero hlen] at hm; simp at hm
        · exact e
      have hback : t.analyzed.back! = t.analyzed.view[t.analyzed.size - 1]'(by omega) := by
        unfold U32Vec.back!
        rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hsplit := List.take_append_drop (t.analyzed.size - 1) t.analyzed.view
      have hdrop : t.analyzed.view.drop (t.analyzed.size - 1) = [t.analyzed.back!] := by
        rw [hback]
        apply List.ext_getElem
        · simp; omega
        · intro n h1 h2
          simp at h2; subst h2
          simp
      rw [← hsplit, hdrop] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hm
      · simp at hm; exact absurd hm.symm hne
    · have hi' : (t.setABit t.analyzed.back! ABits.analyzed false).abit i c = true := hi
      rw [setABit_analyzed_other t _ i false c hca hc] at hi'
      have := h.listed c hc i hi'
      unfold anaList at this ⊢; simp only [hca, ite_false] at this ⊢; exact this

theorem arslCore_inv (s : Solver) (hl : Listed s) : BRInv s s.analyzeReasonSideLiteralsCore := by
  unfold analyzeReasonSideLiteralsCore
  dsimp only [Id.run]
  have h0 := BRInv.refl s hl
  split
  · exact h0.quiet af_rfl rfl rfl rfl
  split
  · exact h0
  refine id_bind_inv (P := BRInv s) (Q := BRInv s) ?_ ?_
  · apply forIn_range_inv (BRInv s) _ _ ?_ _ h0
    intro i t ht
    split
    · split
      · split
        · split
          · exact ht.push _
          · exact ht.push _
        · split
          · exact ht
          · exact ht
      · refine id_bind_inv (P := fun x => BRInv s (ForInStep.value x)) (Q := BRInv s) ?_ ?_
        · apply forIn_range_inv (BRInv s) _ _ ?_ _ ?_
          · intro j u hu
            split
            · exact hu
            · split
              · split
                · exact hu.push _
                · exact hu.push _
              · split
                · exact hu
                · exact hu
          · exact ht.quiet af_rfl rfl rfl rfl
        · intro u hu; split
          · exact hu
          · exact hu
    · split
      · exact ht
      · exact ht
  · intro t ht
    split
    · refine id_bind_inv (P := BRInv s) (Q := BRInv s) ?_ ?_
      · apply forIn_range_inv (BRInv s) _ _ ?_ _ ht
        intro _ u hu; exact hu.pop
      · intro u hu; exact hu.quiet af_rfl rfl rfl rfl
    · split
      · exact ht
      · exact ht.quiet af_rfl rfl rfl rfl

theorem analyzeReasonSideLiterals_mout {s0 : Solver} {B0 : List Lit} {s : Solver} (h : MOut s0 B0 s) :
    MOut s0 B0 s.analyzeReasonSideLiterals := by
  unfold analyzeReasonSideLiterals
  split
  · exact h
  · have I := arslCore_inv s h.listed
    generalize s.analyzeReasonSideLiteralsCore = t at I
    refine ⟨I.af.trans h.af, ?_, ?_, I.listed, fun i => ?_, fun i => ?_, by rw [I.clause]; exact h.shape, by rw [I.shrinkable]; exact h.sempty⟩
    · rw [I.clause]; exact h.lits
    · rw [I.clause]; exact h.der
    · unfold isSh; rw [I.bits i _ (by decide) anaBit_shrinkable]; exact h.noSh i
    · rw [I.bits i _ (by decide) anaBit_poisoned]; exact h.noPoison i

/-- The minimized clause has the shape `learnClause` relies on. -/
theorem MOut.lshape {s0 : Solver} {B0 : List Lit} {t : Solver} (M : MOut s0 B0 t) : LShape t := by
  obtain ⟨u, hu0, hu1, hu2⟩ := M.shape.head
  have hF : t.IsFalse = s0.IsFalse := M.af.isFalse
  have hL : t.lvl = s0.lvl := M.af.lvl
  have hlev : t.level = s0.level := M.af.level
  have hsz : 0 < t.clause.size := by
    rw [← U32Vec.length_view]
    cases hc : t.clause.view with
    | nil => rw [hc] at hu0; simp at hu0
    | cons a T => simp
  have hmem : ∀ j, j < t.clause.size → t.clause.get! j ∈ t.clause.view := fun j hj => get!_mem_view _ _ hj
  have h0 : t.clause.get! 0 = NOT u := by
    rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, hu0]; rfl
  refine ⟨hsz, ⟨by rw [hF]; exact (M.lits _ (hmem 0 hsz)).1, ?_⟩, fun j h1 h2 => ⟨by rw [hF]; exact (M.lits _ (hmem j h2)).1, ?_⟩,
    M.shape.nodup⟩
  · rw [hL, hlev, h0, lvl_of_idx s0 (IDX_NOT u), hu2]
  · rw [hL, hlev]; exact M.shape.tail _ (get!_mem_drop _ 1 j h1 h2)

/-- Learning a deduced first-UIP clause. -/
theorem learnDeduced_of {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} {L : Nat} (hb : DBase Φ s0 L)
    (hconf : ConflictOK s0 s0 c)
    (hS0 : SInvA Φ s0) (hst0 : StaleOK s0) (hP : ∀ d, s0.InDB d → s0.InvSAt (s0.framesL[L - 1]!) d) (hw : s0.watching = true)
    (hmk : MarksClean s0) (hll : LLOK s0) {s1 : Solver}
    (hd : DFinal s0 L s1 ∧ ∀ k, k < s0.crefSize c → DerFalse s0 s1.clause.view (s0.crefLit c k)) :
    (s1.learnDeducedP.overflowed = true ∧ (ActInv s0 → QueueOK s1.learnDeducedP)) ∨
    (s1.learnDeducedP.outOfResources = true ∧ (ActInv s0 → QueueOK s1.learnDeducedP)) ∨ AOut Φ s0 s1.learnDeducedP := by
  unfold learnDeducedP
  obtain ⟨hDF, hder⟩ := hd
  have M0 := (minimizeDeduced_spec hb hDF).1
  generalize s1.minimizeDeducedP = s2 at M0 ⊢
  have M := analyzeReasonSideLiterals_mout M0
  generalize s2.analyzeReasonSideLiterals = s2 at M ⊢
  have hlev : s2.level.toNat = L := by rw [M.af.level, hb.level]
  have hs2 : SInvA Φ s2 := M.af.sinvA hS0
  have hst2 : StaleOK s2 := M.af.staleOK hst0
  have hfr2 : s2.framesL = s0.framesL := by unfold framesL; rw [M.af.frameTrail]
  have hfl := framesL_last hs2 hlev hb.pos
  have hLP : LPre Φ s2 (s2.framesL[L - 1]'(by rw [hs2.levelOK.len, hlev]; have := hb.pos; omega)) := by
    refine ⟨hs2, hst2, by rw [M.af.watching]; exact hw, ?_, fun d hd' => ?_, hfl.2, ?_, fun y hy => ?_,
      hmk.congr M.af.marks M.af.vars, hll.congr M.af.ll M.af.refsL⟩
    · intro e; rw [e] at hlev; have := hb.pos; simp at hlev; omega
    · rw [← hfl.1, hfr2, M.af.invSAt]; exact hP d ((M.af.inDB d).mp hd')
    · apply implied_of_derFalse hb.inv.db hb.inv.binImp hb.inv.roots hb.inv.core.valCons hb.inv.core.lvlVar (hconf.implied hb.inv.db)
      intro y hy
      simp only [List.mem_map, List.mem_range] at hy
      obtain ⟨k, hk, rfl⟩ := hy
      exact DerFalse.trans M.der (hder k hk)
    · have := (M.lits y hy).1
      have hv := hb.valid_false this
      unfold ValidLit at *; rw [M.af.vars]; exact hv
  have hLR := learnClause_spec hLP M.lshape
  have hcact : ActInv s0 → ∀ y ∈ s2.clause.view, actF s2.flags (IDX y).toNat = true := fun ha y hy => by
    have hy' := M.lits y hy
    rw [M.af.act]; exact act_of_false ha.core hb.inv.core (hb.valid_false hy'.1) hy'.1 hy'.2
  have hz3 := learnClause_sz s2
  generalize s2.learnClause = s3 at hLR hz3 ⊢
  have hfl3 := resetAnalysis_flags s3
  have hq3 : ActInv s0 → QPres s2 s3 → QueueOK s3.resetAnalysisButNotAnalyzedLiterals := fun ha hq =>
    QueueOK.of_key (resetAnalysis_qkey s3) (hq (hcact ha) (ActInv.of_key M.af.actKey ha))
  rcases hLR with h' | h' | lo
  · left; rw [hfl3.1]; exact ⟨h'.1, fun ha => hq3 ha h'.2⟩
  · right; left; rw [hfl3.2]; exact ⟨h'.1, fun ha => hq3 ha h'.2⟩
  · right; right
    have hl3 : Listed s3 := M.listed.of_le lo.bits lo.rest
    have hoth : ∀ i b, (b = ABits.poisoned ∨ b = ABits.shrinkable) → s3.abit i b = false := by
      intro i b hb'
      cases e : s3.abit i b
      · rfl
      · exfalso
        have := lo.bits i b (by rcases hb' with rfl | rfl <;> simp [AnaBit]) e
        rcases hb' with rfl | rfl
        · rw [M.noPoison] at this; exact absurd this (by simp)
        · have h2 := M.noSh i; unfold isSh at h2; rw [h2] at this; exact absurd this (by simp)
    have r := (resetAnalysis_spec lo.inv lo.invS hl3 hoth (by rw [anaRest_shrinkable lo.rest]; exact M.sempty)).1
    have hinc3 : Flg s3 = Flg s0 := (flg_of_anaRest lo.rest).trans M.af.flg
    exact ⟨r.inv, r.invS, r.listed, r.others, r.clauseEmpty, r.incons.trans hinc3,
      (M.af.irrMono.trans lo.mono).trans r.mono, r.marks.trans (lo.marks.trans M.af.marks),
      fun hl => r.ll (lo.ll (hl.congr M.af.ll M.af.refsL)), fun x hx => r.refs x (lo.refs x (by rw [M.af.refsL]; exact hx)),
      fun ha => r.act (lo.act (fun y hy => by
        have hy' := M.lits y hy
        rw [M.af.act]; exact act_of_false ha.core hb.inv.core (hb.valid_false hy'.1) hy'.1 hy'.2)
        (ActInv.of_key M.af.actKey ha)), fun hx => r.x (lo.x (XInv.of_af M.af hx)),
      r.stable.trans (lo.stable.trans M.af.stable), r.levelsEmpty, r.shrinkEmpty, r.sz.trans (hz3.trans M.af.sz)⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- Preconditions of an analysis step at a conflict. -/
structure AStepPre (Φ : (Nat → Bool) → Prop) (s : Solver) (c : CRef) : Prop where
  cpre : CPre Φ s c
  clean : ∀ i b, AnaBit b → s.abit i b = false
  clauseEmpty : s.clause.size = 0
  marks : MarksClean s
  ll : LLOK s
  levelsEmpty : s.levels.size = 0
  shrinkEmpty : s.shrinkable.size = 0
  anaEmpty : s.analyzed.size = 0

/-- The search invariants after a successful analysis. -/
structure CleanOut (Φ : (Nat → Bool) → Prop) (s0 t : Solver) : Prop where
  inv : SInv Φ t
  invS : ∀ c, t.InDB c → t.InvS c
  clean : ∀ i b, AnaBit b → t.abit i b = false
  clauseEmpty : t.clause.size = 0
  incons : Flg t = Flg s0
  mono : IrrMono s0 t
  marks : t.marks = s0.marks
  ll : LLOK s0 → LLOK t
  refs : ∀ r ∈ s0.refsL, r ∈ t.refsL
  act : ActInv s0 → ActInv t
  x : XInv s0 → XInv t
  stable : t.stable = s0.stable
  levelsEmpty : t.levels.size = 0
  shrinkEmpty : t.shrinkable.size = 0
  anaEmpty : t.analyzed.size = 0
  /-- the array sizes -/
  sz : SzMono t s0

theorem finish_flags (s : Solver) :
    s.finishAnalysisP.overflowed = s.overflowed ∧ s.finishAnalysisP.outOfResources = s.outOfResources := by
  have key : ∀ t : Solver, (anaSide t).2.2 = (anaSide s).2.2 →
      t.overflowed = s.overflowed ∧ t.outOfResources = s.outOfResources := by
    intro t ht; simp only [anaSide, Prod.mk.injEq] at ht
    exact ⟨ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.1⟩
  apply key
  unfold finishAnalysisP
  split
  · have hq : anaSide (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s) = anaSide s := by
      split
      · exact (bumpAnalyzed_frame s).2.1
      · rfl
    generalize (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s) = s1 at hq
    have := (clearBitsUp_gen s1.analyzed ABits.analyzed anaBit_analyzed s1.analyzed.size s1 0).2.1
    show (anaSide (s1.clearBitsUp s1.analyzed ABits.analyzed 0 s1.analyzed.size)).2.2 = _
    rw [this, hq]
  · rfl

theorem listed_of_clean {s : Solver} (h : ∀ i b, AnaBit b → s.abit i b = false) : Listed s := by
  intro b hb i hi; rw [h i b hb] at hi; exact absurd hi (by simp)

/-- `kissat_reset_only_analyzed_literals` empties the analyzed stack. -/
theorem finishAnalysisP_anaEmpty (s : Solver) : s.finishAnalysisP.analyzed.size = 0 := by
  unfold finishAnalysisP
  split
  · simp [resetOnlyAnalyzedLiterals, U32Vec.clear, U32Vec.size_shrink]
  · rename_i h; simpa using h

/-- The finishing step turns an analysis result into a clean state. -/
theorem finish_clean {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : AOut Φ s0 t) : CleanOut Φ s0 t.finishAnalysisP := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := finishAnalysis_spec t h.listed
  generalize hm : ({ t with queue := t.finishAnalysisP.queue, scores := t.finishAnalysisP.scores } : Solver) = m at f1
  have hS : Same m t := by rw [← hm]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hflg : Flg m = Flg t := by rw [← hm]; rfl
  have hmk : m.marks = t.marks := by rw [← hm]
  have hll : m.lastLearned = t.lastLearned := by rw [← hm]
  have hrf : m.refsL = t.refsL := by unfold refsL; rw [hS.arena]
  have hact : ActInv t → ActInv m := fun ha => by
    rw [← hm]
    exact ⟨ha.core, ha.db, finishAnalysis_dec ha.core ha.dec, ha.units.congr rfl rfl rfl rfl rfl rfl (fun _ => rfl), ha.ext⟩
  refine ⟨f1.sinv (hS.sinv h.inv), fun c hc => ?_, fun i b hb => ?_, by rw [f4]; exact h.clauseEmpty,
    f1.flg.trans (hflg.trans h.incons), h.mono.trans ((IrrMono.of_eq hS.asg hS.arena hS.watches).trans f1.irrMono),
    f1.marks.trans (hmk.trans h.marks), fun hl => (h.ll hl).congr (f1.ll.trans hll) (f1.refsL.trans hrf),
    fun r hr => by rw [f1.refsL, hrf]; exact h.refs r hr, fun ha => ActInv.of_key f1.actKey (hact (h.act ha)),
    fun hx => XInv.of_af f1 ((h.x hx).congr (s := t) hS.arena hS.watches (by rw [← hm])),
    f1.stable.trans ((show m.stable = t.stable by rw [← hm]).trans h.stable),
    by rw [show t.finishAnalysisP.levels = t.levels from congrArg (fun x => x.2.2.2.2.1) f5]; exact h.levelsEmpty, by rw [show t.finishAnalysisP.shrinkable = t.shrinkable from congrArg (fun x => x.2.2.1) f5]; exact h.shrinkEmpty, finishAnalysisP_anaEmpty t,
    (finishAnalysisP_sz t).trans h.sz⟩
  · unfold InvS; rw [f1.invSAt, f6, hS.invSAt]
    exact h.invS c ((hS.inDB c).mp ((f1.inDB c).mp hc))
  · by_cases e : b = ABits.analyzed
    · subst e; exact f2 i
    · rw [f3 i b e hb]
      rcases hb with rfl | rfl | rfl | rfl
      · exact absurd rfl e
      · exact h.others i _ (Or.inl rfl)
      · exact h.others i _ (Or.inr (Or.inl rfl))
      · exact h.others i _ (Or.inr (Or.inr rfl))

/-! ### The next analysis round after on-the-fly strengthening -/

theorem StaleC.same {s t : Solver} {c : CRef} (h : Same' t s)
    (hc01 : t.conflictLit0 = s.conflictLit0 ∧ t.conflictLit1 = s.conflictLit1) (hs : StaleC s c) : StaleC t c := by
  obtain ⟨P, hP, hc⟩ := hs
  have eS : t.crefSize c = s.crefSize c := by cases c <;> simp [crefSize, h.arena]
  have eL : ∀ k, t.crefLit c k = s.crefLit c k := by
    intro k; cases c <;> simp [crefLit, h.arena, hc01.1, hc01.2]
  have elv : t.lvl = s.lvl := by funext l; simp [lvl, h.asg]
  refine ⟨P, h.staleP hP, fun k hk hl hlL => ?_⟩
  rw [eS] at hk; rw [eL] at hl hlL ⊢
  rw [elv, h.level] at hlL; rw [elv] at hl
  obtain ⟨q, hq, he⟩ := hc k hk hl hlL
  exact ⟨q, hq, by unfold trailL; rw [h.asg]; exact he⟩

theorem AF.conflictOK {t s : Solver} (h : AF t s) {c : CRef} (hc : ConflictOK s s c) : ConflictOK t t c := by
  cases c with
  | binConflict =>
    obtain ⟨hb, h0, h1⟩ := hc
    refine ⟨by rw [h.c0, h.c1, h.binWatched]; exact hb, by rw [h.c0, h.isFalse]; exact h0, by rw [h.c1, h.isFalse]; exact h1⟩
  | large r =>
    obtain ⟨hl, hf⟩ := hc
    refine ⟨(h.liveRef r).mpr hl, fun x hx => ?_⟩
    rw [h.clauseL r hl.1] at hx; rw [h.isFalse]; exact hf x hx

theorem AF.staleC {t s : Solver} (h : AF t s) {c : CRef} (hc : ConflictOK s s c) (hs : StaleC s c) : StaleC t c := by
  obtain ⟨P, hP, hcP⟩ := hs
  have hch := hc.chain
  refine ⟨P, h.staleP hP, fun k hk hl0 hlL => ?_⟩
  rw [h.crefSize c hch] at hk
  rw [h.crefLit c hch hk, h.lvl] at hl0 hlL
  rw [h.level] at hlL
  obtain ⟨q, hq, hqe⟩ := hcP k hk hl0 hlL
  exact ⟨q, hq, by rw [h.trailL, h.crefLit c hch hk]; exact hqe⟩

theorem resetAnalysis_af (s : Solver) (hl : Listed s) :
    AF s.resetAnalysisButNotAnalyzedLiterals s ∧ s.resetAnalysisButNotAnalyzedLiterals.clause.size = 0 ∧
    (∀ i, s.resetAnalysisButNotAnalyzedLiterals.abit i ABits.removable = false) ∧
    (∀ i b, AnaBit b → b ≠ ABits.removable → s.resetAnalysisButNotAnalyzedLiterals.abit i b = s.abit i b) ∧
    s.resetAnalysisButNotAnalyzedLiterals.analyzed = s.analyzed ∧
    s.resetAnalysisButNotAnalyzedLiterals.levels.size = 0 ∧
    s.resetAnalysisButNotAnalyzedLiterals.shrinkable = s.shrinkable := by
  obtain ⟨r1, r2, r3, _, r5, _, r7, _⟩ := resetRemovable_spec s hl
  unfold resetAnalysisButNotAnalyzedLiterals
  generalize s.resetRemovable = s1 at r1 r2 r3 r5 r7
  have e : AF ({ s1.resetLevels with clause := s1.resetLevels.clause.clear } : Solver) s1 :=
    AF.trans (b := s1.resetLevels) af_rfl (resetLevels_af s1)
  refine ⟨e.trans r1, by unfold resetLevels; simp [U32Vec.clear, U32Vec.size_shrink], fun i => by
    unfold resetLevels; exact r2 i, fun i b hb hne => by unfold resetLevels; exact r3 i b hne hb, by
    unfold resetLevels; exact r5, resetLevels_levels s1, by unfold resetLevels; exact r7⟩

theorem incConflicts_af (s : Solver) : AF (INC! s conflicts) s := af_rfl

theorem updateTierLimits_af (s : Solver) : AF s.updateTierLimits s := by
  unfold updateTierLimits computeAndSetTierLimits
  exact af_rfl

/-- Updating the tier limits when due. -/
def otfsTier (s : Solver) : Solver :=
  if s.nConflicts > s.limits.glueConflicts then s.updateTierLimits else s

/-- The tail of `analyzeStepP` after a strengthened conflict. -/
noncomputable def otfsNext (s : Solver) : Solver :=
  (otfsTier (INC! s.resetAnalysisButNotAnalyzedLiterals conflicts)).finishAnalysisP

/-- The relation between the start of an analysis step and the next round. -/
structure CRel (s t : Solver) : Prop where
  incons : Flg t = Flg s
  mono : IrrMono s t
  marks : t.marks = s.marks
  ll : LLOK s → LLOK t
  refs : ∀ r ∈ s.refsL, r ∈ t.refsL
  act : ActInv s → ActInv t
  x : XInv s → XInv t
  stable : t.stable = s.stable
  /-- the array sizes -/
  sz : SzMono t s

theorem CRel.trans {a b c : Solver} (h1 : CRel a b) (h2 : CRel b c) : CRel a c :=
  ⟨h2.incons.trans h1.incons, h1.mono.trans h2.mono, h2.marks.trans h1.marks, fun h => h2.ll (h1.ll h),
   fun r hr => h2.refs r (h1.refs r hr), fun h => h2.act (h1.act h), fun h => h2.x (h1.x h),
   h2.stable.trans h1.stable, h2.sz.trans h1.sz⟩

theorem CRel.cleanOut {Φ : (Nat → Bool) → Prop} {s t u : Solver} (h1 : CRel s t) (h2 : CleanOut Φ t u) : CleanOut Φ s u :=
  ⟨h2.inv, h2.invS, h2.clean, h2.clauseEmpty, h2.incons.trans h1.incons, h1.mono.trans h2.mono,
   h2.marks.trans h1.marks, fun h => h2.ll (h1.ll h), fun r hr => h2.refs r (h1.refs r hr), fun h => h2.act (h1.act h),
   fun h => h2.x (h1.x h), h2.stable.trans h1.stable, h2.levelsEmpty, h2.shrinkEmpty, h2.anaEmpty, h2.sz.trans h1.sz⟩

theorem AF.crel {t s : Solver} (h : AF t s) : CRel s t :=
  ⟨h.flg, h.irrMono, h.marks, fun hl => hl.congr h.ll h.refsL, fun r hr => by rw [h.refsL]; exact hr,
   fun ha => ActInv.of_key h.actKey ha, XInv.of_af h, h.stable, h.toAF0.sz⟩

theorem ONext.crel {Φ : (Nat → Bool) → Prop} {s t : Solver} {c : CRef} {L : Nat} (h : ONext Φ s t c L)
    (hz : SzMono t s) : CRel s t := by
  have hflg : Flg t = Flg s := by
    unfold Flg; rw [h.fr.options, h.fr.inconsistent, h.fr.watching, h.fr.probing, h.fr.importLit, h.fr.importBits,
      h.fr.vars, h.fr.exportMap, h.fr.extend, h.fr.extended, h.fr.eliminated, h.fr.etrail]
  exact ⟨hflg, h.mono, h.fr.marks, fun hl => hl.congr h.fr.ll h.refs, fun r hr => by rw [h.refs]; exact hr, h.act, h.x,
    h.fr.stable, hz⟩

/-- The next analysis round after on-the-fly strengthening. -/
theorem otfs_finish {Φ : (Nat → Bool) → Prop} {s3 t : Solver} {c : CRef} {L : Nat} (N : ONext Φ s3 t c L)
    (hlev : t.level.toNat = L) (hpos : 0 < L) (hlt : t.level < INVALID_LEVEL) (hw : t.watching = true)
    (hlisted : Listed t) (hoth : ∀ i b, (b = ABits.poisoned ∨ b = ABits.shrinkable) → t.abit i b = false)
    (hse : t.shrinkable.size = 0) (hmk : MarksClean t) (hll : LLOK t) :
    AStepPre Φ (otfsNext t) c ∧ CRel t (otfsNext t) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := resetAnalysis_af t hlisted
  unfold otfsNext
  generalize t.resetAnalysisButNotAnalyzedLiterals = t5 at r1 r2 r3 r4 r5 r6 r7
  -- the bits after the reset
  have hb5 : ∀ i b, AnaBit b → t5.abit i b = true → b = ABits.analyzed ∧ t.isAnalyzed i = true := by
    intro i b hb hi
    by_cases e : b = ABits.removable
    · subst e; rw [r3] at hi; exact absurd hi (by simp)
    · rw [r4 i b hb e] at hi
      rcases hb with rfl | rfl | rfl | rfl
      · exact ⟨rfl, hi⟩
      · rw [hoth i _ (Or.inl rfl)] at hi; exact absurd hi (by simp)
      · exact absurd rfl e
      · rw [hoth i _ (Or.inr rfl)] at hi; exact absurd hi (by simp)
  have hl5 : Listed t5 := by
    intro b hb i hi
    obtain ⟨rfl, ha⟩ := hb5 i b hb hi
    have := hlisted _ anaBit_analyzed i ha
    simp [anaList] at this ⊢; rw [r5]; exact this
  -- the statistics and tier limits
  have e7 : AF (otfsTier (INC! t5 conflicts)) t5 ∧ (otfsTier (INC! t5 conflicts)).asg = t5.asg ∧
      anaSide (otfsTier (INC! t5 conflicts)) = anaSide t5 := by
    unfold otfsTier
    split
    · refine ⟨(updateTierLimits_af _).trans (incConflicts_af _), ?_, ?_⟩
      · unfold updateTierLimits computeAndSetTierLimits; rfl
      · unfold updateTierLimits computeAndSetTierLimits anaSide; rfl
    · exact ⟨incConflicts_af _, rfl, by unfold anaSide; rfl⟩
  obtain ⟨a7, a7asg, a7ana⟩ := e7
  generalize otfsTier (INC! t5 conflicts) = t7 at a7 a7asg a7ana
  have A7 : AF t7 t := a7.trans r1
  have hab7 : ∀ i b, t7.abit i b = t5.abit i b := by intro i b; unfold abit abits; rw [a7asg]
  have hl7 : Listed t7 := Listed.of_le hl5 (fun i b _ h' => by rw [← hab7]; exact h')
    (by rw [anaRest_of_ana a7ana])
  obtain ⟨f1, f2, f3, f4, f5, _⟩ := finishAnalysis_spec t7 hl7
  have hlv7 : t7.finishAnalysisP.levels.size = 0 := by
    rw [show t7.finishAnalysisP.levels = t7.levels from congrArg (fun x => x.2.2.2.2.1) f5, anaSide_levels a7ana]
    exact r6
  have hsh7 : t7.finishAnalysisP.shrinkable.size = 0 := by
    rw [show t7.finishAnalysisP.shrinkable = t7.shrinkable from congrArg (fun x => x.2.2.1) f5, anaSide_shrinkable a7ana, r7]
    exact hse
  generalize hm : ({ t7 with queue := t7.finishAnalysisP.queue, scores := t7.finishAnalysisP.scores } : Solver) = m at f1
  have hS : Same m t7 := by rw [← hm]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmc : m.conflictLit0 = t7.conflictLit0 ∧ m.conflictLit1 = t7.conflictLit1 := by rw [← hm]; exact ⟨rfl, rfl⟩
  -- the invariants for `t7`, `m` and the result
  have hinv7 := A7.sinvA N.inv
  have hst7 := A7.staleOK N.stale
  have hcf7 := A7.conflictOK N.conflict
  have hstp7 := A7.staleC N.conflict N.stp
  have hcfm : ConflictOK m m c := by
    cases c with
    | binConflict =>
      obtain ⟨hb, h0, h1⟩ := hcf7
      refine ⟨?_, ?_, ?_⟩
      · rw [hmc.1, hmc.2]; unfold BinWatched entries watchesOf at *; rw [hS.watches]; exact hb
      · rw [hmc.1]; unfold IsFalse at *; rw [hS.asg]; exact h0
      · rw [hmc.2]; unfold IsFalse at *; rw [hS.asg]; exact h1
    | large r =>
      obtain ⟨hl, hf⟩ := hcf7
      refine ⟨by unfold LiveRef refsL at *; rw [hS.arena]; exact hl, fun x hx => ?_⟩
      rw [clauseL_eq_litsL, hS.arena] at hx
      have := hf x hx; unfold IsFalse at *; rw [hS.asg]; exact this
  have hstpm : StaleC m c := hstp7.same hS.same' hmc
  have hinvm := hS.sinvA hinv7
  have hcr1 : CRel t7 m := by
    refine ⟨by rw [← hm]; rfl, IrrMono.of_eq hS.asg hS.arena hS.watches, by rw [← hm], fun hl => by rw [← hm]; exact hl,
      fun r hr => by rw [← hm]; exact hr, fun ha => ?_, fun hx => by rw [← hm]; exact hx.congr (s := t7) rfl rfl rfl,
      by rw [← hm], ?_⟩
    · rw [← hm]; exact ⟨ha.core, ha.db, finishAnalysis_dec ha.core ha.dec, ha.units.congr rfl rfl rfl rfl rfl rfl (fun _ => rfl), ha.ext⟩
    · rw [← hm]
      have F := finishAnalysisP_sz t7
      exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
        Nat.le_refl _, F.qprev, F.qnext, F.hpos, F.hsize⟩
  have hcr : CRel t t7.finishAnalysisP := A7.crel.trans (hcr1.trans f1.crel)
  have hlevu : t7.finishAnalysisP.level.toNat = L := by rw [f1.level, hS.level, A7.level, hlev]
  have hinvu := f1.sinvA hinvm
  obtain ⟨hfr1, hfr2⟩ := framesL_last hinvu hlevu hpos
  refine ⟨⟨⟨hinvu, f1.staleOK (hS.staleOK hst7), f1.staleC hcfm hstpm, f1.conflictOK hcfm,
    ⟨_, hfr2, fun d hd => ?_⟩, by rw [f1.level, hS.level, A7.level]; exact hlt,
    by rw [f1.watching, show m.watching = t7.watching by rw [← hm], A7.watching]; exact hw⟩,
    fun i b hb => ?_, ?_, hmk.congr hcr.marks (Flg.vars hcr.incons), hcr.ll hll, hlv7, hsh7, finishAnalysisP_anaEmpty t7⟩, hcr⟩
  · rw [← hfr1, show t7.finishAnalysisP.framesL = t.framesL by unfold framesL; rw [f1.frameTrail, hS.frameTrail, A7.frameTrail],
      f1.invSAt, hS.invSAt, A7.invSAt]
    have eA : ∀ {a b : Solver}, AF a b → ∀ d, a.InDBx c d ↔ b.InDBx c d := fun h d =>
      inDBx_congr' h.liveRef (fun r hr => h.clauseL r hr.1) (fun x y => by rw [h.binWatched]) h.c0 h.c1 c d
    exact N.invP d ((eA A7 d).mp ((inDBx_congr hS.watches hS.arena hmc.1 hmc.2 c d).mp ((eA f1 d).mp hd)))
  · by_cases e : b = ABits.analyzed
    · subst e; exact f2 i
    · rw [f3 i b e hb]
      cases h' : t7.abit i b
      · rfl
      · rw [hab7] at h'; exact absurd (hb5 i b hb h').1 e
  · rw [f4]
    have : t7.clause = t5.clause := by have := a7ana; unfold anaSide at this; simp only [Prod.mk.injEq] at this; exact this.1
    rw [this]; exact r2

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The outcome of an analysis step. -/
def AStepOut (Φ : (Nat → Bool) → Prop) (s : Solver) (r : (Int ⊕ CRef) × Solver) : Prop :=
  (r.1 = .inl (-1) → ¬ ∃ β, Φ β) ∧
  (r.1 = .inl 1 ∨ r.1 = .inl (-1) ∨ ∃ c', r.1 = .inr c' ∧ AStepPre Φ r.2 c' ∧ CRel s r.2) ∧
  (r.1 = .inl 1 → r.2.overflowed = true ∨ r.2.outOfResources = true ∨ CleanOut Φ s r.2)

theorem analyzeStep_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : AStepPre Φ s c) :
    AStepOut Φ s (s.analyzeStepP c) := by
  have hco := oneLiteralOnConflictLevel_spec h.cpre
  have hz1 := oneLiteralOnConflictLevel_sz s c
  unfold analyzeStepP
  generalize s.oneLiteralOnConflictLevel c = R at hco hz1 ⊢
  obtain ⟨forced, cl, s1⟩ := R
  dsimp only at hco hz1 ⊢
  split
  · -- forced (or flagged)
    rename_i hf
    refine ⟨fun e => by simp at e, Or.inl rfl, fun _ => ?_⟩
    rcases hco with ⟨h1, _⟩ | ⟨_, lo, hcl, -, -⟩ | ⟨h1, _⟩
    · have : forced = false := h1; rw [this] at hf; exact absurd hf (by simp)
    · right; right
      have hcl1 : ∀ i b, AnaBit b → s1.abit i b = false := by
        intro i b hb; cases e : s1.abit i b
        · rfl
        · have := lo.bits i b hb e; rw [h.clean i b hb] at this; exact absurd this (by simp)
      have hinc : Flg s1 = Flg s := flg_of_anaRest lo.rest
      exact finish_clean ⟨lo.inv, lo.invS, listed_of_clean hcl1, fun i b hb => hcl1 i b
        (by rcases hb with rfl | rfl | rfl <;> simp [AnaBit]), by rw [hcl]; exact h.clauseEmpty, hinc, lo.mono,
        lo.marks, lo.ll, lo.refs, lo.act (fun y hy => by
          rw [show s.clause.view = [] from List.eq_nil_of_length_eq_zero (by simp [h.clauseEmpty])] at hy
          simp at hy), lo.x, lo.stable, by rw [anaRest_levels lo.rest]; exact h.levelsEmpty, by rw [anaRest_shrinkable lo.rest]; exact h.shrinkEmpty,
          hz1⟩
    · have : forced = false := h1; rw [this] at hf; exact absurd hf (by simp)
  rename_i hf
  have hff : forced = false := by simpa using hf
  -- the analysis precondition on the conflict level
  have hAP : 0 < cl.toNat → APost Φ s c s1 cl := by
    intro hpos
    rcases hco with ⟨_, h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, hap, -⟩
    · have : cl = 0 := h0; rw [this] at hpos; simp at hpos
    · have : forced = true := h1; rw [hff] at this; exact absurd this (by simp)
    · exact hap
  split
  · -- conflict on the root level
    rename_i h0
    have h0' : cl = 0 := by simpa using h0
    refine ⟨fun _ => ?_, Or.inr (Or.inl rfl), fun e => by simp at e⟩
    rcases hco with ⟨_, _, _, hu⟩ | ⟨h1, _⟩ | ⟨_, hpos, _⟩
    · exact hu
    · have : forced = true := h1; rw [hff] at this; exact absurd this (by simp)
    · have e1 : cl.toNat = 0 := by rw [h0']; rfl
      have e2 : (forced, cl, s1).2.1.toNat = cl.toNat := rfl
      omega
  rename_i h0
  have hpos : 0 < cl.toNat := by
    have : cl ≠ 0 := by simpa using h0
    have : cl.toNat ≠ 0 := fun e => this (UInt32.toNat_inj.mp (by simpa using e))
    omega
  have hap := hAP hpos
  have hcl1 : s1.clause = s.clause := by have := hap.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  have hopt1 : s1.options = s.options := by
    have := hap.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.2.2.2.2.2.2.2.1
  have hw1 : s1.watching = s.watching := by
    have := hap.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.2.2.2.2.2.2.2.2.2.2.1
  have hclean1 : ∀ i b, AnaBit b → s1.abit i b = false := fun i b hb => by rw [hap.bits]; exact h.clean i b hb
  split
  · -- conflict on level one
    rename_i h1
    have h1' : cl = 1 := by simpa using h1
    have hFP : FPre Φ s1 c := by
      refine ⟨hap.inv.toSInv (hap.stale.low (by rw [hap.level, h1']; decide)), by rw [hap.level, h1']; rfl, hap.conflict, fun d hd => ?_, hclean1,
        by rw [hcl1]; exact h.clauseEmpty, listed_of_clean hclean1,
        by obtain ⟨k, hk, e⟩ := hap.hasL; exact ⟨k, hk, by rw [e, h1']; rfl⟩⟩
      have := hap.invP d hd; rw [h1'] at this; exact this
    refine ⟨fun e => by simp at e, Or.inl rfl, fun _ => ?_⟩
    have fo := analyzeFailedLiteral_spec hFP
    · right; right
      have hinc : Flg s1 = Flg s := flg_of_anaSide hap.ana
      exact finish_clean ⟨fo.inv, fo.invS, fo.listed, fo.others, fo.clauseEmpty, fo.incons.trans hinc,
        hap.mono.trans fo.mono, fo.marks.trans hap.marks,
        fun hl => hl.congr (fo.ll.trans hap.ll) (by rw [fo.refs, hap.refs]),
        fun r hr => by rw [fo.refs, hap.refs]; exact hr, fun ha => fo.act (hap.act ha), fun hx => fo.x (hap.x hx),
        fo.stable.trans hap.stable,
        by rw [analyzeFailedLiteral_levels, anaSide_levels hap.ana]; exact h.levelsEmpty, by rw [analyzeFailedLiteral_shrinkable, anaSide_shrinkable hap.ana]; exact h.shrinkEmpty,
        (analyzeFailedLiteral_sz s1 c).trans hz1⟩
  · -- first-UIP deduction
    rename_i h1
    have hL2 : 2 ≤ cl.toNat := by
      have : cl ≠ 1 := by simpa using h1
      have : cl.toNat ≠ 1 := fun e => this (UInt32.toNat_inj.mp (by simpa using e))
      omega
    have hA : APreO Φ s1 c cl.toNat := ⟨⟨hap.inv, by rw [hap.level], hpos⟩, hap.conflict, hclean1,
      by rw [hcl1]; exact h.clauseEmpty, hap.hasL, hap.stp, by rw [anaSide_levels hap.ana]; exact h.levelsEmpty, by rw [anaSide_shrinkable hap.ana]; exact h.shrinkEmpty⟩
    have hcr1 : CRel s s1 := ⟨flg_of_anaSide hap.ana, hap.mono, hap.marks, fun hl => hl.congr hap.ll hap.refs,
      fun r hr => by rw [hap.refs]; exact hr, hap.act, hap.x, hap.stable, hz1⟩
    obtain ⟨P, hP, hD⟩ := deduceFirstUip_specO hA
    generalize s1.deduceFirstUipClause c = D at hD ⊢
    obtain ⟨o, s2⟩ := D
    rcases hD with ⟨ho, hd⟩ | ⟨s3, uip, p, u, rr, O, hpP, hcov, hsub, he⟩
    · simp only at ho hd
      subst ho
      dsimp only
      have hL := learnDeduced_of hA.base hap.conflict hap.inv hap.stale hap.invP (by rw [hw1]; exact h.cpre.watching)
        (h.marks.congr hap.marks (Flg.vars (flg_of_anaSide hap.ana))) (h.ll.congr hap.ll hap.refs) hd
      refine ⟨fun e => by simp at e, Or.inl rfl, fun _ => ?_⟩
      rcases hL with h' | h' | ao
      · left; rw [(finish_flags _).1]; exact h'.1
      · right; left; rw [(finish_flags _).2]; exact h'.1
      · right; right
        exact hcr1.cleanOut (finish_clean ao)
    · obtain ⟨c', hc', N⟩ := otfs_tail_next hA.base hap.stale hP hap.invP hL2 hap.conflict O hpP hcov hsub
      rw [he]
      have hzT := otfsTail_sz s3 c (List.filter (fun x => s1.lvl x != 0) (confL s1 c)).length rr uip
      generalize otfsTail s3 c (List.filter (fun x => s1.lvl x != 0) (confL s1 c)).length rr uip = T at hc' N hzT
      obtain ⟨o', t⟩ := T
      simp only at hc' N hzT
      subst hc'
      show AStepOut Φ s (.inr c', otfsNext t)
      have hAF := O.dinv.af
      have hlev : t.level.toNat = cl.toNat := by rw [N.fr.level, hAF.level, hap.level]
      have hbits : ∀ i b, t.abit i b = s3.abit i b := by intro i b; unfold abit abits; rw [N.fr.asg]
      have hlisted : Listed t := by
        intro b hb i hi
        rw [hbits] at hi
        rcases hb with rfl | rfl | rfl | rfl
        · have := O.dinv.list i hi; simp [anaList]; rw [N.fr.analyzed]; exact this
        · rw [O.dinv.others i _ (Or.inl rfl)] at hi; exact absurd hi (by simp)
        · rw [O.dinv.others i _ (Or.inr (Or.inl rfl))] at hi; exact absurd hi (by simp)
        · rw [O.dinv.others i _ (Or.inr (Or.inr rfl))] at hi; exact absurd hi (by simp)
      have hoth : ∀ i b, (b = ABits.poisoned ∨ b = ABits.shrinkable) → t.abit i b = false := by
        intro i b hb; rw [hbits]
        rcases hb with rfl | rfl
        · exact O.dinv.others i _ (Or.inl rfl)
        · exact O.dinv.others i _ (Or.inr (Or.inr rfl))
      have hcr3 : CRel s1 t := hAF.crel.trans (N.crel hzT)
      obtain ⟨F1, F2⟩ := otfs_finish N hlev hpos N.inv.levelLt
        (by rw [N.fr.watching, hAF.watching, hw1]; exact h.cpre.watching) hlisted hoth
        (by rw [N.fr.shrinkable]; exact O.dinv.sempty)
        ((h.marks.congr hap.marks (Flg.vars (flg_of_anaSide hap.ana))).congr hcr3.marks (Flg.vars hcr3.incons))
        (hcr3.ll (h.ll.congr hap.ll hap.refs))
      exact ⟨fun e => by simp at e, Or.inr (Or.inr ⟨c', rfl, F1, (hcr1.trans hcr3).trans F2⟩), fun e => by simp at e⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem modifyAverages_quiet (s : Solver) (f : Averages → Averages) : Quiet (s.modifyAverages f) s :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem Quiet.astepPre {Φ : (Nat → Bool) → Prop} {s t : Solver} {c : CRef} (h : AStepPre Φ s c) (hq : Quiet t s)
    (hc01 : t.conflictLit0 = s.conflictLit0 ∧ t.conflictLit1 = s.conflictLit1) : AStepPre Φ t c := by
  have hS := hq.same
  have hopt : t.options = s.options := hS.options
  have hw : t.watching = s.watching := by
    have := hq.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.2.2.2.2.2.2.2.2.2.2.1
  have hcp := h.cpre
  have hconf : ConflictOK t t c := by
    cases c with
    | binConflict =>
      obtain ⟨hb, h0, h1⟩ := hcp.conflict
      refine ⟨?_, ?_, ?_⟩
      · rw [hc01.1, hc01.2]; unfold BinWatched entries watchesOf at *; rw [hS.watches]; exact hb
      · rw [hc01.1]; unfold IsFalse at *; rw [hS.asg]; exact h0
      · rw [hc01.2]; unfold IsFalse at *; rw [hS.asg]; exact h1
    | large r =>
      obtain ⟨hl, hf⟩ := hcp.conflict
      refine ⟨by unfold LiveRef refsL at *; rw [hS.arena]; exact hl, fun x hx => ?_⟩
      rw [clauseL_eq_litsL, hS.arena] at hx
      have := hf x hx; unfold IsFalse at *; rw [hS.asg]; exact this
  obtain ⟨P, hPle, hPinv⟩ := hcp.wi
  refine ⟨⟨hS.sinvA hcp.inv, hS.staleOK hcp.stale, hcp.stp.same hS.same' hc01, hconf, ⟨P, ?_, fun d hd => ?_⟩, by rw [hS.level]; exact hcp.levelLt, by rw [hw]; exact hcp.watching⟩,
    fun i b hb => by rw [hq.abit]; exact h.clean i b hb, by rw [hq.clause]; exact h.clauseEmpty,
    h.marks.congr hq.marks hS.vars, h.ll.congr hq.ll (by unfold refsL; rw [hS.arena]),
    by rw [hS.levels]; exact h.levelsEmpty, by rw [hS.shrinkable]; exact h.shrinkEmpty, by rw [hS.analyzed]; exact h.anaEmpty⟩
  · rw [show t.framesL = s.framesL by unfold framesL; rw [hS.frameTrail]]; exact hPle
  · rw [invSAt_congr hS.asg hS.frameTrail]; exact hPinv d ((inDBx_congr hS.watches hS.arena hc01.1 hc01.2 c d).mp hd)

/-- Conflict analysis (`kissat_analyze`). -/
theorem analyze_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : AStepPre Φ s c)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) :
    ((s.analyzeP c).1 = 20 → ¬ ∃ β, Φ β) ∧ ((s.analyzeP c).1 = 0 ∨ (s.analyzeP c).1 = 20) ∧
    ((s.analyzeP c).1 = 0 → (s.analyzeP c).2.overflowed = true ∨ (s.analyzeP c).2.outOfResources = true ∨
      CleanOut Φ s (s.analyzeP c).2) := by
  unfold analyzeP
  split
  · exact ⟨fun _ => hinc ‹_›, Or.inr rfl, fun e => by simp at e⟩
  rename_i hinc0
  have hq : Quiet (if !s.probing then s.updateAnalysisAverages else s) s := by
    split
    · exact (modifyAverages_quiet _ _).trans ((modifyAverages_quiet _ _).trans (modifyAverages_quiet _ _))
    · exact Quiet.refl _
  have hc01 : (if !s.probing then s.updateAnalysisAverages else s).conflictLit0 = s.conflictLit0 ∧
      (if !s.probing then s.updateAnalysisAverages else s).conflictLit1 = s.conflictLit1 := by
    have := hq.ana; simp only [anaSide, Prod.mk.injEq] at this
    exact ⟨this.2.2.2.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hz0 : SzMono (if !s.probing then s.updateAnalysisAverages else s) s := by
    split
    · exact updateAnalysisAverages_sz s
    · exact SzMono.refl _
  dsimp only
  generalize (if !s.probing then s.updateAnalysisAverages else s) = s1 at hq hc01 hz0 ⊢
  have h1 := hq.astepPre h hc01
  have hinc1 : Flg s1 = Flg s := flg_of_anaSide hq.ana
  -- the analysis loop: each round either finishes or continues with a strengthened conflict
  have hcr0 : CRel s s1 := ⟨hinc1, IrrMono.of_eq hq.same.asg hq.same.arena hq.same.watches, hq.marks,
    fun hl => hl.congr hq.ll (by unfold refsL; rw [hq.same.arena]),
    fun r hr => by unfold refsL at *; rw [hq.same.arena]; exact hr, fun ha => ActInv.of_key hq.actKey ha, hq.xinv,
    hq.hq.2.2.1, hz0⟩
  have hloop : ∀ (t : Solver) (c : CRef), AStepPre Φ t c → CRel s t →
      ((t.analyzeLoopP c).1 = -1 → ¬ ∃ β, Φ β) ∧ ((t.analyzeLoopP c).1 = 1 ∨ (t.analyzeLoopP c).1 = -1) ∧
      ((t.analyzeLoopP c).1 = 1 → (t.analyzeLoopP c).2.overflowed = true ∨
        (t.analyzeLoopP c).2.outOfResources = true ∨ CleanOut Φ s (t.analyzeLoopP c).2) := by
    intro t c
    fun_induction analyzeLoopP t c with
    | case1 t c r t' heq =>
      intro ht hr
      have hstep := analyzeStep_spec ht
      rw [heq] at hstep
      obtain ⟨o1, o2, o3⟩ := hstep
      dsimp only at o1 o2 o3 ⊢
      rcases o2 with e | e | ⟨c', e, _, _⟩
      · cases e
        refine ⟨fun e => by simp at e, Or.inl rfl, fun _ => ?_⟩
        rcases o3 rfl with h' | h' | co
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (hr.cleanOut co))
      · cases e
        exact ⟨fun _ => o1 rfl, Or.inr rfl, fun e => by simp at e⟩
      · cases e
    | case2 t c c' t' heq _ =>
      intro _ _
      exact ⟨fun e => by simp at e, Or.inl rfl, fun _ => Or.inl rfl⟩
    | case3 t c c' t' heq _ ih =>
      intro ht hr
      have hstep := analyzeStep_spec ht
      rw [heq] at hstep
      obtain ⟨-, o2, -⟩ := hstep
      rcases o2 with e | e | ⟨c'', e, hpre, hcr⟩
      · cases e
      · cases e
      · cases e
        exact ih hpre (hr.trans hcr)
  obtain ⟨l1, l2, l3⟩ := hloop s1 c h1 hcr0
  generalize s1.analyzeLoopP c = R at l1 l2 l3 ⊢
  obtain ⟨r, t⟩ := R
  dsimp only at l1 l2 l3 ⊢
  rcases l2 with e | e
  · subst e
    exact ⟨fun e => by simp at e, Or.inl rfl, fun _ => l3 rfl⟩
  · subst e
    exact ⟨fun _ => l1 rfl, Or.inr rfl, fun e => by simp at e⟩

/-! ### Analyzing a conflict on decision level one ends on the root level -/

theorem backtrack_level (s : Solver) (n : UInt32) : (s.backtrackWithoutUpdatingPhases n).level = n := by
  by_cases h : s.level = n
  · unfold backtrackWithoutUpdatingPhases; rw [ite_eq_left (by simp [h])]; exact h
  · rw [backtrack_eq s n h]; unfold btFinish
    generalize backtrackLoop _ _ _ _ _ _ = r
    obtain ⟨a, b, c⟩ := r; rfl

theorem learnUnits_level (n : Nat) : ∀ (s : Solver) (i : Nat), (s.learnUnits i n).level = s.level := by
  intro s i
  fun_induction learnUnits s i n with
  | case1 s i h ih => rw [ih]; exact assign_level _ _ _ _ _ _
  | case2 => rfl

theorem failedLearn_level (s : Solver) : s.failedLearn.level = 0 := by
  have key : ∀ t : Solver, ((t.backtrackWithoutUpdatingPhases 0).learnUnits 0
      (t.backtrackWithoutUpdatingPhases 0).clause.size).level = 0 := by
    intro t; rw [learnUnits_level, backtrack_level]
  unfold failedLearn
  dsimp only
  generalize (if (!s.probing) = true then s.updateLearned 0 1 else s) = s1
  have h3 := key s1
  generalize (s1.backtrackWithoutUpdatingPhases 0).learnUnits 0
    (s1.backtrackWithoutUpdatingPhases 0).clause.size = s3 at h3
  split
  · exact h3
  · exact h3

theorem analyzeFailedLiteral_level (s : Solver) (c : CRef) : (s.analyzeFailedLiteral c).level = 0 :=
  failedLearn_level _

theorem finishAnalysis_level (s : Solver) : s.finishAnalysisP.level = s.level := by
  have hc : ∀ (v : U32Vec) (b : UInt8) (n : Nat) (x : Solver) (k : Nat),
      (x.clearBitsUp v b k n).level = x.level := by
    intro v b n x k
    induction x, k using clearBitsUp.induct v b n with
    | case1 x k hk ih => rw [clearBitsUp]; simp only [hk, dite_true]; exact ih
    | case2 x k hk => rw [clearBitsUp]; simp only [hk, dite_false]
  unfold finishAnalysisP
  split
  · have h1 : (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s).level = s.level := by
      split
      · exact (bumpAnalyzed_frame s).2.2.2.level
      · rfl
    rw [← h1]; unfold resetOnlyAnalyzedLiterals; exact hc _ _ _ _ _
  · rfl

/-- `finish_analysis` keeps `first_reducible`. -/
theorem finishAnalysis_fr (s : Solver) : s.finishAnalysisP.firstReducible = s.firstReducible := by
  unfold finishAnalysisP
  split
  · have q2 : anaSide (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s) = anaSide s := by
      split
      · exact (bumpAnalyzed_frame s).2.1
      · rfl
    generalize (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s) = s1 at q2
    have := (clearBitsUp_gen s1.analyzed ABits.analyzed anaBit_analyzed s1.analyzed.size s1 0).2.1
    show (s1.clearBitsUp s1.analyzed ABits.analyzed 0 s1.analyzed.size).firstReducible = _
    exact congrArg Prod.snd ((anaSide_li this).trans (anaSide_li q2))
  · rfl

/-- One analysis step on decision level one finishes, on the root level, keeping `first_reducible`. -/
theorem analyzeStep_level1 {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : AStepPre Φ s c)
    (h1 : s.level = 1) :
    ((s.analyzeStepP c).1 = .inl 1 ∨ (s.analyzeStepP c).1 = .inl (-1)) ∧
    ((s.analyzeStepP c).1 = .inl 1 → (s.analyzeStepP c).2.level = 0 ∧
      (s.analyzeStepP c).2.firstReducible = s.firstReducible) := by
  have hco := oneLiteralOnConflictLevel_spec h.cpre
  unfold analyzeStepP
  generalize s.oneLiteralOnConflictLevel c = R at hco ⊢
  obtain ⟨forced, cl, s1⟩ := R
  dsimp only at hco ⊢
  split
  · rename_i hf
    refine ⟨Or.inl rfl, fun _ => ?_⟩
    rw [finishAnalysis_level, finishAnalysis_fr]
    rcases hco with ⟨h1', _⟩ | ⟨_, _, _, hlt, hk⟩ | ⟨h1', _⟩
    · simp [show forced = false from h1'] at hf
    · rw [h1] at hlt
      have := UInt32.lt_iff_toNat_lt.mp hlt
      simp only [UInt32.toNat_one] at this
      exact ⟨UInt32.toNat_inj.mp (by simp only [UInt32.toNat_zero]; omega), congrArg Prod.snd hk⟩
    · simp [show forced = false from h1'] at hf
  rename_i hf
  split
  · exact ⟨Or.inr rfl, fun e => by simp at e⟩
  rename_i h0
  split
  · refine ⟨Or.inl rfl, fun _ => ⟨by rw [finishAnalysis_level, analyzeFailedLiteral_level], ?_⟩⟩
    rw [finishAnalysis_fr, analyzeFailedLiteral_fr]
    rcases hco with ⟨_, h0', _⟩ | ⟨hf', _⟩ | ⟨_, _, hap, -⟩
    · exact absurd (by simp [show cl = 0 from h0']) h0
    · exact absurd (by simp [show forced = true from hf']) hf
    · exact congrArg Prod.snd (anaSide_li hap.ana)
  rename_i h1c
  exfalso
  rcases hco with ⟨_, h0', _⟩ | ⟨hf', _⟩ | ⟨_, hpos, _, hle⟩
  · exact h0 (by simp [show cl = 0 from h0'])
  · exact hf (by simp [show forced = true from hf'])
  · rw [h1] at hle
    have h2 := UInt32.le_iff_toNat_le.mp hle
    simp only [UInt32.toNat_one] at h2 hpos
    have : cl = 1 := UInt32.toNat_inj.mp (by simp only [UInt32.toNat_one]; omega)
    exact h1c (by simp [this])

/-- Analyzing a conflict on decision level one ends on the root level (`assert (!solver->level)`
  after `kissat_analyze` in `lucky.c`) and learns units only, so it keeps `first_reducible`. -/
theorem analyze_level1 {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : AStepPre Φ s c)
    (h1 : s.level = 1) : (s.analyzeP c).1 = 0 → (s.analyzeP c).2.level = 0 ∧
      (s.analyzeP c).2.firstReducible = s.firstReducible := by
  unfold analyzeP
  split
  · intro e; simp at e
  have hq : Quiet (if !s.probing then s.updateAnalysisAverages else s) s := by
    split
    · exact (modifyAverages_quiet _ _).trans ((modifyAverages_quiet _ _).trans (modifyAverages_quiet _ _))
    · exact Quiet.refl _
  have hc01 : (if !s.probing then s.updateAnalysisAverages else s).conflictLit0 = s.conflictLit0 ∧
      (if !s.probing then s.updateAnalysisAverages else s).conflictLit1 = s.conflictLit1 := by
    have := hq.ana; simp only [anaSide, Prod.mk.injEq] at this
    exact ⟨this.2.2.2.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  dsimp only
  generalize (if !s.probing then s.updateAnalysisAverages else s) = s1 at hq hc01 ⊢
  have hA1 := hq.astepPre h hc01
  have hl1 : s1.level = 1 := by rw [hq.same.level]; exact h1
  obtain ⟨hr, hlev⟩ := analyzeStep_level1 hA1 hl1
  have hfr1 : s1.firstReducible = s.firstReducible := congrArg Prod.snd (anaSide_li hq.ana)
  have key : 0 < (s1.analyzeLoopP c).1 → (s1.analyzeLoopP c).2.level = 0 ∧
      (s1.analyzeLoopP c).2.firstReducible = s.firstReducible := by
    rw [analyzeLoopP]
    split
    · rename_i r' t' heq
      rw [heq] at hr hlev
      intro e
      rcases hr with hr | hr
      · cases hr; exact ⟨(hlev rfl).1, (hlev rfl).2.trans hfr1⟩
      · cases hr; simp at e
    · rename_i c' t' heq
      rw [heq] at hr; rcases hr with hr | hr <;> cases hr
  generalize s1.analyzeLoopP c = R at key ⊢
  obtain ⟨r, t⟩ := R
  dsimp only at key ⊢
  intro e
  by_cases hp : r > 0
  · exact key hp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hp)] at e; simp at e

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-! ### The queue invariant at the bumps of the analysis (`FinPre`)

`kissat_bump_analyzed` runs at the end of every analysis round, also after a flagged learning
step (arena exhausted). Each round keeps the activity invariant or, when flagged, at least the
queue invariant (`QPres`), so every state before a bump has `QueueOK` (`anaPre_of`). -/

theorem oneLiteral_zero (s : Solver) (c : CRef) :
    (s.oneLiteralOnConflictLevel c).2.1 = 0 → (s.oneLiteralOnConflictLevel c).2.2 = { s with inconsistent := true } := by
  unfold oneLiteralOnConflictLevel
  dsimp only
  generalize s.conflictLevelLoop c (s.crefSize c) 0 INVALID_LEVEL INVALID_LEVEL 0 INVALID_LIT = R
  obtain ⟨jl, cl, on, fl⟩ := R
  dsimp only
  split
  · intro _; rfl
  · rename_i h0
    intro e
    exfalso; apply h0
    revert e
    generalize (if cl < s.level then s.backtrackAfterConflict cl else s) = s1
    generalize (if s.crefSize c > 2 then (s1.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
      else s1) = s2
    split
    · intro e; simpa using e
    · generalize s2.determineNewLevel jl = D
      obtain ⟨nl, s3⟩ := D
      cases c <;> (intro e; simpa using e)

theorem otfsPre_act {t : Solver} (hlisted : Listed t) (ha : ActInv t) :
    ActInv (otfsTier (INC! t.resetAnalysisButNotAnalyzedLiterals conflicts)) := by
  obtain ⟨r1, -⟩ := resetAnalysis_af t hlisted
  have a7 : AF (otfsTier (INC! t.resetAnalysisButNotAnalyzedLiterals conflicts)) t.resetAnalysisButNotAnalyzedLiterals := by
    unfold otfsTier; split
    · exact (updateTierLimits_af _).trans (incConflicts_af _)
    · exact incConflicts_af _
  exact (a7.trans r1).crel.act ha

/-- The state before the bump of an analysis round has the queue invariant. -/
theorem analyzeStepCore_qok {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : AStepPre Φ s c)
    (ha : ActInv s) : QueueOK (s.analyzeStepCoreP c).2 := by
  have hco := oneLiteralOnConflictLevel_spec h.cpre
  have h0e := oneLiteral_zero s c
  unfold analyzeStepCoreP
  generalize s.oneLiteralOnConflictLevel c = R at hco h0e ⊢
  obtain ⟨forced, cl, s1⟩ := R
  dsimp only at hco h0e ⊢
  split
  · rename_i hf
    rcases hco with ⟨h1, _⟩ | ⟨_, lo, -, -, -⟩ | ⟨h1, _⟩
    · have : forced = false := h1; rw [this] at hf; exact absurd hf (by simp)
    · exact (lo.act (fun y hy => by
        rw [show s.clause.view = [] from List.eq_nil_of_length_eq_zero (by simp [h.clauseEmpty])] at hy
        simp at hy) ha).queueOK
    · have : forced = false := h1; rw [this] at hf; exact absurd hf (by simp)
  rename_i hf
  have hff : forced = false := by simpa using hf
  have hAP : 0 < cl.toNat → APost Φ s c s1 cl := by
    intro hpos
    rcases hco with ⟨_, h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, hap, -⟩
    · have : cl = 0 := h0; rw [this] at hpos; simp at hpos
    · have : forced = true := h1; rw [hff] at this; exact absurd this (by simp)
    · exact hap
  split
  · rename_i h0
    rw [h0e (by simpa using h0)]
    exact QueueOK.of_key rfl ha.queueOK
  rename_i h0
  have hpos : 0 < cl.toNat := by
    have : cl ≠ 0 := by simpa using h0
    have : cl.toNat ≠ 0 := fun e => this (UInt32.toNat_inj.mp (by simpa using e))
    omega
  have hap := hAP hpos
  have hcl1 : s1.clause = s.clause := by have := hap.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  have hw1 : s1.watching = s.watching := by
    have := hap.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.2.2.2.2.2.2.2.2.2.2.1
  have hclean1 : ∀ i b, AnaBit b → s1.abit i b = false := fun i b hb => by rw [hap.bits]; exact h.clean i b hb
  split
  · rename_i h1
    have h1' : cl = 1 := by simpa using h1
    have hFP : FPre Φ s1 c := by
      refine ⟨hap.inv.toSInv (hap.stale.low (by rw [hap.level, h1']; decide)), by rw [hap.level, h1']; rfl, hap.conflict, fun d hd => ?_, hclean1,
        by rw [hcl1]; exact h.clauseEmpty, listed_of_clean hclean1,
        by obtain ⟨k, hk, e⟩ := hap.hasL; exact ⟨k, hk, by rw [e, h1']; rfl⟩⟩
      have := hap.invP d hd; rw [h1'] at this; exact this
    exact ((analyzeFailedLiteral_spec hFP).act (hap.act ha)).queueOK
  · rename_i h1
    have hL2 : 2 ≤ cl.toNat := by
      have : cl ≠ 1 := by simpa using h1
      have : cl.toNat ≠ 1 := fun e => this (UInt32.toNat_inj.mp (by simpa using e))
      omega
    have hA : APreO Φ s1 c cl.toNat := ⟨⟨hap.inv, by rw [hap.level], hpos⟩, hap.conflict, hclean1,
      by rw [hcl1]; exact h.clauseEmpty, hap.hasL, hap.stp, by rw [anaSide_levels hap.ana]; exact h.levelsEmpty, by rw [anaSide_shrinkable hap.ana]; exact h.shrinkEmpty⟩
    obtain ⟨P, hP, hD⟩ := deduceFirstUip_specO hA
    generalize s1.deduceFirstUipClause c = D at hD ⊢
    obtain ⟨o, s2⟩ := D
    rcases hD with ⟨ho, hd⟩ | ⟨s3, uip, p, u, rr, O, hpP, hcov, hsub, he⟩
    · simp only at ho hd
      subst ho
      dsimp only
      have hL := learnDeduced_of hA.base hap.conflict hap.inv hap.stale hap.invP (by rw [hw1]; exact h.cpre.watching)
        (h.marks.congr hap.marks (Flg.vars (flg_of_anaSide hap.ana))) (h.ll.congr hap.ll hap.refs) hd
      rcases hL with h' | h' | ao
      · exact h'.2 (hap.act ha)
      · exact h'.2 (hap.act ha)
      · exact (ao.act (hap.act ha)).queueOK
    · obtain ⟨c', hc', N⟩ := otfs_tail_next hA.base hap.stale hP hap.invP hL2 hap.conflict O hpP hcov hsub
      rw [he]
      generalize otfsTail s3 c (List.filter (fun x => s1.lvl x != 0) (confL s1 c)).length rr uip = T at hc' N
      obtain ⟨o', t⟩ := T
      simp only at hc' N
      subst hc'
      show QueueOK (otfsTier (INC! t.resetAnalysisButNotAnalyzedLiterals conflicts))
      have hAF := O.dinv.af
      have hbits : ∀ i b, t.abit i b = s3.abit i b := by intro i b; unfold abit abits; rw [N.fr.asg]
      have hlisted : Listed t := by
        intro b hb i hi
        rw [hbits] at hi
        rcases hb with rfl | rfl | rfl | rfl
        · have := O.dinv.list i hi; simp [anaList]; rw [N.fr.analyzed]; exact this
        · rw [O.dinv.others i _ (Or.inl rfl)] at hi; exact absurd hi (by simp)
        · rw [O.dinv.others i _ (Or.inr (Or.inl rfl))] at hi; exact absurd hi (by simp)
        · rw [O.dinv.others i _ (Or.inr (Or.inr rfl))] at hi; exact absurd hi (by simp)
      exact (otfsPre_act hlisted (N.act (ActInv.of_key hAF.actKey (hap.act ha)))).queueOK

/-- The precondition of the learning step of an analysis round (`CorePre`): the deduced clause
  satisfies `MinDedPre` (`minimizeDeduced_spec`). -/
theorem corePre_of {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : AStepPre Φ s c) :
    CorePre s c := by
  intro forced cl s1 ho hff h0 h1 s2 hd
  have hco := oneLiteralOnConflictLevel_spec h.cpre
  rw [ho] at hco
  have hpos : 0 < cl.toNat := by
    have : cl ≠ 0 := by simpa using h0
    have : cl.toNat ≠ 0 := fun e => this (UInt32.toNat_inj.mp (by simpa using e))
    omega
  have hap : APost Φ s c s1 cl := by
    rcases hco with ⟨_, h0', _⟩ | ⟨h1', _⟩ | ⟨_, _, hap, -⟩
    · have : cl = 0 := h0'; rw [this] at hpos; simp at hpos
    · have : forced = true := h1'; rw [hff] at this; exact absurd this (by simp)
    · exact hap
  have hcl1 : s1.clause = s.clause := by have := hap.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  have hclean1 : ∀ i b, AnaBit b → s1.abit i b = false := fun i b hb => by rw [hap.bits]; exact h.clean i b hb
  have hL2 : 2 ≤ cl.toNat := by
    have : cl ≠ 1 := by simpa using h1
    have : cl.toNat ≠ 1 := fun e => this (UInt32.toNat_inj.mp (by simpa using e))
    omega
  have hA : APreO Φ s1 c cl.toNat := ⟨⟨hap.inv, by rw [hap.level], hpos⟩, hap.conflict, hclean1,
    by rw [hcl1]; exact h.clauseEmpty, hap.hasL, hap.stp, by rw [anaSide_levels hap.ana]; exact h.levelsEmpty,
    by rw [anaSide_shrinkable hap.ana]; exact h.shrinkEmpty⟩
  obtain ⟨P, hP, hD⟩ := deduceFirstUip_specO hA
  rw [hd] at hD
  rcases hD with ⟨_, hd'⟩ | ⟨s3, uip, p, u, rr, O, hpP, hcov, hsub, he⟩
  · exact (minimizeDeduced_spec hA.base hd'.1).2
  · obtain ⟨c', hc', -⟩ := otfs_tail_next hA.base hap.stale hP hap.invP hL2 hap.conflict O hpP hcov hsub
    rw [← he] at hc'
    exact absurd hc' (by simp)

/-- Every round of the analysis loop has its precondition: `CorePre`, and the queue invariant
  before the bump (`FinPre`). -/
theorem anaReach_pre {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} {u : Solver} {d : CRef}
    (hr : AnaReach s c u d) : AStepPre Φ s c → ActInv s → AnaRoundPre u d := by
  induction hr with
  | here s c =>
    intro h ha
    exact ⟨corePre_of h, fun hm _ _ _ => by rw [analyzeStepCore_eqP]; exact analyzeStepCore_qok h ha⟩
  | next hm hf e _ ih =>
    intro h ha
    have hstep := analyzeStep_spec h
    rw [← analyzeStep_eqP _ _ hm hf] at hstep
    obtain ⟨-, o2, -⟩ := hstep
    rcases o2 with e' | e' | ⟨c'', e', hpre, hcr⟩
    · rw [e] at e'; cases e'
    · rw [e] at e'; cases e'
    · rw [e] at e'; cases e'; exact ih hpre (hcr.act ha)

/-- The precondition of `kissat_analyze` (`AnaPre`) from the analysis precondition and the
  activity invariant. -/
theorem anaPre_of {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : AStepPre Φ s c) (ha : ActInv s) :
    AnaPre s c := by
  intro _ u d hu
  have hq : Quiet s.analyzeStart s := by
    unfold analyzeStart
    split
    · exact (modifyAverages_quiet _ _).trans ((modifyAverages_quiet _ _).trans (modifyAverages_quiet _ _))
    · exact Quiet.refl _
  have hc01 : s.analyzeStart.conflictLit0 = s.conflictLit0 ∧ s.analyzeStart.conflictLit1 = s.conflictLit1 := by
    have := hq.ana; simp only [anaSide, Prod.mk.injEq] at this
    exact ⟨this.2.2.2.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  exact anaReach_pre hu (hq.astepPre h hc01) (ActInv.of_key hq.actKey ha)

end Solver
end LeanKissat
