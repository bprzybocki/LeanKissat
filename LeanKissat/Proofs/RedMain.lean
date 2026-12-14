import LeanKissat.Proofs.CompactP
import LeanKissat.Proofs.RedPre

/-!
# `reduce` keeps the search invariants
-/

namespace LeanKissat
namespace Solver
open Arena

/-! ### `inconsistent` is not changed by the garbage collection -/

theorem flushLoop_incons (lit : Lit) (litFixed : Value) (start : Ref) (ws : WVec) :
    ∀ (s : Solver) (out : WVec) (p : Nat),
    (flushLoop lit litFixed start ws s out p).1.inconsistent = s.inconsistent := by
  intro s out p
  induction s, out, p using flushLoop.induct lit litFixed start ws with
  | case1 s out p hp head hb other hfix ih =>
    rw [flushLoop, dite_eq_left hp]; dsimp only
    rw [ite_eq_left (show watchIsBinary ws[p] = true from hb),
      ite_eq_left (show (vTrue litFixed || vTrue (s.fixedValue (watchLit ws[p]))) = true from hfix)]
    have := ih; simp only [dite_eq_ite] at this; rw [this]
    split
    · have := congrArg Solver.inconsistent (strip_deleteBinary s lit (watchLit ws[p])); exact this
    · rfl
  | case2 s out p hp head hb other hfix ih =>
    rw [flushLoop, dite_eq_left hp]; dsimp only
    rw [ite_eq_left (show watchIsBinary ws[p] = true from hb),
      ite_eq_right (show ¬ (vTrue litFixed || vTrue (s.fixedValue (watchLit ws[p]))) = true from hfix)]
    exact ih
  | case3 s out p hp head hb tail hlt ih =>
    rw [flushLoop, dite_eq_left hp]; dsimp only
    rw [ite_eq_right (show ¬ watchIsBinary ws[p] = true from hb),
      ite_eq_left (show watchRef (ws.get! (p + 1)) < start from hlt)]
    exact ih
  | case4 s out p hp head hb tail hlt ih =>
    rw [flushLoop, dite_eq_left hp]; dsimp only
    rw [ite_eq_right (show ¬ watchIsBinary ws[p] = true from hb),
      ite_eq_right (show ¬ watchRef (ws.get! (p + 1)) < start from hlt)]
    exact ih
  | case5 s out p hp => rw [flushLoop, dite_eq_right hp]

theorem flushAll_incons (u : Solver) (start : Ref) :
    (u.flushAllWatchedClauses start).inconsistent = u.inconsistent := by
  unfold flushAllWatchedClauses
  generalize u.vars.toNat = n
  have : ∀ s i, (flushAllLoop start n s i).inconsistent = s.inconsistent := by
    intro s i
    induction s, i using flushAllLoop.induct start n with
    | case1 s i hi lit ih =>
      rw [flushAllLoop, ite_eq_left hi]; dsimp only
      rw [ih]
      unfold flushWatchedClausesByLiteral
      show (flushLoop _ _ _ _ (s.flushWatchedClausesByLiteral lit start) _ _).1.inconsistent = _
      rw [flushLoop_incons]
      unfold flushWatchedClausesByLiteral
      show (flushLoop _ _ _ _ s _ _).1.inconsistent = _
      rw [flushLoop_incons]
    | case2 s i hi => rw [flushAllLoop, ite_eq_right hi]
  exact this u 0

theorem sweepBinary_incons (s : Solver) (dst src : Ref) (L : SweepLits) :
    (s.sweepBinary dst src L).inconsistent = s.inconsistent := by
  unfold sweepBinary
  dsimp only
  repeat' split
  all_goals rfl

theorem sweepLarge_incons (s : Solver) (dst src : Ref) (n : Nat) (L : SweepLits) (st : SweepState) :
    (s.sweepLarge dst src n L st).1.inconsistent = s.inconsistent := by
  unfold sweepLarge updateLargeReason
  dsimp only
  repeat' split
  all_goals rfl

theorem sweepClause_incons (s : Solver) (m : Lit → Lit) (first : Ref) (st : SweepState) (src : Ref) :
    (s.sweepClause m first st src).1.inconsistent = s.inconsistent := by
  unfold sweepClause
  split
  · rfl
  dsimp only
  rw [sweepLits_arena]
  generalize sweepLits s m (litPos src 0) (s.arena.size src).toNat
    { words := (s.arena.copyWord0 st.dst src).words, qpos := litPos st.dst 0 } 0 = r
  obtain ⟨sat, L⟩ := r
  cases sat
  · have hc : ((!false) = true) = True := by simp
    simp only [hc, ite_true]; split <;> rfl
  · have hc : ((!true) = true) = False := by simp
    simp only [hc, ite_false]
    split
    · rw [sweepBinary_incons]
    · rw [sweepLarge_incons]

theorem sweepLoop_incons (m : Lit → Lit) (first endRef : Ref) (s : Solver) (st : SweepState) (src : Ref) :
    (s.sweepLoop m first endRef st src).1.inconsistent = s.inconsistent :=
  sweepLoop_gen (fun t => t.inconsistent = s.inconsistent) m first endRef
    (fun t st src h => (sweepClause_incons t m first st src).trans h) s st src rfl

theorem sweep_incons (w : Solver) (start : Ref) (m : Lit → Lit) :
    (w.sparseSweepGarbageClauses start m).2.inconsistent = w.inconsistent := by
  unfold sparseSweepGarbageClauses
  dsimp only
  generalize hR : w.sweepLoop m start (UInt32.ofNat w.arena.sizeWards) _ start = R
  have hi : R.1.inconsistent = w.inconsistent := by rw [← hR, sweepLoop_incons]
  obtain ⟨r1, st⟩ := R
  obtain ⟨_, _, _, _, f5⟩ := sweepFinal_fields r1 st.dst st.firstReducible st.lastIrredundant
  have h5 := Flg.inconsistent ((sfields_T f5).flg)
  dsimp only at hi ⊢
  rw [h5, hi]

theorem watchBlocking_incons (t : Solver) (a b : Lit) (r : Ref) :
    (t.watchBlocking a b r).inconsistent = t.inconsistent := rfl

theorem rewatch_incons (t : Solver) (start : Ref) : (t.rewatchClauses start).inconsistent = t.inconsistent := by
  rw [rewatchClauses_list]
  generalize (t.arena.clauseRefsFrom start).toList = L
  induction L generalizing t with
  | nil => rfl
  | cons x L ih =>
    simp only [List.foldl_cons]; rw [ih]
    rw [rewatchClause_eq, watchBlocking_incons, watchBlocking_incons]
    dsimp only [rwS]

theorem sparseCollect_incons (u : Solver) (start : Ref) :
    (u.sparseCollectP false start).inconsistent = u.inconsistent := by
  unfold sparseCollectP
  simp only [Bool.false_eq_true, ite_false]
  have h1 := flushAll_incons u start
  have h2 := sweep_incons (u.flushAllWatchedClauses start) start mapLiteralNoCompact
  generalize (u.flushAllWatchedClauses start).sparseSweepGarbageClauses start mapLiteralNoCompact = R at h2 ⊢
  obtain ⟨res, t⟩ := R
  dsimp only at h2 ⊢
  rw [rewatch_incons]
  split
  · rw [move_incons, h2, h1]
  · rw [h2, h1]

/-! ### Flushing the trail or marking the reasons -/

/-- The large reasons at or after `start` are marked. -/
def RBP (t : Solver) (start : Ref) : Prop :=
  ∀ l, t.IsTrue l → MarkedR t start l → t.arena.reason (t.reasonOf l) = true

/-- In the reduce window a set reason bit of a live clause is the mark of the reason of a true
  literal (`kissat_mark_reason_clauses` sets no other bit, and `RClr` holds before). -/
def RBW (t : Solver) (start : Ref) : Prop :=
  ∀ r, t.LiveRef r → t.arena.reason r = true → ∃ l, t.IsTrue l ∧ MarkedR t start l ∧ t.reasonOf l = r

theorem RBW.of_rf {t s : Solver} {start : Ref} (hrf : RF t s)
    (hr : ∀ y ∈ s.arena.chain 0 s.arena.sizeWards, t.arena.reason y = s.arena.reason y) (h : RBW s start) :
    RBW t start := by
  have hA := hrf.af
  intro r hr' hre
  have hch : r ∈ s.arena.chain 0 s.arena.sizeWards := by
    have := hr'.1; unfold refsL at this; rw [hrf.arena.chain] at this; exact this
  obtain ⟨l, k1, k2, k3⟩ := h r ((hA.liveRef r).mp hr') (by rw [← hr r hch]; exact hre)
  refine ⟨l, by rw [hA.isTrue]; exact k1, ?_, by rw [hA.reasonOf]; exact k3⟩
  unfold MarkedR; rw [hA.lvl, hA.binOf, hA.reasonOf]; exact k2

/-- `kissat_unmark_reason_clauses` clears every set reason bit. -/
theorem rclr_unmark {Φ : (Nat → Bool) → Prop} {c : Solver} {start : Ref} (hw : RBW c start) (hs : SInv Φ c)
    (hu : c.asg.unflushed = 0) : RClr (c.markReasonClauses start false) := by
  obtain ⟨m1, m2, m3⟩ := markReasonClauses_spec c start false hs hu
  intro r hr
  have hch : r ∈ c.arena.chain 0 c.arena.sizeWards := by
    have := hr.1; unfold refsL at this; rw [m1.arena.chain] at this; exact this
  have hrc : c.LiveRef r := ⟨hch, by rw [← (m1.arena.flags hch).1]; exact hr.2⟩
  rcases m3 r hch with e | ⟨l, hT, hM, hro⟩
  · cases hre : c.arena.reason r
    · rw [e, hre]
    · obtain ⟨l, hT, hM, hro⟩ := hw r hrc hre
      rw [← hro]; exact m2 l hT hM
  · rw [← hro]; exact m2 l hT hM

theorem rbp_level0 {Φ : (Nat → Bool) → Prop} {t : Solver} (h : SInv Φ t) (hl : t.level = 0) (start : Ref) :
    RBP t start := by
  intro l ht hm
  have h1 := h.levelOK.trueLe l ht; rw [hl] at h1; simp at h1; have := hm.1; omega

/-- `kissat_backtrack_propagate_and_flush_trail`: on success the state is at the root level and
  propagated; a conflict (asserted impossible in C) flags `notPorted`. -/
theorem bpft_lkey (s : Solver) : LKey s.backtrackPropagateAndFlushTrailG = LKey s := by
  unfold backtrackPropagateAndFlushTrailG
  split
  · unfold backtrackInConsistentState
    have h1 := (updateTargetAndBestPhases_sf s).li
    have h2 := xSide_li (backtrack_xSide s.updateTargetAndBestPhases 0)
    dsimp only
    generalize s.updateTargetAndBestPhases.backtrackWithoutUpdatingPhases 0 = b at h2
    have h3 : LKey (if b.probing then b.probingPropagateG none true else b.searchPropagateG).1 = LKey b := by
      split
      · exact probingPropagate_li b
      · exact searchPropagate_li b
    generalize (if b.probing then b.probingPropagateG none true else b.searchPropagateG) = R at h3
    obtain ⟨t, res⟩ := R
    have h4 : LKey (if res.isSome then { t with notPorted := true } else t) = LKey t := by split <;> rfl
    exact h4.trans (h3.trans (h2.trans h1))
  · rfl

theorem bpft_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s)
    (hp : s.propagate = s.trailL.length) :
    (s.backtrackPropagateAndFlushTrailG.inconsistent = true → ¬ ∃ β, Φ β) ∧
    (s.backtrackPropagateAndFlushTrailG.notPorted = true ∨
      (SearchInv Φ s.backtrackPropagateAndFlushTrailG ∧ IMono s s.backtrackPropagateAndFlushTrailG ∧
       s.backtrackPropagateAndFlushTrailG.propagate = s.backtrackPropagateAndFlushTrailG.trailL.length ∧
       s.backtrackPropagateAndFlushTrailG.level = 0)) := by
  unfold backtrackPropagateAndFlushTrailG
  split
  · rename_i hlv
    have hl0 : s.level ≠ 0 := by simpa using hlv
    unfold backtrackInConsistentState
    have h1 := updateTargetAndBestPhases_sf s
    have hS1 := h1.searchInv hS
    have hl1 : s.updateTargetAndBestPhases.level ≠ 0 := by rw [h1.same.level]; exact hl0
    obtain ⟨b1, b2, b3⟩ := backtrack0_spec hS1 hl1
    dsimp only
    generalize hb : s.updateTargetAndBestPhases.backtrackWithoutUpdatingPhases 0 = b at b1 b2 b3 ⊢
    have hm0 : IMono s b := h1.imono.trans ⟨b2, IMap.of_flg (by rw [← hb]; exact flg_of_anaSide (backtrack_anaSide _ 0))⟩
    -- propagation (search or probing) without changing the level
    have key : IMono b (if b.probing then b.probingPropagateG none true else b.searchPropagateG).1 ∧
        ((if b.probing then b.probingPropagateG none true else b.searchPropagateG).2 = none →
          SearchInv Φ (if b.probing then b.probingPropagateG none true else b.searchPropagateG).1 ∧
          (if b.probing then b.probingPropagateG none true else b.searchPropagateG).1.propagate =
            (if b.probing then b.probingPropagateG none true else b.searchPropagateG).1.trailL.length ∧
          (if b.probing then b.probingPropagateG none true else b.searchPropagateG).1.level = 0) ∧
        (∀ c, (if b.probing then b.probingPropagateG none true else b.searchPropagateG).2 = some c →
          ((if b.probing then b.probingPropagateG none true else b.searchPropagateG).1.inconsistent = true →
            ¬ ∃ β, Φ β)) := by
      have hsp := searchPropagate_spec b1.inv b1.invS
      split
      · obtain ⟨m, hn, hc⟩ := probingProp_spec b1
        obtain ⟨_, e2, _, _⟩ := probingPropagate_sf b
        refine ⟨m, fun h => ⟨(hn h).1, (hn h).2, by rw [e2.same.level, hsp.level, b3]⟩,
          fun c h => (hc c h).2.1⟩
      · obtain ⟨m, hn, hc⟩ := searchProp_spec b1
        exact ⟨m, fun h => ⟨(hn h).1, (hn h).2, by rw [hsp.level, b3]⟩, fun c h => (hc c h).2.1⟩
    generalize (if b.probing then b.probingPropagateG none true else b.searchPropagateG) = R at key ⊢
    obtain ⟨t, res⟩ := R
    obtain ⟨k1, k2, k3⟩ := key
    dsimp only at k1 k2 k3 ⊢
    cases res with
    | none =>
      rw [ite_eq_right (by simp)]
      obtain ⟨n1, n2, n3⟩ := k2 rfl
      exact ⟨n1.incons, Or.inr ⟨n1, hm0.trans k1, n2, n3⟩⟩
    | some c =>
      rw [ite_eq_left (by simp)]
      exact ⟨k3 c rfl, Or.inl rfl⟩
  · rename_i hlv
    have hl0 : s.level = 0 := by simpa using hlv
    exact ⟨hS.incons, Or.inr ⟨hS, IMono.refl s, hp, hl0⟩⟩

theorem flushAndMark_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s)
    (hp : s.propagate = s.trailL.length) (start : Ref) :
    (s.flushAndMarkReasonClausesG start).1 = true ∧
    ((s.flushAndMarkReasonClausesG start).2.inconsistent = true → ¬ ∃ β, Φ β) ∧
    ((s.flushAndMarkReasonClausesG start).2.notPorted = true ∨
      (SearchInvW Φ (s.flushAndMarkReasonClausesG start).2 ∧ IMono s (s.flushAndMarkReasonClausesG start).2 ∧
       (s.flushAndMarkReasonClausesG start).2.propagate = (s.flushAndMarkReasonClausesG start).2.trailL.length ∧
       RBP (s.flushAndMarkReasonClausesG start).2 start ∧ RBW (s.flushAndMarkReasonClausesG start).2 start)) := by
  unfold flushAndMarkReasonClausesG
  split
  · refine ⟨rfl, ?_⟩
    obtain ⟨g1, g2⟩ := bpft_spec hS hp
    refine ⟨g1, ?_⟩
    rcases g2 with g | ⟨n1, n2, n3, n4⟩
    · exact Or.inl g
    · exact Or.inr ⟨n1.w, n2, n3, rbp_level0 n1.inv n4 start,
        fun r hr e => by rw [n1.x.rclr r hr] at e; exact absurd e (by simp)⟩
  · rename_i hu
    obtain ⟨m1, m2, m3⟩ := markReasonClauses_spec s start true hS.inv (by simpa using hu)
    have hasg := m1.asg
    refine ⟨rfl, (m1.searchInvW hS.w).incons, Or.inr ⟨m1.searchInvW hS.w, m1.imono, ?_, fun l ht hm => ?_,
      fun r hr hre => ?_⟩⟩
    · have := congrArg Solver.propagate m1.strip
      have e : (s.markReasonClauses start true).propagate = s.propagate := this
      rw [e, hp]; simp [trailL, hasg]
    · have hT : s.IsTrue l := by unfold IsTrue at *; rw [← hasg]; exact ht
      have hM : MarkedR s start l := by
        unfold MarkedR lvl binOf reasonOf isBinaryReason abit abits reasonIdx at *; rw [← hasg]; exact hm
      have := m2 l hT hM
      have hro : (s.markReasonClauses start true).reasonOf l = s.reasonOf l := by
        unfold reasonOf reasonIdx; rw [hasg]
      rw [hro]; exact this
    · have hch : r ∈ s.arena.chain 0 s.arena.sizeWards := by
        have := hr.1; unfold refsL at this; rw [m1.arena.chain] at this; exact this
      have hrs : s.LiveRef r := ⟨hch, by rw [← (m1.arena.flags hch).1]; exact hr.2⟩
      rcases m3 r hch with e | ⟨l, hT, hM, hro⟩
      · rw [e, hS.x.rclr r hrs] at hre; exact absurd hre (by simp)
      · refine ⟨l, ?_, ?_, ?_⟩
        · unfold IsTrue at hT ⊢; rw [hasg]; exact hT
        · unfold MarkedR lvl binOf reasonOf isBinaryReason abit abits reasonIdx at hM ⊢; rw [hasg]; exact hM
        · unfold reasonOf reasonIdx at hro ⊢; rw [hasg]; exact hro

/-! ### The checked conditions -/

/-- A clause reference of a layout splits it. -/
theorem layout_split_mem {a : Arena} {start : Ref} : ∀ (rest : List Ref) (r : Ref) (e : Nat),
    LayoutTo a r e rest → start ∈ rest →
    ∃ P Q, LayoutTo a r start.toNat P ∧ rest = P ++ Q ∧ LayoutTo a start e Q := by
  intro rest
  induction rest with
  | nil => intro r e _ h; simp at h
  | cons x rest' ih =>
    intro r e hl hm
    have hsort := LayoutTo.sorted hl
    obtain ⟨rfl, hlt, hsh, hnext, hrest⟩ := hl
    by_cases ex : x = start
    · subst ex; exact ⟨[], x :: rest', rfl, by simp, ⟨rfl, hlt, hsh, hnext, hrest⟩⟩
    · have hm' : start ∈ rest' := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h.symm ex
        · exact h
      obtain ⟨P, Q, h1, h2, h3⟩ := ih _ _ hrest hm'
      have hxs : x.toNat < start.toNat := (List.pairwise_cons.mp hsort).1 start hm'
      exact ⟨x :: P, Q, ⟨rfl, hxs, hsh, hnext, h1⟩, by rw [h2]; rfl, h3⟩

/-- The watch lists of the literals beyond the variables are empty (`WatchStruct.high`). -/
theorem high_entries {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) :
    ∀ l, ¬ (IDX l).toNat < s.vars.toNat → s.entries l = [] := by
  intro l hl
  exact hs.ws.high l (by rw [IDX_toNat] at hl; omega)

/-! ### The candidates keep the collection precondition -/

theorem colPre_rf {Φ : (Nat → Bool) → Prop} {x c : Solver} {start : Ref} {P Q : List Ref} (h : ColPre Φ x start P Q)
    (hrf : RF c x) (hr : ∀ y ∈ x.arena.chain 0 x.arena.sizeWards, c.arena.reason y = x.arena.reason y) :
    ColPre Φ c start P Q := by
  have hA := hrf.af
  obtain ⟨f1, _, _, _, _, f6, _, f8, f9⟩ := hrf.fields
  have hl := h.sinv.layout
  have hch := hrf.arena.chain
  have hsw : c.arena.sizeWards = x.arena.sizeWards := by simp [sizeWards, hrf.arena.wsize]
  have hss : ∀ y ∈ x.arena.chain 0 x.arena.sizeWards, c.arena.ext y = x.arena.ext y ∧ c.arena.TermOK y :=
    fun y hy => ⟨hrf.arena.ext y hy, hrf.arena.termOK hl hy⟩
  have hP : ∀ y ∈ P, y ∈ x.arena.chain 0 x.arena.sizeWards := fun y hy => by
    show y ∈ x.refsL; rw [h.refs]; simp [hy]
  have hQ : ∀ y ∈ Q, y ∈ x.arena.chain 0 x.arena.sizeWards := fun y hy => by
    show y ∈ x.refsL; rw [h.refs]; simp [hy]
  refine ⟨hA.sinv h.sinv, fun d hd => ?_, by rw [f8, hA.trailL]; exact h.prop,
    h.lp.congr_ss (fun y hy => hss y (hP y hy)), by unfold refsL; rw [hch]; exact h.refs,
    by rw [hsw]; exact h.lq.congr_ss (fun y hy => hss y (hQ y hy)), fun l ht hl' hb hd hst => ?_,
    fun l hl' => by unfold entries watchesOf at *; rw [f6]; exact h.empty l (by rw [← f9]; exact hl'),
    by rw [f1]; exact h.uf, fun r hr' hg hre => ?_, fun r hr' hg => ?_⟩
  · unfold InvS; rw [hA.invSAt, f8]; exact h.invS d ((hA.inDB d).mp hd)
  · rw [hA.isTrue] at ht; rw [hA.lvl] at hl'; rw [hA.binOf] at hb; rw [hA.reasonOf] at hd hst ⊢
    have := h.rb l ht hl' hb hd hst
    rw [hr _ (reason_live h.sinv.reasons ht hl' hb hd).1]; exact this
  · have hy := hQ r hr'
    obtain ⟨l, k1, k2, k3, k4⟩ := h.rbr r hr' (by rw [← (hrf.arena.flags hy).1]; exact hg)
      (by rw [← hr r hy]; exact hre)
    exact ⟨l, by rw [hA.isTrue]; exact k1, by rw [hA.lvl]; exact k2, by rw [hA.binOf]; exact k3,
      by rw [hA.reasonOf]; exact k4⟩
  · have hy := hP r hr'
    rw [hr r hy]; exact h.rbP r hr' (by rw [← (hrf.arena.flags hy).1]; exact hg)

/-- After marking less useful clauses as garbage, the search invariants still hold. -/
theorem markGarbage_searchInv {Φ : (Nat → Bool) → Prop} {c v : Solver} {start : Ref} {P Q : List Ref}
    (hSc : SearchInvW Φ c) (g1 : stripRFN v = stripRFN c) (hpv : ColPre Φ v start P Q) (_hmv : IrrMono c v)
    (hbv : ∀ i b, AnaBit b → v.abit i b = c.abit i b) (hclv : v.clause = c.clause) (hflv : Flg v = Flg c)
    (hdbv : ∀ d, v.InDB d → c.InDB d) (hrf : v.refsL = c.refsL) (hG : GSet c.arena v.arena) : SearchInvW Φ v := by
  have ef : v.flags = c.flags := by have := congrArg Solver.flags g1; exact this
  have ea : v.asg = c.asg := by have := congrArg Solver.asg g1; exact this
  have ev : v.vars = c.vars := by have := congrArg Solver.vars g1; exact this
  have eq : v.queue = c.queue := by have := congrArg Solver.queue g1; exact this
  have eh : v.scores = c.scores := by have := congrArg Solver.scores g1; exact this
  have es : v.stable = c.stable := by have := congrArg Solver.stable g1; exact this
  have eu : unitsKey v = unitsKey c := by have := congrArg unitsKey g1; exact this
  have hvm : v.marks = c.marks := by have := congrArg Solver.marks g1; exact this
  have hvl : v.lastLearned = c.lastLearned := by have := congrArg Solver.lastLearned g1; exact this
  exact ⟨hpv.sinv, hpv.invS, fun i b hb => by rw [hbv i b hb]; exact hSc.clean i b hb,
    by rw [hclv]; exact hSc.clauseEmpty, fun e => hSc.incons (by rw [← Flg.inconsistent hflv]; exact e),
    by rw [Flg.watching hflv]; exact hSc.watching, hSc.imp.flg hflv,
    hSc.marks.congr hvm ev, hSc.ll.congr hvl hrf,
    hSc.act.of_db (by rw [ef]) ea ev eq eh es (by rw [ef]) eu (fun d hd => Or.inl (hdbv d hd)),
    XInv0.of_gset hSc.inv.layout hG (by have := congrArg Solver.watches g1; exact this)
      (by have := congrArg LKey g1; exact this) hSc.x,
    by have e : v.levels = c.levels := by have := congrArg Solver.levels g1; exact this
       rw [e]; exact hSc.levelsEmpty,
    by have e : v.shrinkable = c.shrinkable := by have := congrArg Solver.shrinkable g1; exact this
       rw [e]; exact hSc.shrinkEmpty,
    by have e : v.analyzed = c.analyzed := by have := congrArg Solver.analyzed g1; exact this
       rw [e]; exact hSc.anaEmpty,
    hSc.cap.mono (SzMono.of_eq (by have := congrArg Solver.size g1; exact this) (by rw [ea]) (by rw [ea]) (by rw [ea])
      (by rw [ea]) (by have := congrArg (fun x => x.watches.size) g1; exact this) (by rw [hvm]) (by rw [ef])
      (by rw [eq]) (by rw [eq]) (by rw [eh]) (by rw [eh])) ev⟩

/-- The non-compacting sparse collection keeps the search invariants. -/
theorem collect_false_out {Φ : (Nat → Bool) → Prop} {v : Solver} {start : Ref} {P Q : List Ref}
    (hSv : SearchInvW Φ v) (hpv : ColPre Φ v start P Q)
    (hst : ∀ c, v.LiveRef c → v.arena.redundant c = true → start ≤ c) :
    ((v.sparseCollectP false start).inconsistent = true → ¬ ∃ β, Φ β) ∧
    (Flagged (v.sparseCollectP false start) ∨
      (SearchInv Φ (v.sparseCollectP false start) ∧ IMono v (v.sparseCollectP false start) ∧
        actF (v.sparseCollectP false start).flags = actF v.flags ∧
        fxS (v.sparseCollectP false start).flags = fxS v.flags ∧ (v.sparseCollectP false start).vars = v.vars ∧
        (v.sparseCollectP false start).asg.values = v.asg.values ∧ (v.sparseCollectP false start).queue = v.queue ∧
        (v.sparseCollectP false start).scores = v.scores ∧ (v.sparseCollectP false start).stable = v.stable ∧
        ∃ N, (v.sparseCollectP false start).refsL = P ++ N ∧
          ∀ n ∈ N, (v.sparseCollectP false start).arena.shrunken n = false)) := by
  have hinc : (v.sparseCollectP false start).inconsistent = true → ¬ ∃ β, Φ β := by
    rw [sparseCollect_incons]; exact hSv.incons
  rcases sparseCollect_spec hpv hSv.x.li with hf | ⟨N, hC⟩
  · exact ⟨hinc, Or.inl (Or.inr (Or.inr hf))⟩
  · obtain ⟨f1, f2, f3⟩ := hC.final hpv
    have hll : LLOK (v.sparseCollectP false start) := by
      intro i hi hne
      exfalso; apply hne
      rw [hC.llReset] at hi ⊢
      have : i < 4 := by simpa using hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
    have hactF : ActInv (v.sparseCollectP false start) :=
      hSv.act.of_memA (by rw [hC.act]) (by rw [hC.asg]) (by rw [hC.asg]) (by rw [hC.asg]) hC.vars hC.fq.1 hC.fq.2.1
        hC.fq.2.2 hC.fx (unitsKey_eq hC.units (Flg.importLit hC.flg) (Flg.importBits hC.flg) (Flg.exportMap hC.flg) (Flg.extend hC.flg))
        (fun d hd x hx => hC.dbMem hpv hd hx)
    refine ⟨hinc, Or.inr ⟨⟨f1, f2, fun i b hb => ?_, ?_, hinc, ?_, ?_,
      hSv.marks.congr hC.marks hC.vars, hll, hactF, hC.xinv hpv hSv.x hst,
      by rw [hC.levels]; exact hSv.levelsEmpty, by rw [hC.shrinkable]; exact hSv.shrinkEmpty, by rw [hC.analyzed]; exact hSv.anaEmpty,
      hSv.cap.mono (SzMono.of_eq hC.size (by rw [hC.asg]) (by rw [hC.asg]) hC.rsz.1 hC.rsz.2 hC.wsz
        (by rw [hC.marks]) (congrArg Prod.snd hC.fx) (by rw [hC.fq.1]) (by rw [hC.fq.1]) (by rw [hC.fq.2.1])
        (by rw [hC.fq.2.1])) hC.vars⟩, IMono.of f3 hC.flg, hC.act, hC.fx, hC.vars, by rw [hC.asg], hC.fq.1, hC.fq.2.1, hC.fq.2.2,
      N, hC.refs, hC.shr⟩⟩
    · rw [hC.bits i b hb]; exact hSv.clean i b hb
    · rw [hC.clause]; exact hSv.clauseEmpty
    · rw [Flg.watching hC.flg]; exact hSv.watching
    · exact hSv.imp.flg hC.flg

/-- The outcome required by `ReduceOK`. -/
def ROut (Φ : (Nat → Bool) → Prop) (s t : Solver) : Prop :=
  (t.inconsistent = true → ¬ ∃ β, Φ β) ∧ (Flagged t ∨ (SearchInv Φ t ∧ IMono s t))

theorem flushAndMark_fr {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (start : Ref) :
    (s.flushAndMarkReasonClausesG start).2.firstReducible = s.firstReducible := by
  unfold flushAndMarkReasonClausesG
  split
  · exact LKey.fr (bpft_lkey s)
  · rename_i hu
    have := congrArg Solver.firstReducible (markReasonClauses_spec s start true hs (by simpa using hu)).1.strip
    exact this

theorem ColPre.setFr {Φ : (Nat → Bool) → Prop} {u : Solver} {start : Ref} {P Q : List Ref} (h : ColPre Φ u start P Q)
    (v : Ref) : ColPre Φ { u with firstReducible := v } start P Q :=
  ⟨(show Same { u with firstReducible := v } u from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).sinv h.sinv,
    h.invS, h.prop, h.lp, h.refs, h.lq, h.rb, h.empty, h.uf, h.rbr, h.rbP⟩

theorem IMono.setFr (s : Solver) (v : Ref) : IMono s { s with firstReducible := v } :=
  IMono.of (IrrMono.of_eq rfl rfl rfl) rfl

theorem fm_unflushed {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) (hp : s.propagate = s.trailL.length)
    (huf : s.level = 0 → s.asg.unflushed = 0) (start : Ref) :
    (s.flushAndMarkReasonClausesG start).2.notPorted = true ∨ (s.flushAndMarkReasonClausesG start).2.asg.unflushed = 0 := by
  unfold flushAndMarkReasonClausesG
  split
  · rcases bpft_unflushed s huf with h | h
    · exact Or.inl h
    obtain ⟨_, g2⟩ := bpft_spec hS hp
    rcases g2 with g | ⟨_, _, _, n4⟩
    · exact Or.inl g
    · exact Or.inr (h n4)
  · rename_i hu
    have hu0 : s.asg.unflushed = 0 := by simpa using hu
    obtain ⟨m1, _⟩ := markReasonClauses_spec s start true hS.inv hu0
    right; rw [m1.asg]; exact hu0

theorem reduceFrom_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s)
    (hp : s.propagate = s.trailL.length) (huf : s.level = 0 → s.asg.unflushed = 0) (start : Ref)
    (hst : start = s.firstReducible) (hne : start ≠ INVALID_REF) :
    ROut Φ s (s.reduceFromP false start) := by
  obtain ⟨a1, a2, a3⟩ := flushAndMark_spec hS hp start
  have a4 := fm_unflushed hS hp huf start
  have afr := flushAndMark_fr hS.inv start
  unfold reduceFromP
  dsimp only
  generalize s.flushAndMarkReasonClausesG start = R at a1 a2 a3 a4 afr ⊢
  obtain ⟨ok, x⟩ := R
  dsimp only at a1 a2 a3 a4 afr ⊢
  subst a1
  rw [ite_eq_right (by simp)]
  by_cases hnp : x.notPorted = true
  · rw [ite_eq_left hnp]; exact ⟨a2, Or.inl (Or.inr (Or.inr hnp))⟩
  rw [ite_eq_right hnp]
  rcases a3 with h | ⟨hx, hmx, hpx, hrb, hrw⟩
  · exact absurd h hnp
  have hlx := hx.inv.layout
  -- `first_reducible` is a clause reference
  have hstm : start ∈ x.arena.chain 0 x.arena.sizeWards := by
    rcases hx.x.fr.bnd with g | g
    · exact absurd (show start = INVALID_REF by rw [hst, ← afr]; exact g) hne
    · rw [hst, ← afr]; exact g
  obtain ⟨P, Q, hP, hPQ, hQ⟩ := layout_split_mem _ 0 _ (layoutFrom_iff.mp hlx.chain) hstm
  have hpre : ColPre Φ x start P Q :=
    ⟨hx.inv, hx.invS, hpx, hP, hPQ, hQ, fun l ht hl hb hd hst => hrb l ht ⟨hl, hb, hd, hst⟩,
      high_entries hx.inv, a4.resolve_left hnp,
      fun r hr hg hre => by
        obtain ⟨l, k1, ⟨k2, k3, -, -⟩, k4⟩ :=
          hrw r ⟨by show r ∈ x.arena.chain 0 x.arena.sizeWards; rw [hPQ]; simp [hr], hg⟩ hre
        exact ⟨l, k1, k2, k3, k4⟩,
      fun r hr hg => by
        cases hre : x.arena.reason r
        · rfl
        · exfalso
          obtain ⟨l, -, ⟨-, -, -, k⟩, k4⟩ :=
            hrw r ⟨by show r ∈ x.arena.chain 0 x.arena.sizeWards; rw [hPQ]; simp [hr], hg⟩ hre
          rw [k4, UInt32.le_iff_toNat_le] at k
          have := (hP.mem_bounds r hr).2.1
          have := wardsOfClause_pos (x.arena.ext r)
          omega⟩
  have hQc : x.arena.chain start x.arena.sizeWards = Q := hQ.chain_eq _ (by have := hQ.length_le; omega)
  have hQsub : ∀ y ∈ x.arena.chain start x.arena.sizeWards, y ∈ x.arena.chain 0 x.arena.sizeWards := by
    intro y hy; rw [hQc] at hy; rw [hPQ]; simp [hy]
  have hstx : ∀ c, x.LiveRef c → x.arena.redundant c = true → start ≤ c := fun c hc hcr => by
    rw [hst, ← afr]; exact (hx.x.fr.le c hc hcr).2
  have hfrx := cfr_frok hlx hP hPQ hQ hstx
  obtain ⟨c1, c2, c3⟩ := collectReducibles_spec x start hlx hQsub
  generalize x.collectReducibles start = C at c1 c2 c3 ⊢
  obtain ⟨ro, c⟩ := C
  dsimp only at c1 c2 c3 ⊢
  have hpc : ColPre Φ c start P Q := colPre_rf (hpre.setFr _) c1 c2
  have hSc : SearchInvW Φ c := c1.searchInvW (hx.setFr _ hfrx)
  have hmc : IMono s c := (hmx.trans (IMono.setFr x _)).trans c1.imono
  cases ro with
  | none =>
    dsimp only
    obtain ⟨m1, _⟩ := markReasonClauses_spec c start false hSc.inv hpc.uf
    have hSd := (m1.searchInvW hSc).full (rclr_unmark (RBW.of_rf c1 c2 hrw) hSc.inv hpc.uf)
    exact ⟨hSd.incons, Or.inr ⟨hSd, hmc.trans m1.imono⟩⟩
  | some reds =>
    dsimp only
    obtain ⟨hne, hreds⟩ := c3 reds rfl
    have hlc : c.arena.Layout := c1.arena.layout hlx
    have hcch : c.arena.chain 0 c.arena.sizeWards = x.arena.chain 0 x.arena.sizeWards := c1.arena.chain
    unfold markLessUsefulClausesAsGarbage
    dsimp only
    generalize hn : (min _ _ : Nat) = n
    have hsorted := sorted_cands (x := x) (c := c) (start := start) reds hQ hQc
      (fun y hy => by rw [hcch, hPQ]; simp [hy])
      hreds (fun y hy => (c1.arena.flags (show y ∈ x.arena.chain 0 x.arena.sizeWards by rw [hPQ]; simp [hy])).2.1)
      (fun y hy => c2 y (by rw [hPQ]; simp [hy])) n (by rw [← hn]; exact Nat.min_le_right _ _)
    obtain ⟨g1, g2⟩ := markGarbageLoop_spec start _ n c hlc hsorted c 0 rfl (GSame.refl _ _)
    generalize markGarbageLoop (Radix.radixSortArray64 (·.rank) reds) n c 0 = v at g1 g2 ⊢
    obtain ⟨hpv, hmv, hbv, hclv, hflv, hdbv⟩ := gsame_colPre hpc g1 g2
    have hSv := markGarbage_searchInv hSc g1 hpv hmv hbv hclv hflv hdbv (by unfold refsL; rw [g2.chain hlc]) g2.gset
    have hstv : ∀ y, v.LiveRef y → v.arena.redundant y = true → start ≤ y := by
      intro y hy hyr
      have G := g2.gset
      have hch := G.chain hlc
      have hy1 : y ∈ c.arena.chain 0 c.arena.sizeWards := by
        have := hy.1; unfold refsL at this; rw [hch] at this; exact this
      have hyc : c.LiveRef y := ⟨hy1, by
        cases e : c.arena.garbage y
        · rfl
        · have := (G.flags hy1).2.2 e; rw [hy.2] at this; exact absurd this (by simp)⟩
      have hyr' : c.arena.redundant y = true := by rw [← (G.flags hy1).1]; exact hyr
      have hA := c1.af
      have hyx := (hA.liveRef y).mp hyc
      exact hstx y hyx (by rw [← (hA.arena.flags hyx.1).2.1]; exact hyr')
    obtain ⟨o1, o2⟩ := collect_false_out hSv hpv hstv
    exact ⟨o1, o2.imp id (fun ⟨a, b, _⟩ => ⟨a, hmc.trans ((IMono.of hmv hflv).trans b)⟩)⟩

/-! ### `kissat_reduce` -/

/-- A search frame that also keeps the stop flags. -/
structure SFF (t s : Solver) : Prop where
  sf : SFr t s
  fl : Flagged s → Flagged t

theorem ROut.sff {Φ : (Nat → Bool) → Prop} {s0 t u : Solver} (h : ROut Φ s0 t) (hf : SFF u t) : ROut Φ s0 u := by
  refine ⟨fun e => h.1 (by rw [← Flg.inconsistent hf.sf.flg]; exact e), ?_⟩
  rcases h.2 with hfl | ⟨hS, hm⟩
  · exact Or.inl (hf.fl hfl)
  · exact Or.inr ⟨hf.sf.searchInv hS, hm.trans hf.sf.imono⟩

theorem flagged_of_eq {s t : Solver} (h1 : t.notPorted = s.notPorted) (h2 : t.overflowed = s.overflowed)
    (h3 : t.outOfResources = s.outOfResources) : Flagged s → Flagged t := by
  unfold Flagged; rw [h1, h2, h3]; exact id

theorem classify_sff (s : Solver) : SFF s.classify s := by
  refine ⟨classify_sf s, flagged_of_eq ?_ ?_ ?_⟩ <;> (unfold classify; dsimp only; split <;> rfl)

theorem conflictsPlus_flagged (s : Solver) (d : UInt64) : Flagged s → Flagged (s.conflictsPlus d).2 := by
  unfold conflictsPlus; dsimp only; split
  · intro _; exact Or.inl rfl
  · exact id

theorem updateReduceLimit_sff (s : Solver) : SFF s.updateReduceLimit s := by
  unfold updateReduceLimit
  dsimp only
  have h1 := conflictsPlus_sf s
    (s.updateConflictLimitDelta s.options.reduceint s.stats.reductions kSqrt false (UInt64.ofNat s.options.reduceint))
  have h2 := conflictsPlus_flagged s
    (s.updateConflictLimitDelta s.options.reduceint s.stats.reductions kSqrt false (UInt64.ofNat s.options.reduceint))
  generalize s.conflictsPlus (s.updateConflictLimitDelta s.options.reduceint s.stats.reductions kSqrt false
    (UInt64.ofNat s.options.reduceint)) = R at h1 h2 ⊢
  obtain ⟨lim, t⟩ := R
  dsimp only at h1 h2 ⊢
  have h3 : SFr { t with limits := { t.limits with reduceConflicts := lim } } t := by sf_rfl
  exact ⟨h3.trans h1, fun hf => (h2 hf)⟩

theorem reduce_prefix_sff (s : Solver) : SFF (INC! s reductions).computeAndSetTierLimits s := by
  refine ⟨by unfold computeAndSetTierLimits; sf_rfl, id⟩

theorem last_sff (s : Solver) : SFF { s with last := { s.last with conflictsReduce := s.nConflicts } } s :=
  ⟨by sf_rfl, id⟩

end Solver
end LeanKissat
