import LeanKissat.Proofs.CompactSweep

/-!
# One clause of the compacting sweep against the non-compacting one
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The solver without the fields where the compacting and the non-compacting runs differ. -/
def stripC (s : Solver) : Solver :=
  { s with arena := default, watches := #[], flags := default, stats := default, importLit := U32Vec.empty, importBits := ByteArray.empty, exportMap := U32Vec.empty }

theorem stripC_asg {a b : Solver} (h : stripC b = stripC a) : b.asg = a.asg := by
  have := congrArg Solver.asg h; exact this
theorem stripC_vars {a b : Solver} (h : stripC b = stripC a) : b.vars = a.vars := by
  have := congrArg Solver.vars h; exact this
theorem stripC_np {a b : Solver} (h : stripC b = stripC a) : b.notPorted = a.notPorted := by
  have := congrArg Solver.notPorted h; exact this

/-- The watch lists of the compacting run are the renamed watch lists of the other run. -/
structure WRel (m : Lit → Lit) (mv : Lit → Prop) (a b : Solver) : Prop where
  ent : ∀ L, mv L → b.entries (m L) = (a.entries L).map (renE m)
  free : ∀ l, (∀ L, mv L → m L ≠ l) → b.entries l = []
  nmv : ∀ L, ¬ mv L → a.entries L = []
  wordsB : ∀ l, WordsOK (b.watchesOf l).data.toList
  wordsA : ∀ l, WordsOK (a.watchesOf l).data.toList
  wsz : b.watches.size = a.watches.size
  kept : ∀ L, mv L → ∀ e ∈ a.entries L, match e with
    | .bin o => mv o
    | .large bl _ => mv bl

/-- The literal map on the moved literals. -/
structure MvMap (m : Lit → Lit) (mv : Lit → Prop) (W : Nat) : Prop where
  inj : ∀ L L', mv L → mv L' → m L = m L' → L = L'
  lt : ∀ L, mv L → L.toNat < W ∧ (m L).toNat < W ∧ L.toNat < 2 ^ 31 ∧ (m L).toNat < 2 ^ 31

theorem WRel.watchBinary {m : Lit → Lit} {mv : Lit → Prop} {a b : Solver} (h : WRel m mv a b)
    (hM : MvMap m mv a.watches.size) {x y : Lit} (hx : mv x) (hy : mv y) :
    WRel m mv (a.watchBinary x y) (b.watchBinary (m x) (m y)) := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hM.lt x hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hM.lt y hy
  obtain ⟨a1, a2, a3⟩ := watchBinary_entries a x y hx1 hy1 hx3 hy3 h.wordsA
  obtain ⟨b1, b2, b3⟩ := watchBinary_entries b (m x) (m y) (by rw [h.wsz]; exact hx2) (by rw [h.wsz]; exact hy2)
    hx4 hy4 h.wordsB
  refine ⟨fun L hL => ?_, fun l hl => ?_, fun L hL => ?_, b1, a1, by rw [b3, a3, h.wsz], fun L hL e he => ?_⟩
  · rw [b2, a2, h.ent L hL]
    by_cases e1 : L = x
    · subst e1
      by_cases e2 : L = y
      · subst e2; simp [renE]
      · have : m L ≠ m y := fun h' => e2 (hM.inj _ _ hL hy h')
        simp [e2, this, renE]
    · have h1 : m L ≠ m x := fun h' => e1 (hM.inj _ _ hL hx h')
      by_cases e2 : L = y
      · subst e2; simp [e1, h1, renE]
      · have h2 : m L ≠ m y := fun h' => e2 (hM.inj _ _ hL hy h')
        simp [e1, e2, h1, h2]
  · have h1 : l ≠ m x := fun e => hl x hx e.symm
    have h2 : l ≠ m y := fun e => hl y hy e.symm
    rw [b2, h.free l hl]; simp [h1, h2]
  · have h1 : L ≠ x := fun e => hL (e ▸ hx)
    have h2 : L ≠ y := fun e => hL (e ▸ hy)
    rw [a2, h.nmv L hL]; simp [h1, h2]
  · rw [a2] at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact h.kept L hL e he
      · split at he
        · simp at he; subst he; exact hy
        · simp at he
    · split at he
      · simp at he; subst he; exact hx
      · simp at he

/-- The state relation during the sweep (start `0`): equal except for the arena, the watch lists, the
  import maps, the flags and the statistics; the new clauses `N` are mapped by `m`; the words from
  `4 * src` on are equal. -/
structure SwR (m : Lit → Lit) (mv : Lit → Prop) (N : List Ref) (dst src : Ref) (a b : Solver) : Prop where
  strip : stripC b = stripC a
  wsize : b.arena.words.size = a.arena.words.size
  hi : ∀ j, 4 * src.toNat ≤ j → b.arena.words.get! j = a.arena.words.get! j
  cl : ∀ x ∈ N, b.arena.word0 x = a.arena.word0 x ∧ b.arena.searched x = a.arena.searched x ∧
    b.arena.size x = a.arena.size x ∧ ∀ i < (a.arena.size x).toNat, b.arena.lit x i = m (a.arena.lit x i)
  below : ∀ x ∈ N, 4 * x.toNat + 3 + (a.arena.size x).toNat ≤ 4 * dst.toNat
  wat : WRel m mv a b
  clK : ∀ x ∈ N, ∀ i < (a.arena.size x).toNat, mv (a.arena.lit x i)


theorem stripC_stats {a b : Solver} (h : stripC b = stripC a) (x y : Counters) :
    stripC { b with stats := x } = stripC { a with stats := y } := by
  have : stripC { b with stats := x } = stripC b := rfl
  rw [this, h]; rfl

theorem reasonMoves_congr {a b : Solver} (h : stripC b = stripC a) (f : Lit) (o : Ref) :
    b.reasonMoves f o = a.reasonMoves f o := by
  unfold reasonMoves isBinaryReason reasonIdx abit abits; rw [stripC_asg h, stripC_vars h]

/-- The statistics prefix of `sweepBinary`. -/
def sbPre (s : Solver) (dst : Ref) : Solver :=
  let s := INC! s clauses_binary
  if s.arena.redundant dst then DEC! s clauses_redundant else DEC! s clauses_irredundant

/-- The rest of `sweepBinary`. -/
def sbTail (u : Solver) (dst src : Ref) (L : SweepLits) : Solver :=
  let u := u.watchBinary L.mfirst L.msecond
  if u.arena.reason dst then
    if u.reasonMoves L.forced src && L.other != INVALID_LIT then
      let fidx := IDX L.forced
      let u := u.setABit fidx ABits.binary true
      { u with asg := { u.asg with aReason := u.asg.aReason.set! fidx.toNat L.other } }
    else { u with notPorted := true }
  else u

theorem sweepBinary_split (s : Solver) (dst src : Ref) (L : SweepLits) :
    s.sweepBinary dst src L = sbTail (sbPre s dst) dst src L := rfl

theorem sbPre_fields (s : Solver) (dst : Ref) :
    (sbPre s dst).arena = s.arena ∧ (sbPre s dst).watches = s.watches ∧ stripC (sbPre s dst) = stripC s := by
  unfold sbPre; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

theorem WRel.congr {m : Lit → Lit} {mv : Lit → Prop} {a b a' b' : Solver} (h : WRel m mv a b)
    (ha : a'.watches = a.watches) (hb : b'.watches = b.watches) : WRel m mv a' b' := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := h
  have e1 : ∀ l, b'.entries l = b.entries l := fun l => by simp [entries, watchesOf, hb]
  have e2 : ∀ l, a'.entries l = a.entries l := fun l => by simp [entries, watchesOf, ha]
  exact ⟨fun L hL => by rw [e1, e2]; exact w1 L hL, fun l hl => by rw [e1]; exact w2 l hl,
    fun L hL => by rw [e2]; exact w3 L hL, fun l => by simp only [watchesOf, hb]; exact w4 l,
    fun l => by simp only [watchesOf, ha]; exact w5 l, by rw [hb, ha]; exact w6,
    fun L hL e he => by rw [e2] at he; exact w7 L hL e he⟩

theorem stripC_modifyWatches (x : Solver) (l : Lit) (f : WVec → WVec) : stripC (x.modifyWatches l f) = stripC x := rfl

theorem stripC_watchBinary (x : Solver) (a b : Lit) : stripC (x.watchBinary a b) = stripC x := by
  unfold watchBinary watchOther; rw [stripC_modifyWatches, stripC_modifyWatches]

/-- The tail of `sweepBinary` on related states. -/
theorem sbTail_couple {m : Lit → Lit} {mv : Lit → Prop} {ua ub : Solver} {dst src : Ref} {La Lb : SweepLits}
    (h : stripC ub = stripC ua) (hrea : ub.arena.reason dst = ua.arena.reason dst)
    (hf : Lb.forced = La.forced) (ho : Lb.other = La.other) (hm1 : Lb.mfirst = m La.mfirst)
    (hm2 : Lb.msecond = m La.msecond) (hW : WRel m mv ua ub) (hM : MvMap m mv ua.watches.size)
    (hv1 : mv La.mfirst) (hv2 : mv La.msecond) :
    stripC (sbTail ub dst src Lb) = stripC (sbTail ua dst src La) ∧
    (sbTail ub dst src Lb).arena = ub.arena ∧ (sbTail ua dst src La).arena = ua.arena ∧
    WRel m mv (sbTail ua dst src La) (sbTail ub dst src Lb) := by
  have hW2 := hW.watchBinary hM hv1 hv2
  have hs2 : stripC (ub.watchBinary (m La.mfirst) (m La.msecond)) = stripC (ua.watchBinary La.mfirst La.msecond) := by
    rw [stripC_watchBinary, stripC_watchBinary]; exact h
  have hrm := reasonMoves_congr hs2 La.forced src
  have ea : (ua.watchBinary La.mfirst La.msecond).arena = ua.arena := (watchBinary_fields _ _ _).1
  have eb : (ub.watchBinary (m La.mfirst) (m La.msecond)).arena = ub.arena := (watchBinary_fields _ _ _).1
  have hr2 : (ub.watchBinary (m La.mfirst) (m La.msecond)).arena.reason dst =
      (ua.watchBinary La.mfirst La.msecond).arena.reason dst := by rw [ea, eb]; exact hrea
  unfold sbTail
  rw [hm1, hm2, hf, ho]
  generalize ua.watchBinary La.mfirst La.msecond = va at hW2 hs2 hrm hr2 ea
  generalize ub.watchBinary (m La.mfirst) (m La.msecond) = vb at hW2 hs2 hrm hr2 eb
  have hasg : vb.asg = va.asg := stripC_asg hs2
  by_cases hr : va.arena.reason dst = true
  · rw [ite_eq_left hr, ite_eq_left (hr2.trans hr), hrm]
    by_cases hg : (va.reasonMoves La.forced src && La.other != INVALID_LIT) = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      refine ⟨?_, eb, ea, hW2.congr rfl rfl⟩
      have e : ∀ x : Solver, stripC { x.setABit (IDX La.forced) ABits.binary true with
          asg := { (x.setABit (IDX La.forced) ABits.binary true).asg with
            aReason := (x.setABit (IDX La.forced) ABits.binary true).asg.aReason.set! (IDX La.forced).toNat La.other } } =
          { stripC x with asg := { (x.setABit (IDX La.forced) ABits.binary true).asg with
            aReason := (x.setABit (IDX La.forced) ABits.binary true).asg.aReason.set! (IDX La.forced).toNat La.other } } :=
        fun _ => rfl
      rw [e, e, hs2]
      have : vb.setABit (IDX La.forced) ABits.binary true = { vb with asg := (va.setABit (IDX La.forced) ABits.binary true).asg } := by
        unfold setABit abits; rw [hasg]
      rw [this]
    · rw [ite_eq_right hg, ite_eq_right hg]
      refine ⟨?_, eb, ea, hW2.congr rfl rfl⟩
      show { stripC vb with notPorted := true } = { stripC va with notPorted := true }
      rw [hs2]
  · rw [ite_eq_right hr, ite_eq_right (by rw [hr2]; exact hr)]
    exact ⟨hs2, eb, ea, hW2⟩


/-- The reason update of `sweepLarge`. -/
def slReason (u : Solver) (dst src : Ref) (f : Lit) : Solver :=
  if u.arena.reason dst then u.updateLargeReasonFrom f src dst else u

/-- The end of `sweepLarge`. -/
def slEnd (u : Solver) (dst : Ref) (st : SweepState) : Solver × SweepState :=
  let nextDst := u.arena.nextClause dst
  let st := if u.arena.redundant dst then
      { st with firstReducible := if st.firstReducible.isNone then some dst else st.firstReducible,
                firstRedundant := if st.firstRedundant.isNone then some dst else st.firstRedundant }
    else { st with lastIrredundant := some dst }
  (u, { st with dst := nextDst })

theorem sweepLarge_split (s : Solver) (dst src : Ref) (newSize : Nat) (L : SweepLits) (st : SweepState) :
    s.sweepLarge dst src newSize L st =
      slEnd (slReason { (if newSize < 3 then { s with notPorted := true } else s) with
        arena := largeArena (if newSize < 3 then { s with notPorted := true } else s).arena dst newSize }
        dst src L.forced) dst st := rfl

theorem stripC_arena (x : Solver) (A : Arena) : stripC { x with arena := A } = stripC x := rfl

theorem stripC_notPorted {a b : Solver} (h : stripC b = stripC a) (v : Bool) :
    stripC { b with notPorted := v } = stripC { a with notPorted := v } := by
  show { stripC b with notPorted := v } = { stripC a with notPorted := v }; rw [h]

theorem reasonMoves_arena (x : Solver) (A : Arena) (f : Lit) (o : Ref) :
    ({ x with arena := A } : Solver).reasonMoves f o = x.reasonMoves f o := rfl

/-- The reason update of `sweepLarge` on related states. -/
theorem slReason_couple {ua ub : Solver} {dst src : Ref} {f : Lit} (h : stripC ub = stripC ua)
    (hr : ub.arena.reason dst = ua.arena.reason dst) :
    stripC (slReason ub dst src f) = stripC (slReason ua dst src f) ∧
    (slReason ub dst src f).watches = ub.watches ∧ (slReason ua dst src f).watches = ua.watches ∧
    ∃ c : Bool, (slReason ua dst src f).arena = (if c then ua.arena.setReason dst false else ua.arena) ∧
      (slReason ub dst src f).arena = (if c then ub.arena.setReason dst false else ub.arena) := by
  have hrm := reasonMoves_congr h f src
  have hasg := stripC_asg h
  unfold slReason
  by_cases e1 : ua.arena.reason dst = true
  · rw [ite_eq_left e1, ite_eq_left (hr.trans e1)]
    unfold updateLargeReasonFrom
    rw [hrm]
    by_cases e2 : ua.reasonMoves f src = true
    · rw [ite_eq_left e2, ite_eq_left e2]
      unfold updateLargeReason
      have hri : ub.reasonIdx (IDX f) = ua.reasonIdx (IDX f) := by unfold reasonIdx; rw [hasg]
      dsimp only
      rw [hri]
      by_cases e3 : (ua.reasonIdx (IDX f) != dst) = true
      · rw [ite_eq_left e3, ite_eq_left e3]
        refine ⟨?_, rfl, rfl, true, rfl, rfl⟩
        show { stripC ub with asg := { ub.asg with aReason := ub.asg.aReason.set! (IDX f).toNat dst } } =
          { stripC ua with asg := { ua.asg with aReason := ua.asg.aReason.set! (IDX f).toNat dst } }
        rw [h, hasg]
      · rw [ite_eq_right e3, ite_eq_right e3]
        exact ⟨h, rfl, rfl, true, rfl, rfl⟩
    · rw [ite_eq_right e2, ite_eq_right e2]
      exact ⟨stripC_notPorted h true, rfl, rfl, false, rfl, rfl⟩
  · rw [ite_eq_right e1, ite_eq_right (by rw [hr]; exact e1)]
    exact ⟨h, rfl, rfl, false, rfl, rfl⟩


/-- `sweepClause` after the literal phase (result `r`). -/
def scTail (s : Solver) (first : Ref) (st : SweepState) (src : Ref) (r : Bool × SweepLits) : Solver × SweepState :=
  let L := r.2
  let s := { s with arena := { words := L.words } }
  let L := { L with words := default }
  if !r.1 then
    let s := if s.arena.redundant st.dst then DEC! s clauses_redundant else DEC! s clauses_irredundant
    (s, st.dropLast src first)
  else
    let newSize := L.qpos - Arena.litPos st.dst 0
    if newSize == 2 then (s.sweepBinary st.dst src L, st.dropLast src first)
    else s.sweepLarge st.dst src newSize L st

theorem sweepClause_split (s : Solver) (m : Lit → Lit) (first : Ref) (st : SweepState) (src : Ref) :
    s.sweepClause m first st src = if s.arena.garbage src then (s, st.dropLast src first) else
      scTail s first st src (sweepLits s m (litPos src 0) (s.arena.size src).toNat
        { words := (s.arena.copyWord0 st.dst src).words, qpos := litPos st.dst 0 } 0) := by
  unfold sweepClause; simp only [sweepLits_arena]; rfl


/-- The arena after the header writes of `sweepLarge` (and possibly the reason bit). -/
theorem largeFinal_reads (W : U32Vec) (dst : Ref) (ns : Nat) (c : Bool) (h4 : 4 * dst.toNat + 2 < W.size) :
    let A1 := largeArena ({ words := W } : Arena) dst ns
    let A := if c then A1.setReason dst false else A1
    A.words.size = W.size ∧
    (∀ j, j ≠ 4 * dst.toNat → j ≠ 4 * dst.toNat + 1 → j ≠ 4 * dst.toNat + 2 → A.words.get! j = W.get! j) ∧
    A.size dst = UInt32.ofNat ns ∧ A.searched dst = 2 ∧ A.shrunken dst = false ∧
    A.word0 dst = (if c then (W.get! (4 * dst.toNat) &&& ~~~ClauseHeader.shrunkenBit) &&& ~~~ClauseHeader.reasonBit
      else W.get! (4 * dst.toNat) &&& ~~~ClauseHeader.shrunkenBit) := by
  intro A1 A
  obtain ⟨l1, l2, l3, l4, l5⟩ := largeArena_reads ({ words := W } : Arena) dst ns h4
  have hs1 : 4 * dst.toNat < A1.words.size := by rw [l1]; show _ < W.size; omega
  obtain ⟨r1, r2, r3⟩ := setReason_reads A1 dst hs1
  have hsh : ∀ w : UInt32, ((w &&& ~~~ClauseHeader.shrunkenBit) &&& ClauseHeader.shrunkenBit != 0) = false :=
    fun w => (flags_clear_shrunken w).2.2.1
  have hsh2 : ∀ w : UInt32, (((w &&& ~~~ClauseHeader.shrunkenBit) &&& ~~~ClauseHeader.reasonBit) &&&
      ClauseHeader.shrunkenBit != 0) = false := fun w => (flags_clear_shrunken w).2.2.2.2.2.2
  cases c with
  | false =>
    refine ⟨l1, fun j h1 h2 h3 => l2 j h1 h2 h3, l4, l5, ?_, l3⟩
    show ((largeArena ({ words := W } : Arena) dst ns).word0 dst &&& ClauseHeader.shrunkenBit != 0) = false
    rw [l3]; exact hsh _
  | true =>
    refine ⟨r1.trans l1, fun j h1 h2 h3 => (r2 j h1).trans (l2 j h1 h2 h3), ?_, ?_, ?_, by
      show (A1.setReason dst false).word0 dst = _; rw [r3, l3]; rfl⟩
    · show (A1.setReason dst false).words.get! (4 * dst.toNat + 2) = _
      rw [r2 _ (by omega)]; exact l4
    · show (A1.setReason dst false).words.get! (4 * dst.toNat + 1) = _
      rw [r2 _ (by omega)]; exact l5
    · show ((A1.setReason dst false).word0 dst &&& ClauseHeader.shrunkenBit != 0) = false
      rw [r3, l3]; exact hsh2 _


theorem nextClause_large {A : Arena} {dst : Ref} {ns : Nat} (hs : A.size dst = UInt32.ofNat ns)
    (hsh : A.shrunken dst = false) (hns : ns < 2 ^ 32) :
    A.nextClause dst = dst + UInt32.ofNat (wardsOfClause ns) := by
  unfold Arena.nextClause; rw [actualWards_of_not_shrunken A dst hsh, hs,
    UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]

/-- `SwR` carries over when the words below `4 * dst` and from `4 * src'` on are unchanged. -/
theorem SwR.keep {m : Lit → Lit} {mv : Lit → Prop} {N : List Ref} {dst src src' : Ref} {a b a' b' : Solver}
    (hR : SwR m mv N dst src a b) (hs : stripC b' = stripC a') (hsz : b'.arena.words.size = a'.arena.words.size)
    (hW : WRel m mv a' b') (hss : src.toNat ≤ src'.toNat)
    (hlo : ∀ j, j < 4 * dst.toNat → a'.arena.words.get! j = a.arena.words.get! j ∧
      b'.arena.words.get! j = b.arena.words.get! j)
    (hhi : ∀ j, 4 * src'.toNat ≤ j → a'.arena.words.get! j = a.arena.words.get! j ∧
      b'.arena.words.get! j = b.arena.words.get! j) :
    SwR m mv N dst src' a' b' := by
  have hb : ∀ x ∈ N, ∀ j, 4 * x.toNat ≤ j → j < 4 * x.toNat + 3 + (a.arena.size x).toNat → j < 4 * dst.toNat :=
    fun x hx j _ h2 => by have := hR.below x hx; omega
  have hsz' : ∀ x ∈ N, a'.arena.size x = a.arena.size x := fun x hx =>
    (hlo _ (hb x hx (4 * x.toNat + 2) (by omega) (by omega))).1
  refine ⟨hs, hsz, fun j hj => ?_, fun x hx => ?_, fun x hx => ?_, hW, fun x hx i hi => ?_⟩
  · rw [(hhi j hj).1, (hhi j hj).2]; exact hR.hi j (by omega)
  · obtain ⟨c1, c2, c3, c4⟩ := hR.cl x hx
    have r0 := hlo _ (hb x hx (4 * x.toNat) (Nat.le_refl _) (by omega))
    have r1 := hlo _ (hb x hx (4 * x.toNat + 1) (by omega) (by omega))
    have r2 := hlo _ (hb x hx (4 * x.toNat + 2) (by omega) (by omega))
    refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
    · show b'.arena.words.get! (4 * x.toNat) = a'.arena.words.get! (4 * x.toNat); rw [r0.1, r0.2]; exact c1
    · show b'.arena.words.get! (4 * x.toNat + 1) = a'.arena.words.get! (4 * x.toNat + 1); rw [r1.1, r1.2]; exact c2
    · show b'.arena.words.get! (4 * x.toNat + 2) = a'.arena.words.get! (4 * x.toNat + 2); rw [r2.1, r2.2]; exact c3
    · rw [hsz' x hx] at hi
      have ri := hlo _ (hb x hx (4 * x.toNat + 3 + i) (by omega) (by omega))
      show b'.arena.words.get! (4 * x.toNat + 3 + i) = m (a'.arena.words.get! (4 * x.toNat + 3 + i))
      rw [ri.1, ri.2]; exact c4 i hi
  · rw [hsz' x hx]; exact hR.below x hx
  · rw [hsz' x hx] at hi
    have ri := hlo _ (hb x hx (4 * x.toNat + 3 + i) (by omega) (by omega))
    show mv (a'.arena.words.get! (4 * x.toNat + 3 + i))
    rw [ri.1]; exact hR.clK x hx i hi

theorem copyWord0_get (A : Arena) (dst src : Ref) (j : Nat) :
    (A.copyWord0 dst src).words.get! j =
      if 4 * dst.toNat = j ∧ j < A.words.size then A.words.get! (4 * src.toNat) else A.words.get! j := by
  simp only [Arena.copyWord0, Arena.setWord0, Arena.word0, base]; rw [U32Vec.get!_set!]

theorem decIf_fields (x : Solver) (c : Bool) (f g : Nat) :
    (if c then { x with stats := x.stats.sub f 1 } else { x with stats := x.stats.sub g 1 }).arena = x.arena ∧
    (if c then { x with stats := x.stats.sub f 1 } else { x with stats := x.stats.sub g 1 }).watches = x.watches ∧
    stripC (if c then { x with stats := x.stats.sub f 1 } else { x with stats := x.stats.sub g 1 }) = stripC x := by
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem npIf_fields (x : Solver) (c : Prop) [Decidable c] :
    (if c then { x with notPorted := true } else x).arena = x.arena ∧
    (if c then { x with notPorted := true } else x).watches = x.watches := by
  split <;> exact ⟨rfl, rfl⟩

theorem npIf_strip {a b : Solver} (h : stripC b = stripC a) (c : Prop) [Decidable c] :
    stripC (if c then { b with notPorted := true } else b) = stripC (if c then { a with notPorted := true } else a) := by
  split
  · exact stripC_notPorted h true
  · exact h

theorem scTail_sat (s : Solver) (first : Ref) (st : SweepState) (src : Ref) (L : SweepLits) :
    (scTail s first st src (false, L)).2 = st.dropLast src first ∧
    (scTail s first st src (false, L)).1.arena = { words := L.words } ∧
    (scTail s first st src (false, L)).1.watches = s.watches ∧ stripC (scTail s first st src (false, L)).1 = stripC s := by
  unfold scTail; dsimp only
  rw [ite_eq_left (show (!false) = true from rfl)]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem scTail_bin (s : Solver) (first : Ref) (st : SweepState) (src : Ref) (L : SweepLits)
    (h2 : L.qpos - litPos st.dst 0 = 2) :
    scTail s first st src (true, L) = (({ s with arena := { words := L.words } } : Solver).sweepBinary st.dst src
      { L with words := default }, st.dropLast src first) := by
  unfold scTail; simp [h2]

theorem scTail_large (s : Solver) (first : Ref) (st : SweepState) (src : Ref) (L : SweepLits)
    (h2 : L.qpos - litPos st.dst 0 ≠ 2) :
    scTail s first st src (true, L) = ({ s with arena := { words := L.words } } : Solver).sweepLarge st.dst src
      (L.qpos - litPos st.dst 0) { L with words := default } st := by
  unfold scTail; simp [h2]

/-- A new clause at `dst` extends the relation. -/
theorem SwR.push {m : Lit → Lit} {mv : Lit → Prop} {N : List Ref} {dst dst' src : Ref} {a b : Solver}
    (hR : SwR m mv N dst src a b) (hdd : 4 * dst.toNat + 3 + (a.arena.size dst).toNat ≤ 4 * dst'.toNat)
    (h0 : b.arena.word0 dst = a.arena.word0 dst) (h1 : b.arena.searched dst = a.arena.searched dst)
    (h2 : b.arena.size dst = a.arena.size dst)
    (h3 : ∀ i < (a.arena.size dst).toNat, b.arena.lit dst i = m (a.arena.lit dst i))
    (h4 : ∀ i < (a.arena.size dst).toNat, mv (a.arena.lit dst i)) :
    SwR m mv (N ++ [dst]) dst' src a b := by
  refine ⟨hR.strip, hR.wsize, hR.hi, fun x hx => ?_, fun x hx => ?_, hR.wat, fun x hx => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hR.cl x hx
    · simp at hx; subst hx; exact ⟨h0, h1, h2, h3⟩
  · rcases List.mem_append.mp hx with hx | hx
    · have := hR.below x hx; omega
    · simp at hx; subst hx; exact hdd
  · rcases List.mem_append.mp hx with hx | hx
    · exact hR.clK x hx
    · simp at hx; subst hx; exact h4

theorem dropLast_dst (st : SweepState) (src first : Ref) : (st.dropLast src first).dst = st.dst := by
  unfold SweepState.dropLast; split <;> rfl

/-- One clause of the compacting sweep against the non-compacting sweep (`start = 0`). -/
theorem sweepClause_couple {m : Lit → Lit} {mv : Lit → Prop} {N : List Ref} {st : SweepState} {src : Ref}
    {a b : Solver} (hR : SwR m mv N st.dst src a b) (hM : MvMap m mv a.watches.size)
    (hd : st.dst.toNat ≤ src.toNat)
    (hn1 : litPos src 0 + (a.arena.size src).toNat ≤ 4 * (a.arena.nextClause src).toNat)
    (hn2 : 4 * (a.arena.nextClause src).toNat ≤ a.arena.words.size)
    (hnx : (a.arena.nextClause src).toNat = src.toNat + wardsOfClause (a.arena.ext src))
    (hlit' : a.arena.garbage src = false → ∀ k < (a.arena.size src).toNat,
      m (a.arena.lit src k) ≠ INVALID_LIT ∧ a.arena.lit src k ≠ INVALID_LIT)
    (hmvK' : a.arena.garbage src = false → ∀ k < (a.arena.size src).toNat, a.rootF (a.arena.lit src k) = false →
      a.rootT (a.arena.lit src k) = false → mv (a.arena.lit src k)) :
    (a.sweepClause mapLiteralNoCompact 0 st src).2 = (b.sweepClause m 0 st src).2 ∧
    (∀ j, j < 4 * st.dst.toNat →
      (a.sweepClause mapLiteralNoCompact 0 st src).1.arena.words.get! j = a.arena.words.get! j) ∧
    (((a.sweepClause mapLiteralNoCompact 0 st src).2.dst = st.dst ∧
      SwR m mv N st.dst (a.arena.nextClause src) (a.sweepClause mapLiteralNoCompact 0 st src).1
        (b.sweepClause m 0 st src).1) ∨
     (st.dst.toNat < (a.sweepClause mapLiteralNoCompact 0 st src).2.dst.toNat ∧
      SwR m mv (N ++ [st.dst]) (a.sweepClause mapLiteralNoCompact 0 st src).2.dst (a.arena.nextClause src)
        (a.sweepClause mapLiteralNoCompact 0 st src).1 (b.sweepClause m 0 st src).1)) := by
  have hasg := stripC_asg hR.strip
  have hsrc4 : 4 * src.toNat < 4 * (a.arena.nextClause src).toNat := by simp [litPos, base] at hn1; omega
  have hw0 : b.arena.word0 src = a.arena.word0 src := hR.hi _ (by simp [base])
  have hsz : b.arena.size src = a.arena.size src := hR.hi _ (by simp [base])
  have hgb : b.arena.garbage src = a.arena.garbage src := by unfold Arena.garbage Arena.flag; rw [hw0]
  rw [sweepClause_split, sweepClause_split, hgb, hsz]
  by_cases hg : a.arena.garbage src = true
  · rw [ite_eq_left hg, ite_eq_left hg]
    refine ⟨rfl, fun _ _ => rfl, Or.inl ⟨dropLast_dst _ _ _, hR.strip, hR.wsize, fun j hj => hR.hi j (by omega), hR.cl, hR.below, hR.wat, hR.clK⟩⟩
  rw [ite_eq_right hg, ite_eq_right hg]
  have hg' : a.arena.garbage src = false := by simpa using hg
  have hlit := hlit' hg'
  have hmvK := hmvK' hg'
  have hn := (a.arena.size src).toNat
  have hlt4 : litPos src 0 + (a.arena.size src).toNat ≤ a.arena.words.size := by omega
  have hdst4 : 4 * st.dst.toNat + 2 < a.arena.words.size := by simp [litPos, base] at hn1; omega
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := sweepPhase_couple a b m st.dst src
    (a.arena.size src).toNat (a.arena.lit src) hasg (fun k _ => rfl)
    (fun k hk => hR.hi _ (by simp [litPos, base]; omega)) hlt4 hR.wsize hd hlit
  generalize sweepLits a mapLiteralNoCompact (litPos src 0) (a.arena.size src).toNat
    { words := (a.arena.copyWord0 st.dst src).words, qpos := litPos st.dst 0 } 0 = ra at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 ⊢
  generalize sweepLits b m (litPos src 0) (a.arena.size src).toNat
    { words := (b.arena.copyWord0 st.dst src).words, qpos := litPos st.dst 0 } 0 = rb at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 ⊢
  obtain ⟨sa, La⟩ := ra
  obtain ⟨sb, Lb⟩ := rb
  dsimp only at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 ⊢
  subst p1
  -- the words below `4 * dst` and from `4 * next` on are the original ones
  have hlo : ∀ j, j < 4 * st.dst.toNat → La.words.get! j = a.arena.words.get! j ∧
      Lb.words.get! j = b.arena.words.get! j := by
    intro j hj
    obtain ⟨e1, e2⟩ := p10 j (Or.inl (by simp [litPos, base]; omega))
    rw [e1, e2, copyWord0_get, copyWord0_get, ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩
  have hhi : ∀ j, 4 * (a.arena.nextClause src).toNat ≤ j → La.words.get! j = a.arena.words.get! j ∧
      Lb.words.get! j = b.arena.words.get! j := by
    intro j hj
    obtain ⟨e1, e2⟩ := p10 j (Or.inr (by omega))
    rw [e1, e2, copyWord0_get, copyWord0_get, ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩
  have h4d : La.words.get! (4 * st.dst.toNat) = Lb.words.get! (4 * st.dst.toNat) := by
    obtain ⟨e1, e2⟩ := p10 (4 * st.dst.toNat) (Or.inl (by simp [litPos, base]))
    rw [e1, e2, copyWord0_get, copyWord0_get, ite_eq_left ⟨rfl, by omega⟩, ite_eq_left ⟨rfl, by rw [hR.wsize]; omega⟩]
    exact (hR.hi _ (Nat.le_refl _)).symm
  have hszA : La.words.size = a.arena.words.size := p8
  have hszB : Lb.words.size = b.arena.words.size := p9
  have hss : src.toNat ≤ (a.arena.nextClause src).toNat := by omega
  cases sa with
  | false =>
    obtain ⟨e1, e2, e3, e4⟩ := scTail_sat a 0 st src La
    obtain ⟨f1, f2, f3, f4⟩ := scTail_sat b 0 st src Lb
    refine ⟨by rw [e1, f1], fun j hj => by rw [e2]; exact (hlo j hj).1, Or.inl ⟨by rw [e1, dropLast_dst], ?_⟩⟩
    refine SwR.keep hR (by rw [f4, e4]; exact hR.strip) (by rw [f2, e2]; show Lb.words.size = La.words.size; rw [hszA, hszB, hR.wsize])
      (hR.wat.congr e3 f3) hss (fun j hj => by rw [e2, f2]; exact hlo j hj) (fun j hj => by rw [e2, f2]; exact hhi j hj)
  | true =>
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := p11 rfl
    have hKmem : ∀ x ∈ ((List.range (a.arena.size src).toNat).map (a.arena.lit src)).filter (fun x => !a.rootF x),
        mv x ∧ x ≠ INVALID_LIT := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx1
      have hk' : k < (a.arena.size src).toNat := by simpa using hk
      exact ⟨hmvK k hk' (by simpa using hx2) (q4 _ hx1), (hlit k hk').2⟩
    by_cases h2 : La.qpos - litPos st.dst 0 = 2
    · -- the clause becomes binary
      rw [scTail_bin a 0 st src La h2, scTail_bin b 0 st src Lb (by rw [← p2]; exact h2)]
      rw [sweepBinary_split, sweepBinary_split]
      obtain ⟨g1, g2, g3⟩ := sbPre_fields ({ a with arena := { words := La.words } } : Solver) st.dst
      obtain ⟨k1, k2, k3⟩ := sbPre_fields ({ b with arena := { words := Lb.words } } : Solver) st.dst
      generalize ((List.range (a.arena.size src).toNat).map (a.arena.lit src)).filter (fun x => !a.rootF x) = K
        at hKmem q5 q6 q7
      have hK2 : K.length = 2 := by rw [q5] at h2; omega
      obtain ⟨x, y, rfl⟩ : ∃ x y, K = [x, y] := by
        match K, hK2 with
        | [x, y], _ => exact ⟨x, y, rfl⟩
      have hx := hKmem x (by simp)
      have hy := hKmem y (by simp)
      have hm1 : La.mfirst = x := by rw [q7.2.1]; rfl
      have hm2 : La.msecond = y := by rw [q7.2.2.1]; rfl
      have hst : stripC (sbPre ({ b with arena := { words := Lb.words } } : Solver) st.dst) =
          stripC (sbPre ({ a with arena := { words := La.words } } : Solver) st.dst) := by
        rw [k3, g3]; exact hR.strip
      have hrea : (sbPre ({ b with arena := { words := Lb.words } } : Solver) st.dst).arena.reason st.dst =
          (sbPre ({ a with arena := { words := La.words } } : Solver) st.dst).arena.reason st.dst := by
        rw [k1, g1]; show ((Lb.words.get! (4 * st.dst.toNat)) &&& _ != 0) = ((La.words.get! (4 * st.dst.toNat)) &&& _ != 0)
        rw [h4d]
      have hW0 : WRel m mv (sbPre ({ a with arena := { words := La.words } } : Solver) st.dst)
          (sbPre ({ b with arena := { words := Lb.words } } : Solver) st.dst) := hR.wat.congr g2 k2
      have hM0 : MvMap m mv (sbPre ({ a with arena := { words := La.words } } : Solver) st.dst).watches.size := by
        rw [g2]; exact hM
      obtain ⟨t1, t2, t3, t4⟩ := sbTail_couple (La := { La with words := default }) (Lb := { Lb with words := default })
        (dst := st.dst) (src := src) hst hrea p3.symm p4.symm
        (by show Lb.mfirst = m La.mfirst; rw [q1, hm1]; unfold liftM; rw [ite_eq_right hx.2])
        (by show Lb.msecond = m La.msecond; rw [q2, hm2]; unfold liftM; rw [ite_eq_right hy.2])
        hW0 hM0 (by show mv La.mfirst; rw [hm1]; exact hx.1) (by show mv La.msecond; rw [hm2]; exact hy.1)
      refine ⟨rfl, fun j hj => by rw [t3, g1]; exact (hlo j hj).1, Or.inl ⟨dropLast_dst _ _ _, ?_⟩⟩
      refine SwR.keep hR t1 (by rw [t2, t3, k1, g1]; show Lb.words.size = La.words.size; rw [hszA, hszB, hR.wsize])
        t4 hss (fun j hj => by rw [t2, t3, k1, g1]; exact hlo j hj) (fun j hj => by rw [t2, t3, k1, g1]; exact hhi j hj)
    · -- the clause stays large
      have h2b : Lb.qpos - litPos st.dst 0 ≠ 2 := by rw [← p2]; exact h2
      rw [scTail_large a 0 st src La h2, scTail_large b 0 st src Lb h2b, ← p2]
      generalize hns : La.qpos - litPos st.dst 0 = ns at h2 ⊢
      have hnsK : ns = (((List.range (a.arena.size src).toNat).map (a.arena.lit src)).filter
          (fun x => !a.rootF x)).length := by rw [← hns, q5]; omega
      have hnsn : ns ≤ (a.arena.size src).toNat := by
        rw [hnsK]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hnext_le : st.dst.toNat + wardsOfClause ns ≤ (a.arena.nextClause src).toNat := by
        have := wardsOfClause_mono (Nat.le_trans hnsn (size_le_ext a.arena src))
        omega
      have hns31 : ns < 2 ^ 32 := by have := (a.arena.size src).toNat_lt; omega
      rw [sweepLarge_split, sweepLarge_split]
      have hab : stripC ({ b with arena := { words := Lb.words } } : Solver) =
          stripC ({ a with arena := { words := La.words } } : Solver) := by
        rw [stripC_arena b, stripC_arena a]; exact hR.strip
      have hu := npIf_strip hab (ns < 3)
      obtain ⟨u1, u2⟩ := npIf_fields ({ a with arena := { words := La.words } } : Solver) (ns < 3)
      obtain ⟨v1, v2⟩ := npIf_fields ({ b with arena := { words := Lb.words } } : Solver) (ns < 3)
      generalize (if ns < 3 then { ({ a with arena := { words := La.words } } : Solver) with notPorted := true }
        else ({ a with arena := { words := La.words } } : Solver)) = ua at hu u1 u2 ⊢
      generalize (if ns < 3 then { ({ b with arena := { words := Lb.words } } : Solver) with notPorted := true }
        else ({ b with arena := { words := Lb.words } } : Solver)) = ub at hu v1 v2 ⊢
      rw [u1, v1]
      have hA4 : 4 * st.dst.toNat + 2 < ({ words := La.words } : Arena).words.size := by
        show _ < La.words.size; rw [hszA]; exact hdst4
      have hB4 : 4 * st.dst.toNat + 2 < ({ words := Lb.words } : Arena).words.size := by
        show _ < Lb.words.size; rw [hszB, hR.wsize]; exact hdst4
      have hrv : ({ ub with arena := largeArena ({ words := Lb.words } : Arena) st.dst ns } : Solver).arena.reason st.dst =
          ({ ua with arena := largeArena ({ words := La.words } : Arena) st.dst ns } : Solver).arena.reason st.dst := by
        show (largeArena ({ words := Lb.words } : Arena) st.dst ns).reason st.dst =
          (largeArena ({ words := La.words } : Arena) st.dst ns).reason st.dst
        unfold Arena.reason Arena.flag
        rw [(largeArena_reads _ _ _ hB4).2.2.1, (largeArena_reads _ _ _ hA4).2.2.1]
        show (Lb.words.get! (4 * st.dst.toNat) &&& _ &&& _ != 0) = (La.words.get! (4 * st.dst.toNat) &&& _ &&& _ != 0)
        rw [h4d]
      have hus : stripC ({ ub with arena := largeArena ({ words := Lb.words } : Arena) st.dst ns } : Solver) =
          stripC ({ ua with arena := largeArena ({ words := La.words } : Arena) st.dst ns } : Solver) := by
        rw [stripC_arena ub, stripC_arena ua]; exact hu
      have pf : ({ Lb with words := default } : SweepLits).forced = ({ La with words := default } : SweepLits).forced :=
        p3.symm
      rw [pf]
      obtain ⟨r1, r2, r3, c, r5, r6⟩ := slReason_couple (src := src) (f := ({ La with words := default } : SweepLits).forced)
        hus hrv
      generalize slReason ({ ua with arena := largeArena ({ words := La.words } : Arena) st.dst ns } : Solver) st.dst src
        ({ La with words := default } : SweepLits).forced = wa at r1 r2 r3 r5 r6 ⊢
      generalize slReason ({ ub with arena := largeArena ({ words := Lb.words } : Arena) st.dst ns } : Solver) st.dst src
        ({ La with words := default } : SweepLits).forced = wb at r1 r2 r3 r5 r6 ⊢
      obtain ⟨F1, F2, F3, F4, F5, F6⟩ := largeFinal_reads La.words st.dst ns c (by rw [hszA]; exact hdst4)
      obtain ⟨G1, G2, G3, G4, G5, G6⟩ := largeFinal_reads Lb.words st.dst ns c (by rw [hszB, hR.wsize]; exact hdst4)
      rw [← r5] at F1 F2 F3 F4 F5 F6
      rw [← r6] at G1 G2 G3 G4 G5 G6
      have hw0 : wb.arena.word0 st.dst = wa.arena.word0 st.dst := by rw [F6, G6, h4d]
      have hnA := nextClause_large F3 F5 hns31
      have hnB := nextClause_large G3 G5 hns31
      unfold slEnd
      dsimp only
      have hredb : wb.arena.redundant st.dst = wa.arena.redundant st.dst := by
        unfold Arena.redundant Arena.flag; rw [hw0]
      rw [hredb, hnA, hnB]
      have hnx32 := (a.arena.nextClause src).toNat_lt
      have hd' : (st.dst + UInt32.ofNat (wardsOfClause ns)).toNat = st.dst.toNat + wardsOfClause ns := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega
      have hK0 : ∀ j, j < 4 * st.dst.toNat → j ≠ 4 * st.dst.toNat ∧ j ≠ 4 * st.dst.toNat + 1 ∧
          j ≠ 4 * st.dst.toNat + 2 := fun j hj => by omega
      refine ⟨rfl, fun j hj => by
        obtain ⟨k1, k2, k3⟩ := hK0 j hj; rw [F2 j k1 k2 k3]; exact (hlo j hj).1, Or.inr ⟨by
        show st.dst.toNat < (st.dst + UInt32.ofNat (wardsOfClause ns)).toNat
        rw [hd']; have := wardsOfClause_pos ns; omega, ?_⟩⟩
      show SwR m mv (N ++ [st.dst]) (st.dst + UInt32.ofNat (wardsOfClause ns)) (a.arena.nextClause src) wa wb
      have hwa : wa.watches = a.watches := by rw [r3, u2]
      have hwb : wb.watches = b.watches := by rw [r2, v2]
      have hns' : (UInt32.ofNat ns).toNat = ns := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
      have hK : ∀ j, j < 4 * st.dst.toNat ∨ 4 * (a.arena.nextClause src).toNat ≤ j →
          j ≠ 4 * st.dst.toNat ∧ j ≠ 4 * st.dst.toNat + 1 ∧ j ≠ 4 * st.dst.toNat + 2 := by
        intro j hj; simp [litPos, base] at hn1; omega
      have hR' := SwR.keep hR r1 (by rw [F1, G1, hszA, hszB, hR.wsize]) (hR.wat.congr hwa hwb) hss
        (fun j hj => by
          obtain ⟨k1, k2, k3⟩ := hK j (Or.inl hj)
          rw [F2 j k1 k2 k3, G2 j k1 k2 k3]; exact hlo j hj)
        (fun j hj => by
          obtain ⟨k1, k2, k3⟩ := hK j (Or.inr hj)
          rw [F2 j k1 k2 k3, G2 j k1 k2 k3]; exact hhi j hj)
      refine hR'.push (by rw [F3, hns', hd']; have := wardsOfClause_fits ns; omega) hw0 (by rw [F4, G4])
        (by rw [F3, G3]) (fun i hi => ?_) (fun i hi => ?_)
      rotate_left
      · rw [F3, hns'] at hi
        have hq : La.qpos = litPos st.dst 0 + ns := by omega
        have e1 : 4 * st.dst.toNat + 3 + i ≠ 4 * st.dst.toNat := by omega
        have e2 : 4 * st.dst.toNat + 3 + i ≠ 4 * st.dst.toNat + 1 := by omega
        have e3 : 4 * st.dst.toNat + 3 + i ≠ 4 * st.dst.toNat + 2 := by omega
        show mv (wa.arena.words.get! (4 * st.dst.toNat + 3 + i))
        rw [F2 _ e1 e2 e3]
        have hiK : i < (((List.range (a.arena.size src).toNat).map (a.arena.lit src)).filter
            (fun x => !a.rootF x)).length := by omega
        have := q6 i hiK
        rw [show litPos st.dst 0 + i = 4 * st.dst.toNat + 3 + i by simp [litPos, base]] at this
        rw [this]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiK, Option.getD_some]
        exact (hKmem _ (List.getElem_mem hiK)).1
      rw [F3, hns'] at hi
      have hq : La.qpos = litPos st.dst 0 + ns := by omega
      have e1 : 4 * st.dst.toNat + 3 + i ≠ 4 * st.dst.toNat := by omega
      have e2 : 4 * st.dst.toNat + 3 + i ≠ 4 * st.dst.toNat + 1 := by omega
      have e3 : 4 * st.dst.toNat + 3 + i ≠ 4 * st.dst.toNat + 2 := by omega
      show wb.arena.words.get! (4 * st.dst.toNat + 3 + i) = m (wa.arena.words.get! (4 * st.dst.toNat + 3 + i))
      rw [F2 _ e1 e2 e3, G2 _ e1 e2 e3]
      exact q3 _ (by simp [litPos, base]) (by rw [hq]; simp [litPos, base]; omega)


end Solver
end LeanKissat
