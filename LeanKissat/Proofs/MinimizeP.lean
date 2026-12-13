import LeanKissat.Search.Analyze

/-!
# Proof models of minimization and shrinking (B9)

The executable minimization and shrinking functions take erased certificates (`MinCert`,
`ReasonPre`, `BlockOK`, `ShrinkPre`, `MinDedPre`, `CorePre`). The proofs reason about the
certificate-free copies below (`…P`), which call the certified minimization through
`minimizeLiteralP`/`minimizeLiteralTopP`; the `…_eqP` lemmas show that the executable functions
compute them.
-/

namespace LeanKissat
namespace Solver

open Classical in
/-- `minimizeLiteral` under its precondition (proof model). -/
noncomputable def minimizeLiteralP (s : Solver) (m : Bool) (maxDepth : Nat) (lit : Lit)
    (depth : Nat) : Bool × Solver :=
  if h : MinPre s lit then (s.minimizeLiteral m maxDepth lit depth h.1 h.2).val else (false, s)

open Classical in
/-- `minimizeLiteralTop` under its precondition (proof model). -/
noncomputable def minimizeLiteralTopP (s : Solver) (lit : Lit) (litInClause : Bool) : Bool × Solver :=
  if h : MinPre s lit then (s.minimizeLiteralTop lit litInClause h).val else (false, s)

theorem minimizeLiteralP_eq (s : Solver) (m : Bool) (maxDepth : Nat) (lit : Lit) (depth : Nat)
    (h : MinPre s lit) :
    s.minimizeLiteralP m maxDepth lit depth = (s.minimizeLiteral m maxDepth lit depth h.1 h.2).val := by
  unfold minimizeLiteralP; rw [dite_eq_left h]

theorem minimizeLiteralTopP_eq (s : Solver) (lit : Lit) (litInClause : Bool) (h : MinPre s lit) :
    s.minimizeLiteralTopP lit litInClause = (s.minimizeLiteralTop lit litInClause h).val := by
  unfold minimizeLiteralTopP; rw [dite_eq_left h]

/-! ### `kissat_minimize_clause` -/

noncomputable def minimizeDownP (s : Solver) : Nat → Solver
  | 0 => s
  | 1 => s
  | i + 2 =>
    let lit := s.clause.get! (i + 1)
    let (ok, s') := s.minimizeLiteralP true s.options.minimizedepth lit 0
    let s' := if ok then { s' with clause := s'.clause.set! (i + 1) INVALID_LIT } else s'
    minimizeDownP s' (i + 1)

theorem minimizeDown_eqP : ∀ (i : Nat) (s : Solver) (hc : MinCert s)
    (hl : ∀ q, q < i → s.value (s.clause.get! q) = VAL_FALSE), s.minimizeDown i hc hl = s.minimizeDownP i
  | 0, s, hc, hl => by rw [minimizeDown, minimizeDownP]
  | 1, s, hc, hl => by rw [minimizeDown, minimizeDownP]
  | i + 2, s, hc, hl => by
    rw [minimizeDown, minimizeDownP]
    dsimp only
    rw [minimizeLiteralP_eq s true _ _ 0 ⟨hc, hl (i + 1) (by omega)⟩]
    generalize s.minimizeLiteral true s.options.minimizedepth (s.clause.get! (i + 1)) 0 hc
      (hl (i + 1) (by omega)) = R
    obtain ⟨⟨ok, s'⟩, hr⟩ := R
    dsimp only
    exact minimizeDown_eqP (i + 1) _ _ _

noncomputable def minimizeClauseP (s : Solver) : Solver :=
  let n := s.clause.size
  let s := s.markClauseRemovable 0 n
  if s.options.shrink > 2 then s
  else
    let s := (s.minimizeDownP n).compactClause
    s.resetPoisoned

theorem minimizeClause_eqP (s : Solver) (hc : MinCert s) (hl : ClauseFalse s) :
    s.minimizeClause hc hl = s.minimizeClauseP := by
  unfold minimizeClause minimizeClauseP
  dsimp only
  split
  · rfl
  · rw [minimizeDown_eqP]

/-! ### `shrink.c` -/

noncomputable def shrinkLiteralP (s : Solver) (level : UInt32) (lit : Lit) : Int × Solver :=
  let idx := IDX lit
  let alevel := s.levelIdx idx
  if alevel == 0 then (0, s)
  else if s.abit idx ABits.shrinkable then (0, s)
  else if alevel < level then
    if s.abit idx ABits.removable then (0, s)
    else if s.options.shrink > 2 then
      let (ok, s) := s.minimizeLiteralTopP lit false
      if ok then (0, s) else (-1, s)
    else (-1, s)
  else (1, s.pushShrinkable idx)

theorem shrinkLiteral_eqP (s : Solver) (level : UInt32) (lit : Lit) (h : MinPre s lit) :
    (s.shrinkLiteral level lit h).val = s.shrinkLiteralP level lit := by
  unfold shrinkLiteral shrinkLiteralP
  rw [minimizeLiteralTopP_eq s lit false h]
  generalize s.minimizeLiteralTop lit false h = R
  obtain ⟨⟨ok, s'⟩, hr⟩ := R
  dsimp only
  by_cases h1 : (s.levelIdx (IDX lit) == 0) = true
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : s.abit (IDX lit) ABits.shrinkable = true
  · rw [ite_eq_left h2, ite_eq_left h2]
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : s.levelIdx (IDX lit) < level
  · rw [ite_eq_left h3, ite_eq_left h3]
    by_cases h4 : s.abit (IDX lit) ABits.removable = true
    · rw [ite_eq_left h4, ite_eq_left h4]
    rw [ite_eq_right h4, ite_eq_right h4]
    by_cases h5 : s.options.shrink > 2
    · rw [ite_eq_left h5, ite_eq_left h5]
      cases ok <;> rfl
    · rw [ite_eq_right h5, ite_eq_right h5]
  · rw [ite_eq_right h3, ite_eq_right h3]

noncomputable def shrinkLargeLoopP (s : Solver) (level : UInt32) (uip : Lit) (ref : Ref)
    (i n opened : Nat) : Nat × Bool × Solver :=
  if _h : i < n then
    let other := s.arena.lit ref i
    if other == uip then s.shrinkLargeLoopP level uip ref (i + 1) n opened
    else
      let (tmp, s) := s.shrinkLiteralP level other
      if tmp < 0 then (opened, true, s)
      else s.shrinkLargeLoopP level uip ref (i + 1) n (if tmp > 0 then opened + 1 else opened)
  else (opened, false, s)
termination_by n - i

theorem shrinkLargeLoop_eqP (level : UInt32) (uip : Lit) (ref : Ref) (n : Nat) :
    ∀ k (s : Solver) (i opened : Nat) (hc : MinCert s) (hl : RefFalse s ref uip i n), n - i = k →
      s.shrinkLargeLoop level uip ref i n opened hc hl = s.shrinkLargeLoopP level uip ref i n opened := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro s i opened hc hl hk
  rw [shrinkLargeLoop, shrinkLargeLoopP]
  by_cases hi : i < n
  · rw [dite_eq_left hi, dite_eq_left hi]
    dsimp only
    by_cases he : (s.arena.lit ref i == uip) = true
    · rw [dite_eq_left he, ite_eq_left he]; exact ih _ (by omega) _ _ _ _ _ rfl
    · rw [dite_eq_right he, ite_eq_right he,
        ← shrinkLiteral_eqP s level _ ⟨hc, hl i (Nat.le_refl _) hi (by simpa using he)⟩]
      generalize s.shrinkLiteral level (s.arena.lit ref i)
        ⟨hc, hl i (Nat.le_refl _) hi (by simpa using he)⟩ = R
      obtain ⟨⟨tmp, s'⟩, hr⟩ := R
      dsimp only
      split
      · rfl
      · exact ih _ (by omega) _ _ _ _ _ rfl
  · rw [dite_eq_right hi, dite_eq_right hi]

noncomputable def shrinkAlongLargeP (s : Solver) (level : UInt32) (uip : Lit) (ref : Ref) :
    Nat × Bool × Solver :=
  let s := if s.options.minimizeticks != 0 then INC! s search_ticks else s
  s.shrinkLargeLoopP level uip ref 0 (s.arena.size ref).toNat 0

theorem shrinkAlongLarge_eqP (s : Solver) (level : UInt32) (uip : Lit) (ref : Ref) (hc : MinCert s)
    (hl : RefFalse s ref uip 0 (s.arena.size ref).toNat) :
    s.shrinkAlongLarge level uip ref hc hl = s.shrinkAlongLargeP level uip ref := by
  unfold shrinkAlongLarge shrinkAlongLargeP
  exact shrinkLargeLoop_eqP _ _ _ _ _ _ _ _ _ _ rfl

noncomputable def shrinkAlongReasonP (s : Solver) (level : UInt32) (uip : Lit) (resolveLarge : Bool) :
    Nat × Bool × Solver :=
  let idx := IDX uip
  if s.isBinaryReason idx then
    let (tmp, s) := s.shrinkLiteralP level (s.reasonIdx idx)
    ((if tmp > 0 then 1 else 0), false, s)
  else if resolveLarge then s.shrinkAlongLargeP level uip (s.reasonIdx idx)
  else (0, true, s)

theorem shrinkAlongReason_eqP (s : Solver) (level : UInt32) (uip : Lit) (rl : Bool)
    (h : ReasonPre s uip rl) : s.shrinkAlongReason level uip rl h = s.shrinkAlongReasonP level uip rl := by
  unfold shrinkAlongReason shrinkAlongReasonP
  dsimp only
  by_cases hb : s.isBinaryReason (IDX uip) = true
  · rw [dite_eq_left hb, ite_eq_left hb, ← shrinkLiteral_eqP s level _ ⟨h.1, h.2.1 hb⟩]
  · rw [dite_eq_right hb, ite_eq_right hb]
    by_cases hr : rl = true
    · rw [dite_eq_left hr, ite_eq_left hr, shrinkAlongLarge_eqP]
    · rw [dite_eq_right hr, ite_eq_right hr]

noncomputable def shrinkBlockLoopP (s : Solver) (level : UInt32) (resolveLarge : Bool) (opened n : Nat) :
    Lit × Bool × Solver :=
  if _hn : n = 0 then (INVALID_LIT, true, s) else
    let r := s.findShrinkable (n - 1)
    if opened == 1 then (r.1, false, s)
    else
      let (o, failed, s) := s.shrinkAlongReasonP level r.1 resolveLarge
      if failed then (r.1, true, s)
      else shrinkBlockLoopP s level resolveLarge (opened + o - 1) r.2
termination_by n
decreasing_by exact Nat.lt_of_le_of_lt (findShrinkable_le _ _) (by omega)

theorem shrinkBlockLoop_eqP (level : UInt32) (rl : Bool) :
    ∀ n (s : Solver) (opened : Nat) (h : BlockOK s level rl opened n),
      s.shrinkBlockLoop level rl opened n h = s.shrinkBlockLoopP level rl opened n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s opened h
  rw [shrinkBlockLoop, shrinkBlockLoopP]
  by_cases hn : n = 0
  · rw [dite_eq_left hn, dite_eq_left hn]
  rw [dite_eq_right hn, dite_eq_right hn]
  dsimp only
  by_cases ho : (opened == 1) = true
  · rw [dite_eq_left ho, ite_eq_left ho]
  rw [dite_eq_right ho, ite_eq_right ho]
  have hr : ReasonPre s (s.findShrinkable (n - 1)).1 rl := h s opened n (.here s opened n) hn ho
  have hlt : (s.findShrinkable (n - 1)).2 < n :=
    Nat.lt_of_le_of_lt (findShrinkable_le _ _) (by omega)
  have eq := shrinkAlongReason_eqP s level (s.findShrinkable (n - 1)).1 rl hr
  by_cases hf : (s.shrinkAlongReason level (s.findShrinkable (n - 1)).1 rl hr).2.1 = true
  · rw [dite_eq_left hf, eq]
    rw [eq] at hf
    generalize s.shrinkAlongReasonP level (s.findShrinkable (n - 1)).1 rl = R at hf ⊢
    obtain ⟨o, failed, s'⟩ := R
    dsimp only at hf ⊢
    rw [ite_eq_left hf]
  · rw [dite_eq_right hf]
    refine (ih _ hlt _ _ _).trans ?_
    rw [eq] at hf ⊢
    generalize s.shrinkAlongReasonP level (s.findShrinkable (n - 1)).1 rl = R at hf ⊢
    obtain ⟨o, failed, s'⟩ := R
    dsimp only at hf ⊢
    rw [ite_eq_right hf]

noncomputable def shrinkBlockLitsP (s : Solver) (level : UInt32) (p e : Nat) : Solver :=
  if _h : p < e then
    let lit := s.clause.get! p
    let s := if lit == INVALID_LIT then s else (s.shrinkLiteralP level lit).2
    s.shrinkBlockLitsP level (p + 1) e
  else s
termination_by e - p

theorem shrinkBlockLits_eqP (level : UInt32) (e : Nat) :
    ∀ k (s : Solver) (p : Nat) (hc : MinCert s) (hl : ClauseLitsFalse s p e), e - p = k →
      s.shrinkBlockLits level p e hc hl = s.shrinkBlockLitsP level p e := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro s p hc hl hk
  rw [shrinkBlockLits, shrinkBlockLitsP]
  by_cases hp : p < e
  · rw [dite_eq_left hp, dite_eq_left hp]
    dsimp only
    refine (ih (e - (p + 1)) (by omega) _ (p + 1) _ _ rfl).trans ?_
    congr 1
    by_cases hi : (s.clause.get! p == INVALID_LIT) = true
    · rw [dite_eq_left hi, ite_eq_left hi]
    · rw [dite_eq_right hi, ite_eq_right hi]
      exact congrArg Prod.snd (shrinkLiteral_eqP _ _ _ _)
  · rw [dite_eq_right hp, dite_eq_right hp]

noncomputable def shrinkBlockP (s : Solver) (beginBlock endBlock : Nat) (level : UInt32) (maxTrail : Nat) :
    Nat × Solver :=
  let opened := endBlock - beginBlock
  let s := s.shrinkBlockLitsP level beginBlock endBlock
  let resolveLarge := s.options.shrink > 1
  let (uip, failed, s2) := s.shrinkBlockLoopP level resolveLarge opened (maxTrail + 1)
  if failed then (0, s2.resetShrinkable)
  else s2.shrunkenBlock beginBlock endBlock uip

theorem shrinkBlock_eqP (s : Solver) (b e : Nat) (level : UInt32) (maxTrail : Nat)
    (h : ShrinkBlockPre s b e level maxTrail) :
    s.shrinkBlock b e level maxTrail h = s.shrinkBlockP b e level maxTrail := by
  unfold shrinkBlock shrinkBlockP
  dsimp only
  rw [shrinkBlockLoop_eqP, shrinkBlockLits_eqP _ _ _ _ _ _ _ rfl]

noncomputable def minimizeBlockLoopP (s : Solver) (p e minimized : Nat) : Nat × Solver :=
  if _h : p < e then
    let lit := s.clause.get! p
    let (ok, s) := s.minimizeLiteralTopP lit true
    if !ok then s.minimizeBlockLoopP (p + 1) e minimized
    else ({ s with clause := s.clause.set! p INVALID_LIT } : Solver).minimizeBlockLoopP (p + 1) e (minimized + 1)
  else (minimized, s)
termination_by e - p

theorem minimizeBlockLoop_eqP (e : Nat) :
    ∀ k (s : Solver) (p minimized : Nat) (hc : MinCert s)
      (hl : ∀ q, p ≤ q → q < e → s.value (s.clause.get! q) = VAL_FALSE), e - p = k →
      s.minimizeBlockLoop p e minimized hc hl = s.minimizeBlockLoopP p e minimized := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro s p minimized hc hl hk
  rw [minimizeBlockLoop, minimizeBlockLoopP]
  by_cases hp : p < e
  · rw [dite_eq_left hp, dite_eq_left hp]
    dsimp only
    rw [minimizeLiteralTopP_eq s _ true ⟨hc, hl p (Nat.le_refl _) hp⟩]
    generalize s.minimizeLiteralTop (s.clause.get! p) true ⟨hc, hl p (Nat.le_refl _) hp⟩ = R
    obtain ⟨⟨ok, s'⟩, hr⟩ := R
    dsimp only
    split
    · exact ih _ (by omega) _ _ _ _ _ rfl
    · exact ih _ (by omega) _ _ _ _ _ rfl
  · rw [dite_eq_right hp, dite_eq_right hp]

noncomputable def minimizeBlockP (s : Solver) (beginBlock endBlock : Nat) : Nat × Solver :=
  s.minimizeBlockLoopP beginBlock endBlock 0

theorem minimizeBlock_eqP (s : Solver) (b e : Nat) (h : MBPre s b e) :
    s.minimizeBlock b e h = s.minimizeBlockP b e :=
  minimizeBlockLoop_eqP e _ s b 0 h.1 h.2 rfl

noncomputable def minimizeAndShrinkBlockP (s : Solver) (endBlock : Nat) : Nat × Solver :=
  let (beginBlock, level, maxTrail) := s.nextBlock endBlock
  let opened := endBlock - beginBlock
  if opened < 2 then (beginBlock, s)
  else
    let (shrunken, s) := s.shrinkBlockP beginBlock endBlock level maxTrail
    if shrunken == 0 then
      let (_, s) := s.minimizeBlockP beginBlock endBlock
      (beginBlock, s)
    else (beginBlock, s)

theorem minimizeAndShrinkBlock_eqP (s : Solver) (e : Nat) (h : MASPre s e) :
    s.minimizeAndShrinkBlock e h = s.minimizeAndShrinkBlockP e := by
  unfold minimizeAndShrinkBlock minimizeAndShrinkBlockP
  dsimp only
  by_cases ho : e - (s.nextBlock e).1 < 2
  · rw [dite_eq_left ho]
    generalize s.nextBlock e = N at ho ⊢
    obtain ⟨b, l, mt⟩ := N
    dsimp only at ho ⊢
    rw [ite_eq_left ho]
  rw [dite_eq_right ho]
  by_cases hz : ((s.shrinkBlock (s.nextBlock e).1 e (s.nextBlock e).2.1 (s.nextBlock e).2.2 (h ho).1).1
      == 0) = true
  · rw [dite_eq_left hz, minimizeBlock_eqP, shrinkBlock_eqP]
    rw [shrinkBlock_eqP] at hz
    generalize s.nextBlock e = N at ho hz ⊢
    obtain ⟨b, l, mt⟩ := N
    dsimp only at ho hz ⊢
    rw [ite_eq_right ho]
    generalize s.shrinkBlockP b e l mt = S at hz ⊢
    obtain ⟨k, s'⟩ := S
    dsimp only at hz ⊢
    rw [ite_eq_left hz]
  · rw [dite_eq_right hz, shrinkBlock_eqP]
    rw [shrinkBlock_eqP] at hz
    generalize s.nextBlock e = N at ho hz ⊢
    obtain ⟨b, l, mt⟩ := N
    dsimp only at ho hz ⊢
    rw [ite_eq_right ho]
    generalize s.shrinkBlockP b e l mt = S at hz ⊢
    obtain ⟨k, s'⟩ := S
    dsimp only at hz ⊢
    rw [ite_eq_right hz]

theorem minimizeAndShrinkBlockP_lt (s : Solver) {e : Nat} (he : 0 < e) :
    (s.minimizeAndShrinkBlockP e).1 < e := by
  have := nextBlock_lt s he
  unfold minimizeAndShrinkBlockP
  generalize s.nextBlock e = nb at this
  obtain ⟨b, level, maxTrail⟩ := nb
  simp only at this ⊢
  split
  · exact this
  · generalize s.shrinkBlockP b e level maxTrail = R
    obtain ⟨n, s1⟩ := R
    simp only
    split <;> exact this

noncomputable def shrinkClauseLoopP (s : Solver) (endBlock : Nat) : Solver :=
  if _h : endBlock = 0 then s
  else
    let r := s.minimizeAndShrinkBlockP endBlock
    shrinkClauseLoopP r.2 r.1
termination_by endBlock
decreasing_by exact minimizeAndShrinkBlockP_lt s (by omega)

theorem shrinkClauseLoop_eqP : ∀ (E : Nat) (s : Solver) (h : ShrinkPre s E),
    s.shrinkClauseLoop E h = s.shrinkClauseLoopP E := by
  intro E
  induction E using Nat.strongRecOn with
  | _ E ih =>
  intro s h
  rw [shrinkClauseLoop, shrinkClauseLoopP]
  by_cases hE : E = 0
  · rw [dite_eq_left hE, dite_eq_left hE]
  rw [dite_eq_right hE, dite_eq_right hE]
  dsimp only
  refine (ih _ (minimizeAndShrinkBlock_lt s _ (by omega)) _ _).trans ?_
  rw [minimizeAndShrinkBlock_eqP]

noncomputable def shrinkClauseP (s : Solver) : Solver :=
  let s := s.shrinkClauseLoopP s.clause.size
  let s := s.compactClause
  s.resetPoisoned

theorem shrinkClause_eqP (s : Solver) (h : ShrinkPre s s.clause.size) :
    s.shrinkClause h = s.shrinkClauseP := by
  unfold shrinkClause shrinkClauseP
  rw [shrinkClauseLoop_eqP]

/-! ### `kissat_analyze` -/

noncomputable def minimizeDeducedP (s : Solver) : Solver :=
  if s.options.minimize != 0 then
    let s := s.sortDeducedClause.minimizeClauseP
    if s.options.shrink != 0 then s.shrinkClauseP else s
  else s

theorem minimizeDeduced_eqP (s : Solver) (h : MinDedPre s) : s.minimizeDeduced h = s.minimizeDeducedP := by
  unfold minimizeDeduced minimizeDeducedP
  by_cases hm : (s.options.minimize != 0) = true
  · rw [dite_eq_left hm, ite_eq_left hm]
    dsimp only
    by_cases hs : ((s.sortDeducedClause.minimizeClause (h hm).1.1 (h hm).1.2).options.shrink != 0) = true
    · rw [dite_eq_left hs, shrinkClause_eqP, minimizeClause_eqP]
      rw [minimizeClause_eqP] at hs
      rw [ite_eq_left hs]
    · rw [dite_eq_right hs, minimizeClause_eqP]
      rw [minimizeClause_eqP] at hs
      rw [ite_eq_right hs]
  · rw [dite_eq_right hm, ite_eq_right hm]

noncomputable def learnDeducedP (s : Solver) : Solver :=
  s.minimizeDeducedP.analyzeReasonSideLiterals.learnClause.resetAnalysisButNotAnalyzedLiterals

theorem learnDeduced_eqP (s : Solver) (h : MinDedPre s) : s.learnDeduced h = s.learnDeducedP := by
  unfold learnDeduced learnDeducedP
  rw [minimizeDeduced_eqP]

/-- One iteration of the analysis loop up to the bump, with `learnDeducedP` (proof model). -/
noncomputable def analyzeStepCoreP (s : Solver) (conflict : CRef) : (Int ⊕ CRef) × Solver :=
  let (forced, conflictLevel, s) := s.oneLiteralOnConflictLevel conflict
  if forced then (.inl 1, s)
  else if conflictLevel == 0 then (.inl (-1), s)
  else if conflictLevel == 1 then (.inl 1, s.analyzeFailedLiteral conflict)
  else
    match s.deduceFirstUipClause conflict with
    | (some c, s) =>
      let s := s.resetAnalysisButNotAnalyzedLiterals
      let s := INC! s conflicts
      let s := if s.nConflicts > s.limits.glueConflicts then s.updateTierLimits else s
      (.inr c, s)
    | (none, s) => (.inl 1, s.learnDeducedP)

theorem analyzeStepCore_eqP (s : Solver) (c : CRef) (hm : CorePre s c) :
    s.analyzeStepCore c hm = s.analyzeStepCoreP c := by
  unfold analyzeStepCore analyzeStepCoreP
  split
  rename_i forced cl s1 ho
  conv => rhs; rw [ho]
  dsimp only
  by_cases hf : forced = true
  · rw [dite_eq_left hf, ite_eq_left hf]
  rw [dite_eq_right hf, ite_eq_right hf]
  by_cases h0 : (cl == 0) = true
  · rw [dite_eq_left h0, ite_eq_left h0]
  rw [dite_eq_right h0, ite_eq_right h0]
  by_cases h1 : (cl == 1) = true
  · rw [dite_eq_left h1, ite_eq_left h1]
  rw [dite_eq_right h1, ite_eq_right h1]
  split
  · rename_i c' s2 hd
    conv => rhs; rw [hd]
  · rename_i s2 hd
    conv => rhs; rw [hd]
    dsimp only
    rw [learnDeduced_eqP]

end Solver
end LeanKissat
