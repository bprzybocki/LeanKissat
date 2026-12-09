import LeanKissat.Proofs.CompactRewatch

/-!
# Moving clauses of renamed states (`move_redundant_clauses_to_the_end`)
-/

namespace LeanKissat
namespace Solver
open Arena

theorem shrunken_of_key {w w' : UInt32} (h : (w &&& keyMask) = (w' &&& keyMask)) :
    (w &&& ClauseHeader.shrunkenBit != 0) = (w' &&& ClauseHeader.shrunkenBit != 0) :=
  key_bit w w' h (Or.inr (Or.inr rfl))

/-- Rewriting a header word by the same key-preserving function in both arenas. -/
theorem ArenaRen.setWord0 {R : RenMap} {A B : Arena} (h : ArenaRen R A B) (hl : A.Layout) {r : Ref}
    (hr : r ∈ A.chain 0 A.sizeWards) (hshr : ∀ x ∈ A.chain 0 A.sizeWards, A.shrunken x = false)
    (f : UInt32 → UInt32) (hf : ∀ w, (f w &&& keyMask) = (w &&& keyMask)) :
    ArenaRen R (A.setWord0 r (f (A.word0 r))) (B.setWord0 r (f (B.word0 r))) := by
  have hS := setWord0_same hl hr (hf (A.word0 r))
  have hw0 : B.word0 r = A.word0 r := (h.cl r hr).1
  have hgetB : ∀ j, (B.setWord0 r (f (B.word0 r))).words.get! j =
      if base r = j ∧ j < B.words.size then f (B.word0 r) else B.words.get! j := by
    intro j; simp only [Arena.setWord0, U32Vec.get!_set!]
  have hgetA : ∀ j, (A.setWord0 r (f (A.word0 r))).words.get! j =
      if base r = j ∧ j < A.words.size then f (A.word0 r) else A.words.get! j := by
    intro j; simp only [Arena.setWord0, U32Vec.get!_set!]
  have hszB : (B.setWord0 r (f (B.word0 r))).words.size = B.words.size := by simp [Arena.setWord0]
  have hszA : (A.setWord0 r (f (A.word0 r))).words.size = A.words.size := by simp [Arena.setWord0]
  -- reads of the other positions of a chain clause
  have hoth : ∀ x ∈ A.chain 0 A.sizeWards, ∀ j, (j = base x + 1 ∨ j = base x + 2 ∨
      (∃ k, k < (A.size x).toNat ∧ j = litPos x k) ∨ (x ≠ r ∧ j = base x)) →
      (A.setWord0 r (f (A.word0 r))).words.get! j = A.words.get! j ∧
      (B.setWord0 r (f (B.word0 r))).words.get! j = B.words.get! j := by
    intro x hx j hj
    have hne := header_ne hl hr hx
    have hjr : base r ≠ j := by
      rcases hj with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨hxr, rfl⟩
      · exact hne.1
      · exact hne.2.1
      · exact hne.2.2.1 k hk
      · exact hne.2.2.2 (Ne.symm hxr)
    rw [hgetA, hgetB, ite_eq_right (fun e => hjr e.1), ite_eq_right (fun e => hjr e.1)]; exact ⟨rfl, rfl⟩
  have hbr : base r < A.words.size := by
    have h1 := hl.mem_bounds hr
    have h2 := hl.mult4
    have h3 := wardsOfClause_pos (A.ext r)
    unfold base; unfold sizeWards at h1; omega
  have hA0 : (A.setWord0 r (f (A.word0 r))).word0 r = f (A.word0 r) := by
    show (A.setWord0 r (f (A.word0 r))).words.get! (base r) = _
    rw [hgetA, ite_eq_left ⟨rfl, hbr⟩]
  have hB0 : (B.setWord0 r (f (B.word0 r))).word0 r = f (B.word0 r) := by
    show (B.setWord0 r (f (B.word0 r))).words.get! (base r) = _
    rw [hgetB, ite_eq_left ⟨rfl, by rw [h.wsize]; exact hbr⟩]
  have hshB : ∀ x ∈ A.chain 0 A.sizeWards, B.shrunken x = false := by
    intro x hx; unfold Arena.shrunken; rw [flag_eq_of_word0 (h.cl x hx).1]; exact hshr x hx
  have hshB' : ∀ x ∈ A.chain 0 A.sizeWards, (B.setWord0 r (f (B.word0 r))).shrunken x = false := by
    intro x hx
    by_cases e : x = r
    · subst e; unfold Arena.shrunken Arena.flag; rw [hB0, shrunken_of_key (hf _)]; exact hshB x hx
    · unfold Arena.shrunken Arena.flag
      have := (hoth x hx (base x) (Or.inr (Or.inr (Or.inr ⟨e, rfl⟩)))).2
      show ((B.setWord0 r (f (B.word0 r))).words.get! (base x) &&& _ != 0) = false
      rw [this]; exact hshB x hx
  have hswB : (B.setWord0 r (f (B.word0 r))).sizeWards = B.sizeWards := by unfold Arena.sizeWards; rw [hszB]
  have hchB : (B.setWord0 r (f (B.word0 r))).chain 0 (B.setWord0 r (f (B.word0 r))).sizeWards =
      A.chain 0 A.sizeWards := by
    have := chain_congr' hswB.symm B.sizeWards 0 (fun x hx => by
      rw [h.chain] at hx
      exact ⟨((hoth x hx (base x + 2) (Or.inr (Or.inl rfl))).2).symm, hshB x hx, hshB' x hx⟩)
    rw [hswB, ← this, h.chain]
  refine ⟨by rw [hszB, hszA, h.wsize], by rw [hchB, hS.chain], fun x hx => ?_, fun x hx i hi => ?_⟩
  · rw [hS.chain] at hx
    obtain ⟨c1, c2, c3, c4⟩ := h.cl x hx
    have e1 := hoth x hx (base x + 1) (Or.inl rfl)
    have e2 := hoth x hx (base x + 2) (Or.inr (Or.inl rfl))
    have hsz' : (A.setWord0 r (f (A.word0 r))).size x = A.size x := e2.1
    have hse : (B.setWord0 r (f (B.word0 r))).searched x = (A.setWord0 r (f (A.word0 r))).searched x := by
      show (B.setWord0 r (f (B.word0 r))).words.get! (base x + 1) = (A.setWord0 r (f (A.word0 r))).words.get! (base x + 1)
      rw [e1.1, e1.2]; exact c2
    have hsi : (B.setWord0 r (f (B.word0 r))).size x = (A.setWord0 r (f (A.word0 r))).size x := by
      show (B.setWord0 r (f (B.word0 r))).words.get! (base x + 2) = (A.setWord0 r (f (A.word0 r))).words.get! (base x + 2)
      rw [e2.1, e2.2]; exact c3
    refine ⟨?_, hse, hsi, fun i hi => ?_⟩
    · by_cases e : x = r
      · subst e; rw [hA0, hB0, hw0]
      · have e0 := hoth x hx (base x) (Or.inr (Or.inr (Or.inr ⟨e, rfl⟩)))
        show (B.setWord0 r (f (B.word0 r))).words.get! (base x) = (A.setWord0 r (f (A.word0 r))).words.get! (base x)
        rw [e0.1, e0.2]; exact c1
    · rw [hsz'] at hi
      have ei := hoth x hx (litPos x i) (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
      show (B.setWord0 r (f (B.word0 r))).words.get! (litPos x i) = R.rL ((A.setWord0 r (f (A.word0 r))).words.get! (litPos x i))
      rw [ei.1, ei.2]; exact c4 i hi
  · rw [hS.chain] at hx
    have e2 := hoth x hx (base x + 2) (Or.inr (Or.inl rfl))
    have hsz' : (A.setWord0 r (f (A.word0 r))).size x = A.size x := e2.1
    rw [hsz'] at hi
    have ei := hoth x hx (litPos x i) (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
    show R.KA ((A.setWord0 r (f (A.word0 r))).words.get! (litPos x i))
    rw [ei.1]; exact h.kept x hx i hi


theorem RenX.np {R : RenMap} {a b : Solver} (h : RenX R a b) (v : Bool) :
    RenX R { a with notPorted := v } { b with notPorted := v } := by
  have hs : stripRen { b with notPorted := v } = stripRen { a with notPorted := v } := by
    show { stripRen b with notPorted := v } = { stripRen a with notPorted := v }; rw [h.strip]
  exact ⟨hs, h.vars, h.val, h.lvl, h.atrail, h.bits, h.bitsF, h.reason, h.trail, h.trailK, h.asz, h.unassigned, h.unflushed,
    h.ent, h.entK, h.words, h.wsz, h.flags, h.fsize, h.fhi, h.vz, h.ahi, h.entA, h.fdec, h.tsz⟩

theorem RenX.trail_get {R : RenMap} {a b : Solver} (h : RenX R a b) {i : Nat} (hi : i < a.asg.trail.size) :
    b.asg.trail.get! i = R.rL (a.asg.trail.get! i) ∧ R.KA (a.asg.trail.get! i) := by
  have ht := h.trail
  have hmem : a.asg.trail.get! i ∈ a.trailL := U32Vec.get!_mem_view _ _ hi
  refine ⟨?_, h.trailK _ hmem⟩
  have e1 : b.asg.trail.get! i = b.trailL.getD i 0 := U32Vec.get!_eq_view _ _
  have e2 : a.asg.trail.get! i = a.trailL.getD i 0 := U32Vec.get!_eq_view _ _
  rw [e1, ht, e2, getD_map_lt R.rL _ i 0 0 (by simpa [trailL] using hi)]

theorem RenX.trail_size {R : RenMap} {a b : Solver} (h : RenX R a b) : b.asg.trail.size = a.asg.trail.size := by
  have := congrArg List.length h.trail
  simpa [trailL] using this

theorem RenX.idx_K {R : RenMap} {a b : Solver} (h : RenX R a b) {x : Lit} (hx : R.KA x) :
    b.asg.aLevel.get! (IDX (R.rL x)).toNat = a.asg.aLevel.get! (IDX x).toNat ∧
    b.asg.aBits.get! (IDX (R.rL x)).toNat = a.asg.aBits.get! (IDX x).toNat ∧
    ((a.asg.aBits.get! (IDX x).toNat &&& ABits.binary != 0) = false →
      b.asg.aReason.get! (IDX (R.rL x)).toNat = a.asg.aReason.get! (IDX x).toNat) := by
  have hk := R.kρ _ hx.1
  have hf : ¬ R.fx (R.σ (R.ρ (IDX x).toNat)) := by rw [hk.2.2]; exact hx.2
  have e := (h.reason _ hk.2.1 hf).1
  rw [hk.2.2] at e
  have eb := h.bits _ hk.2.1 hf
  rw [hk.2.2] at eb
  rw [R.idx_rL hx.kl, h.lvl _ hk.2.1, eb, hk.2.2]
  exact ⟨rfl, rfl, e⟩


theorem setReason_key (w : UInt32) (m : Bool) :
    ((if m then w ||| ClauseHeader.reasonBit else w &&& ~~~ClauseHeader.reasonBit) &&& keyMask) = (w &&& keyMask) := by
  simp only [keyMask, ClauseHeader.reasonBit, ClauseHeader.garbageBit, ClauseHeader.redundantBit,
    ClauseHeader.shrunkenBit]
  cases m <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> bv_k

/-- Marking the reason clauses of renamed states. -/
theorem markReasonLoop_couple {R : RenMap} (start : Ref) (mark : Bool) (n : Nat) (t : Solver)
    (hch : ∀ j < n, t.asg.aLevel.get! (IDX (t.asg.trail.get! j)).toNat ≠ 0 →
      t.isBinaryReason (IDX (t.asg.trail.get! j)) = false →
      t.reasonIdx (IDX (t.asg.trail.get! j)) ≠ DECISION_REASON → ¬ t.reasonIdx (IDX (t.asg.trail.get! j)) < start →
      t.reasonIdx (IDX (t.asg.trail.get! j)) ∈ t.arena.chain 0 t.arena.sizeWards) (hn : n ≤ t.asg.trail.size)
    (hl : t.arena.Layout) (hshr : ∀ x ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.shrunken x = false) :
    ∀ (k : Nat) (sa sb : Solver) (i : Nat), n - i = k → sa.asg = t.asg → Arena.Same t.arena sa.arena → RenX R sa sb →
      ArenaRen R sa.arena sb.arena →
      RenX R (markReasonLoop start mark n sa i) (markReasonLoop start mark n sb i) ∧
      ArenaRen R (markReasonLoop start mark n sa i).arena (markReasonLoop start mark n sb i).arena ∧
      (markReasonLoop start mark n sa i).asg = t.asg ∧ Arena.Same t.arena (markReasonLoop start mark n sa i).arena := by
  intro k
  induction k with
  | zero =>
    intro sa sb i hk hasg hS hX hA
    rw [markReasonLoop.eq_def start mark n sa i, markReasonLoop.eq_def start mark n sb i, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact ⟨hX, hA, hasg, hS⟩
  | succ k ih =>
    intro sa sb i hk hasg hS hX hA
    have hi : i < n := by omega
    rw [markReasonLoop.eq_def start mark n sa i, markReasonLoop.eq_def start mark n sb i, ite_eq_left hi, ite_eq_left hi]
    dsimp only
    have hit : i < sa.asg.trail.size := by rw [hasg]; omega
    obtain ⟨et, eK⟩ := hX.trail_get hit
    obtain ⟨eL, eB, eR⟩ := hX.idx_K eK
    have hlay : sa.arena.Layout := hS.layout hl
    have hshr' : ∀ x ∈ sa.arena.chain 0 sa.arena.sizeWards, sa.arena.shrunken x = false := by
      intro x hx; rw [hS.chain] at hx; rw [(hS.flags hx).2.2]; exact hshr x hx
    have elv : (sb.levelIdx (IDX (sb.asg.trail.get! i)) == 0) = (sa.levelIdx (IDX (sa.asg.trail.get! i)) == 0) := by
      unfold levelIdx; rw [et, eL]
    have ebin : sb.isBinaryReason (IDX (sb.asg.trail.get! i)) = sa.isBinaryReason (IDX (sa.asg.trail.get! i)) := by
      unfold isBinaryReason abit abits; rw [et, eB]
    rw [elv]
    by_cases h0 : (sa.levelIdx (IDX (sa.asg.trail.get! i)) == 0) = true
    · rw [ite_eq_left h0, ite_eq_left h0]
      exact ih _ _ _ (by omega) hasg hS (hX.np true) hA
    rw [ite_eq_right h0, ite_eq_right h0, ebin]
    by_cases hb : sa.isBinaryReason (IDX (sa.asg.trail.get! i)) = true
    · rw [ite_eq_left (by simp [hb]), ite_eq_left (by simp [hb])]
      exact ih _ _ _ (by omega) hasg hS hX hA
    have erf : sb.reasonIdx (IDX (sb.asg.trail.get! i)) = sa.reasonIdx (IDX (sa.asg.trail.get! i)) := by
      unfold reasonIdx; rw [et]
      exact eR (by simpa [isBinaryReason, abit, abits] using hb)
    rw [erf]
    by_cases hd : (sa.reasonIdx (IDX (sa.asg.trail.get! i)) == DECISION_REASON ||
        sa.reasonIdx (IDX (sa.asg.trail.get! i)) < start) = true
    · rw [ite_eq_left (by simp [hb, hd]), ite_eq_left (by simp [hb, hd])]
      exact ih _ _ _ (by omega) hasg hS hX hA
    rw [ite_eq_right (by simp only [Bool.or_eq_true] at hd ⊢; simpa [hb] using hd),
      ite_eq_right (by simp only [Bool.or_eq_true] at hd ⊢; simpa [hb] using hd)]
    have hrc : sa.reasonIdx (IDX (sa.asg.trail.get! i)) ∈ sa.arena.chain 0 sa.arena.sizeWards := by
      rw [hS.chain]
      have h1 : t.asg.aLevel.get! (IDX (t.asg.trail.get! i)).toNat ≠ 0 := by
        rw [← hasg]; simpa [levelIdx] using h0
      have h2 : t.isBinaryReason (IDX (t.asg.trail.get! i)) = false := by
        simp only [isBinaryReason, abit, abits, ← hasg]; simpa [isBinaryReason, abit, abits] using hb
      simp only [Bool.or_eq_true, beq_iff_eq, not_or, decide_eq_true_eq] at hd
      have h3 : t.reasonIdx (IDX (t.asg.trail.get! i)) ≠ DECISION_REASON := by
        simp only [reasonIdx, ← hasg]; exact hd.1
      have h4 : ¬ t.reasonIdx (IDX (t.asg.trail.get! i)) < start := by
        simp only [reasonIdx, ← hasg]; exact hd.2
      have := hch i hi h1 h2 h3 h4
      simp only [reasonIdx, hasg] at this ⊢; exact this
    have hA' := hA.setWord0 hlay hrc hshr' _ (fun w => setReason_key w mark)
    exact ih _ _ _ (by omega) hasg (hS.trans (setReason_same hlay hrc mark)) (hX.arena _ _) hA'


/-! ### Moving one clause -/

/-- The arenas of the compacting move against the non-compacting one: the prefix below `ref` is
  untouched and the moved clauses are renamed. -/
structure CMv (R : RenMap) (B0 : Arena) (ref : Ref) (Ea Eb : Arena) (pairs : List (Ref × Ref)) : Prop where
  wsize : Eb.words.size = Ea.words.size
  lo : ∀ j < 4 * ref.toNat, Eb.words.get! j = B0.words.get! j
  cl : ∀ pr ∈ pairs, Eb.word0 pr.1 = Ea.word0 pr.1 ∧ Eb.searched pr.1 = Ea.searched pr.1 ∧
    Eb.size pr.1 = Ea.size pr.1 ∧ ∀ i < (Ea.size pr.1).toNat, Eb.lit pr.1 i = R.rL (Ea.lit pr.1 i)

theorem lit_of_litsL {a b : Arena} {x y : Ref} (h : a.litsL x = b.litsL y) (i : Nat) (hi : i < (a.size x).toNat) :
    a.lit x i = b.lit y i := by
  have hl := congrArg List.length h
  simp only [litsL, List.length_map, List.length_range] at hl
  have := congrArg (fun L : List Lit => L[i]?) h
  simp only [litsL, List.getElem?_map, List.getElem?_range hi, List.getElem?_range (hl ▸ hi), Option.map_some,
    Option.some.injEq] at this
  exact this

/-- Appending a clause at `q` whose header and literals are related. -/
theorem CMv.step {R : RenMap} {B0 : Arena} {ref : Ref} {Ea Eb : Arena} {pairs : List (Ref × Ref)} {q : Nat}
    (hM : CMv R B0 ref Ea Eb pairs) (hlay : LayoutTo Ea ref q (pairs.map Prod.fst)) (hrq : ref.toNat ≤ q)
    {Fa Fb : Arena} (hsz : Fb.words.size = Fa.words.size)
    (ha : ∀ j < 4 * q, Fa.words.get! j = Ea.words.get! j) (hb : ∀ j < 4 * q, Fb.words.get! j = Eb.words.get! j)
    {x o : Ref} (h0 : Fb.word0 x = Fa.word0 x) (h1 : Fb.searched x = Fa.searched x) (h2 : Fb.size x = Fa.size x)
    (h3 : ∀ i < (Fa.size x).toNat, Fb.lit x i = R.rL (Fa.lit x i)) :
    CMv R B0 ref Fa Fb (pairs ++ [(x, o)]) := by
  refine ⟨hsz, fun j hj => by rw [hb j (by omega)]; exact hM.lo j hj, fun pr hpr => ?_⟩
  rcases List.mem_append.mp hpr with hpr | hpr
  · obtain ⟨c0, c1, c2, c3⟩ := hM.cl pr hpr
    obtain ⟨_, hb2, _⟩ := hlay.mem_bounds _ (List.mem_map_of_mem hpr)
    have hw := wardsOfClause_mono (size_le_ext Ea pr.1)
    have hf := wardsOfClause_fits (Ea.size pr.1).toNat
    have r : ∀ j, j < 4 * pr.1.toNat + 3 + (Ea.size pr.1).toNat →
        Fa.words.get! j = Ea.words.get! j ∧ Fb.words.get! j = Eb.words.get! j :=
      fun j hj => ⟨ha j (by omega), hb j (by omega)⟩
    have e0 := r (4 * pr.1.toNat) (by omega)
    have e1 := r (4 * pr.1.toNat + 1) (by omega)
    have e2 := r (4 * pr.1.toNat + 2) (by omega)
    have hs : Fa.size pr.1 = Ea.size pr.1 := e2.1
    refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
    · show Fb.words.get! (4 * pr.1.toNat) = Fa.words.get! (4 * pr.1.toNat); rw [e0.1, e0.2]; exact c0
    · show Fb.words.get! (4 * pr.1.toNat + 1) = Fa.words.get! (4 * pr.1.toNat + 1); rw [e1.1, e1.2]; exact c1
    · show Fb.words.get! (4 * pr.1.toNat + 2) = Fa.words.get! (4 * pr.1.toNat + 2); rw [e2.1, e2.2]; exact c2
    · rw [hs] at hi
      have ei := r (4 * pr.1.toNat + 3 + i) (by omega)
      show Fb.words.get! (4 * pr.1.toNat + 3 + i) = R.rL (Fa.words.get! (4 * pr.1.toNat + 3 + i))
      rw [ei.1, ei.2]; exact c3 i hi
  · simp at hpr; subst hpr; exact ⟨h0, h1, h2, h3⟩

theorem RenX.value_rL {R : RenMap} {a b : Solver} (h : RenX R a b) {x : Lit} (hx : R.KL x) :
    b.value (R.rL x) = a.value x := by
  unfold value; rw [h.val, ite_eq_left (R.rL_lt hx), R.sL_rL hx]

/-- `get_forced` on related clauses. -/
theorem RenX.np_eq {R : RenMap} {a b : Solver} (h : RenX R a b) : b.notPorted = a.notPorted := by
  have := congrArg Solver.notPorted h.strip; exact this

theorem sweepFinal_np (t : Solver) (d : Ref) (fr li : Option Ref) :
    ((t.updateFirstReducibleEnd d fr).updateLastIrredundantEnd d li).resetLastLearned.notPorted = t.notPorted :=
  (sweepFinal_fields t d fr li).2.2.2.1

theorem getForcedLoop_couple {R : RenMap} {a b : Solver} (hX : RenX R a b) (da db : Ref) (n : Nat)
    (hl : ∀ k < n, b.arena.lit db k = R.rL (a.arena.lit da k) ∧ R.KA (a.arena.lit da k)) (i : Nat) :
    (a.getForcedLoop da n i = INVALID_LIT ∧ b.getForcedLoop db n i = INVALID_LIT) ∨
      (∃ k < n, a.getForcedLoop da n i = a.arena.lit da k ∧ b.getForcedLoop db n i = R.rL (a.arena.lit da k)) := by
  suffices H : ∀ d i, n - i = d → (a.getForcedLoop da n i = INVALID_LIT ∧ b.getForcedLoop db n i = INVALID_LIT) ∨
      (∃ k < n, a.getForcedLoop da n i = a.arena.lit da k ∧ b.getForcedLoop db n i = R.rL (a.arena.lit da k)) from
    H _ i rfl
  intro d
  induction d with
  | zero =>
    intro i hd; left
    exact ⟨by rw [getForcedLoop.eq_def a da n i, ite_eq_right (by omega)],
      by rw [getForcedLoop.eq_def b db n i, ite_eq_right (by omega)]⟩
  | succ d ih =>
    intro i hd
    rw [getForcedLoop.eq_def a da n i, getForcedLoop.eq_def b db n i, ite_eq_left (show i < n by omega),
      ite_eq_left (show i < n by omega)]
    dsimp only
    obtain ⟨e1, e2⟩ := hl i (by omega)
    rw [e1, hX.value_rL e2.kl]
    by_cases hv : vTrue (a.value (a.arena.lit da i)) = true
    · rw [ite_eq_left hv, ite_eq_left hv]; right; exact ⟨i, by omega, rfl, rfl⟩
    · rw [ite_eq_right hv, ite_eq_right hv]; exact ih (i + 1) (by omega)

theorem reasonMoves_couple {R : RenMap} {a b : Solver} (hX : RenX R a b) {f : Lit} (hf : R.KA f) (o : Ref) :
    b.reasonMoves (R.rL f) o = a.reasonMoves f o := by
  have hk := R.kρ _ hf.1
  obtain ⟨_, eB, eR⟩ := hX.idx_K hf
  have hia : (IDX f).toNat < a.vars.toNat := by rw [hX.vars.1]; exact hk.1
  have hib : (IDX (R.rL f)).toNat < b.vars.toNat := by rw [hX.vars.2]; exact R.rL_lt hf.kl
  have hI : (IDX INVALID_LIT).toNat = 2147483647 := by decide
  have hsm := R.small
  have hle := R.le
  have hna : f ≠ INVALID_LIT := fun e => by rw [e, hI, hX.vars.1] at hia; omega
  have hnb : R.rL f ≠ INVALID_LIT := fun e => by rw [e, hI, hX.vars.2] at hib; omega
  have ha : IDX f < a.vars := UInt32.lt_iff_toNat_lt.mpr hia
  have hb : IDX (R.rL f) < b.vars := UInt32.lt_iff_toNat_lt.mpr hib
  unfold reasonMoves isBinaryReason abit abits reasonIdx
  rw [eB]
  have e1 : (R.rL f != INVALID_LIT) = true := bne_iff_ne.mpr hnb
  have e2 : (f != INVALID_LIT) = true := bne_iff_ne.mpr hna
  rw [e1, e2]
  cases hbit : (a.asg.aBits.get! (IDX f).toNat &&& ABits.binary != 0)
  · rw [eR hbit]; simp [ha, hb]
  · simp

/-- Setting the reason of a kept variable in both states. -/
theorem RenX.setR {R : RenMap} {a b : Solver} (h : RenX R a b) {f : Lit} (hf : R.KA f)
    (hbin : (a.asg.aBits.get! (IDX f).toNat &&& ABits.binary != 0) = false)
    (hsz : (IDX f).toNat < a.asg.aReason.size) (d : Ref) :
    RenX R { a with asg := { a.asg with aReason := a.asg.aReason.set! (IDX f).toNat d } }
      { b with asg := { b.asg with aReason := b.asg.aReason.set! (IDX (R.rL f)).toNat d } } := by
  have hk := R.kρ _ hf.1
  have hρ := R.idx_rL hf.kl
  have hbsz : (IDX (R.rL f)).toNat < b.asg.aReason.size := by rw [hρ]; exact Nat.lt_of_lt_of_le hk.2.1 h.asz.2.2.1
  refine ⟨h.strip, h.vars, h.val, h.lvl, h.atrail, h.bits, h.bitsF, fun v hv hfx => ?_, h.trail, h.trailK,
    ⟨h.asz.1, h.asz.2.1, by simpa using h.asz.2.2.1, h.asz.2.2.2⟩, h.unassigned, h.unflushed, h.ent, h.entK,
    h.words, h.wsz, h.flags, h.fsize, h.fhi, h.vz, h.ahi, h.entA, h.fdec, h.tsz⟩
  have g1 : (b.asg.aReason.set! (IDX (R.rL f)).toNat d).get! v =
      if (IDX (R.rL f)).toNat = v then d else b.asg.aReason.get! v := by
    rw [U32Vec.get!_set!]
    by_cases e : (IDX (R.rL f)).toNat = v
    · rw [ite_eq_left ⟨e, by rw [← e]; exact hbsz⟩, ite_eq_left e]
    · rw [ite_eq_right (fun h' => e h'.1), ite_eq_right e]
  have g2 : (a.asg.aReason.set! (IDX f).toNat d).get! (R.σ v) =
      if (IDX f).toNat = R.σ v then d else a.asg.aReason.get! (R.σ v) := by
    rw [U32Vec.get!_set!]
    by_cases e : (IDX f).toNat = R.σ v
    · rw [ite_eq_left ⟨e, by rw [← e]; exact hsz⟩, ite_eq_left e]
    · rw [ite_eq_right (fun h' => e h'.1), ite_eq_right e]
  show ((a.asg.aBits.get! (R.σ v) &&& ABits.binary != 0) = false →
      (b.asg.aReason.set! (IDX (R.rL f)).toNat d).get! v = (a.asg.aReason.set! (IDX f).toNat d).get! (R.σ v)) ∧
    ((a.asg.aBits.get! (R.σ v) &&& ABits.binary != 0) = true → asgF a.asg (R.σ v) = true →
      (b.asg.aReason.set! (IDX (R.rL f)).toNat d).get! v = R.M ((a.asg.aReason.set! (IDX f).toNat d).get! (R.σ v)))
  rw [g1, g2]
  by_cases e : (IDX (R.rL f)).toNat = v
  · have hs : R.σ v = (IDX f).toNat := by rw [← e, hρ, hk.2.2]
    rw [ite_eq_left e, hs, ite_eq_left rfl]
    exact ⟨fun _ => rfl, fun hb => absurd hb (by rw [hbin]; simp)⟩
  · have hs : (IDX f).toNat ≠ R.σ v := fun e' => e (by rw [hρ, e', (R.sσ v hv).2])
    rw [ite_eq_right e, ite_eq_right hs]
    exact h.reason v hv hfx

theorem updateLargeReason_couple {R : RenMap} {a b : Solver} (hX : RenX R a b) {f : Lit} (hf : R.KA f)
    (hbin : (a.asg.aBits.get! (IDX f).toNat &&& ABits.binary != 0) = false)
    (hsz : (IDX f).toNat < a.asg.aReason.size) (d : Ref) :
    RenX R (a.updateLargeReason f d) (b.updateLargeReason (R.rL f) d) ∧
    (a.updateLargeReason f d).arena = a.arena.setReason d false ∧
    (b.updateLargeReason (R.rL f) d).arena = b.arena.setReason d false := by
  obtain ⟨_, _, eR⟩ := hX.idx_K hf
  have er : b.reasonIdx (IDX (R.rL f)) = a.reasonIdx (IDX f) := eR hbin
  unfold updateLargeReason
  dsimp only
  rw [er]
  by_cases hc : (a.reasonIdx (IDX f) != d) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact ⟨(hX.setR hf hbin hsz d).arena _ _, rfl, rfl⟩
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact ⟨hX.arena _ _, rfl, rfl⟩

/-- The part of `moveClause` after the copy. -/
def mcTail (s1 : Solver) (p q : Nat) : Solver :=
  if s1.arena.reason (UInt32.ofNat q) then
    s1.updateLargeReasonFrom (s1.getForced (UInt32.ofNat q)) (UInt32.ofNat p) (UInt32.ofNat q) else s1

theorem moveClause_split (old : U32Vec) (s : Solver) (p q W : Nat) :
    moveClause old s p q W = mcTail { s with arena := copyClauseWords s.arena old (4 * p) (4 * q) (4 * W) } p q := rfl

/-- Moving one clause in both states. -/
theorem moveClause_couple {R : RenMap} {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref}
    {ref : Ref} {A B : Arena} {N2 : List Ref} (hC : MvCtx w start Q t N ref A N2) {sa sb : Solver} {q : Nat}
    {pairs : List (Ref × Ref)} (hI : MvI w t ref N2 sa q pairs) {o : Ref} (ho : o ∈ N2)
    (hq : q + wardsOfClause (t.arena.size o).toNat ≤ t.arena.sizeWards) (hrq : ref.toNat ≤ q)
    (hAB : ArenaRen R A B) (hX : RenX R sa sb) (hM : CMv R B ref sa.arena sb.arena pairs) :
    ((moveClause A.words sa o.toNat q (wardsOfClause (t.arena.size o).toNat)).notPorted = true ∧
      (moveClause B.words sb o.toNat q (wardsOfClause (t.arena.size o).toNat)).notPorted = true) ∨
    (RenX R (moveClause A.words sa o.toNat q (wardsOfClause (t.arena.size o).toNat))
        (moveClause B.words sb o.toNat q (wardsOfClause (t.arena.size o).toNat)) ∧
      CMv R B ref (moveClause A.words sa o.toNat q (wardsOfClause (t.arena.size o).toNat)).arena
        (moveClause B.words sb o.toNat q (wardsOfClause (t.arena.size o).toNat)).arena
        (pairs ++ [(UInt32.ofNat q, o)])) := by
  have hp := hC.pre
  have hO := hC.out
  have hm4 := hO.lay.mult4
  have hbd := hO.lay.bound
  obtain ⟨hro, hoe, _⟩ := hC.n2.mem_bounds o ho
  have hoN := hC.sub o ho
  have hsh : t.arena.shrunken o = false := hO.shr o hoN
  have hext : t.arena.ext o = (t.arena.size o).toNat := ext_of_not_shrunken _ _ hsh
  rw [hext] at hoe
  generalize hW : wardsOfClause (t.arena.size o).toNat = W at hq hoe ⊢
  have hWp : 1 ≤ W := by rw [← hW]; exact wardsOfClause_pos _
  have hfit : 3 + (t.arena.size o).toNat ≤ 4 * W := by rw [← hW]; exact wardsOfClause_fits _
  have hoC : o ∈ t.arena.chain 0 t.arena.sizeWards := by
    obtain ⟨P, _, _, hRt, _⟩ := hO.chain
    show o ∈ t.refsL; rw [hRt]; exact List.mem_append_right _ hoN
  have hoA : o ∈ A.chain 0 A.sizeWards := by rw [hC.same.chain]; exact hoC
  obtain ⟨b0, b1, b2, b3⟩ := hAB.cl o hoA
  have hAsz : A.size o = t.arena.size o := hC.same.size o hoC
  have hqlt : q + W < 2 ^ 32 := by omega
  have hqr : (UInt32.ofNat q).toNat = q := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hor : UInt32.ofNat o.toNat = o := UInt32.ofNat_toNat
  have hwsz : sa.arena.words.size = 4 * t.arena.sizeWards := by rw [hI.wsize, hm4]
  have hwszb : sb.arena.words.size = 4 * t.arena.sizeWards := by rw [hM.wsize, hwsz]
  have hvt : sa.vars = t.vars := by have := congrArg Solver.vars hI.frame; exact this
  have hvars : t.vars = w.vars := by have := congrArg Solver.vars hO.frame; exact this
  have hlay := hI.lay
  rw [moveClause_split, moveClause_split]
  obtain ⟨c1, c2⟩ := copyClauseWords_spec sa.arena A.words (4 * o.toNat) (4 * q) (4 * W)
  obtain ⟨d1, d2⟩ := copyClauseWords_spec sb.arena B.words (4 * o.toNat) (4 * q) (4 * W)
  generalize copyClauseWords sa.arena A.words (4 * o.toNat) (4 * q) (4 * W) = Ba at c1 c2 ⊢
  generalize copyClauseWords sb.arena B.words (4 * o.toNat) (4 * q) (4 * W) = Bb at d1 d2 ⊢
  have hcA : ∀ k < 4 * W, Ba.words.get! (4 * (UInt32.ofNat q).toNat + k) = A.words.get! (4 * o.toNat + k) := by
    intro k hk; rw [c2, hqr, ite_eq_left ⟨by omega, by omega, by omega⟩]; congr 1; omega
  have hcB : ∀ k < 4 * W, Bb.words.get! (4 * (UInt32.ofNat q).toNat + k) = B.words.get! (4 * o.toNat + k) := by
    intro k hk; rw [d2, hqr, ite_eq_left ⟨by omega, by omega, by omega⟩]; congr 1; omega
  have hoA' : ∀ j, j < 4 * q → Ba.words.get! j = sa.arena.words.get! j := by
    intro j hj; rw [c2, ite_eq_right (by omega)]
  have hoB' : ∀ j, j < 4 * q → Bb.words.get! j = sb.arena.words.get! j := by
    intro j hj; rw [d2, ite_eq_right (by omega)]
  obtain ⟨v0, v1, v2, v3⟩ := copied_view (a := Ba) (b := A) (x := UInt32.ofNat q) (y := o) (W := W)
    (by rw [hAsz]; exact hfit) hcA
  obtain ⟨u0, u1, u2, u3⟩ := copied_view (a := Bb) (b := B) (x := UInt32.ofNat q) (y := o) (W := W)
    (by rw [b2, hAsz]; exact hfit) hcB
  have k0 : Bb.word0 (UInt32.ofNat q) = Ba.word0 (UInt32.ofNat q) := by rw [u0, v0, b0]
  have k1 : Bb.searched (UInt32.ofNat q) = Ba.searched (UInt32.ofNat q) := by rw [u1, v1, b1]
  have k2 : Bb.size (UInt32.ofNat q) = Ba.size (UInt32.ofNat q) := by rw [u2, v2, b2]
  have k3 : ∀ i < (Ba.size (UInt32.ofNat q)).toNat,
      Bb.lit (UInt32.ofNat q) i = R.rL (Ba.lit (UInt32.ofNat q) i) ∧ R.KA (Ba.lit (UInt32.ofNat q) i) := by
    intro i hi
    rw [v2] at hi
    rw [lit_of_litsL u3 i (by rw [u2, b2]; exact hi), lit_of_litsL v3 i (by rw [v2]; exact hi)]
    exact ⟨b3 i hi, hAB.kept o hoA i hi⟩
  have hr : Bb.reason (UInt32.ofNat q) = Ba.reason (UInt32.ofNat q) := by unfold Arena.reason Arena.flag; rw [k0]
  have h4q : 4 * (UInt32.ofNat q).toNat < Ba.words.size := by rw [c1, hwsz, hqr]; omega
  have h4qb : 4 * (UInt32.ofNat q).toNat < Bb.words.size := by rw [d1, hwszb, hqr]; omega
  have hsz' : Bb.words.size = Ba.words.size := by rw [c1, d1, hM.wsize]
  have hX1 : RenX R { sa with arena := Ba } { sb with arena := Bb } := hX.arena Ba Bb
  generalize hs1 : ({ sa with arena := Ba } : Solver) = s1 at hX1 ⊢
  generalize hs2 : ({ sb with arena := Bb } : Solver) = s2 at hX1 ⊢
  have s1a : s1.arena = Ba := by rw [← hs1]
  have s2a : s2.arena = Bb := by rw [← hs2]
  have s1asg : s1.asg = sa.asg := by rw [← hs1]
  have s1v : s1.vars = sa.vars := by rw [← hs1]
  unfold mcTail
  rw [hor, s1a, s2a, hr]
  by_cases hrA : Ba.reason (UInt32.ofNat q) = true
  · rw [ite_eq_left hrA, ite_eq_left hrA]
    have gf := getForcedLoop_couple hX1 (UInt32.ofNat q) (UInt32.ofNat q) (Ba.size (UInt32.ofNat q)).toNat
      (fun k hk => by rw [s1a, s2a]; exact k3 k hk) 0
    unfold getForced
    rw [s1a, s2a, k2]
    rcases gf with g1 | ⟨k, hk, g1, g2⟩
    · left
      rw [g1.1, g1.2]; unfold updateLargeReasonFrom
      rw [ite_eq_right (by simp [reasonMoves]), ite_eq_right (by simp [reasonMoves])]; exact ⟨rfl, rfl⟩
    rw [g1, g2, s1a]
    have hK := (k3 k hk).2
    unfold updateLargeReasonFrom
    rw [reasonMoves_couple hX1 hK]
    by_cases hm : s1.reasonMoves (Ba.lit (UInt32.ofNat q) k) o = true
    · rw [ite_eq_left hm, ite_eq_left hm]
      right
      have hm' := hm
      unfold reasonMoves at hm'
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hm'
      have hbin : (s1.asg.aBits.get! (IDX (Ba.lit (UInt32.ofNat q) k)).toNat &&& ABits.binary != 0) = false :=
        hm'.1.2
      have hsz : (IDX (Ba.lit (UInt32.ofNat q) k)).toNat < s1.asg.aReason.size := by
        have := UInt32.lt_iff_toNat_lt.mp hm'.1.1.2
        rw [s1v, hvt, hvars] at this
        rw [s1asg, hI.rsz, hO.rsz.1]; have := hp.rsize.1; omega
      obtain ⟨r1, r2, r3⟩ := updateLargeReason_couple hX1 hK hbin hsz (UInt32.ofNat q)
      refine ⟨r1, ?_⟩
      rw [r2, r3, s1a, s2a]
      obtain ⟨x1, x2, x3⟩ := setReason_reads Ba (UInt32.ofNat q) h4q
      obtain ⟨y1, y2, y3⟩ := setReason_reads Bb (UInt32.ofNat q) h4qb
      have hs2 : (Ba.setReason (UInt32.ofNat q) false).size (UInt32.ofNat q) = Ba.size (UInt32.ofNat q) := by
        unfold Arena.size Arena.base; exact x2 _ (by omega)
      refine hM.step hlay hrq (by rw [x1, y1, hsz'])
        (fun j hj => by rw [x2 j (by rw [hqr]; omega)]; exact hoA' j hj)
        (fun j hj => by rw [y2 j (by rw [hqr]; omega)]; exact hoB' j hj) ?_ ?_ ?_ ?_
      · rw [x3, y3, k0]
      · show (Bb.setReason (UInt32.ofNat q) false).words.get! (4 * (UInt32.ofNat q).toNat + 1) =
          (Ba.setReason (UInt32.ofNat q) false).words.get! (4 * (UInt32.ofNat q).toNat + 1)
        rw [x2 _ (by omega), y2 _ (by omega)]; exact k1
      · show (Bb.setReason (UInt32.ofNat q) false).words.get! (4 * (UInt32.ofNat q).toNat + 2) =
          (Ba.setReason (UInt32.ofNat q) false).words.get! (4 * (UInt32.ofNat q).toNat + 2)
        rw [x2 _ (by omega), y2 _ (by omega)]; exact k2
      · intro i hi
        rw [hs2] at hi
        show (Bb.setReason (UInt32.ofNat q) false).words.get! (4 * (UInt32.ofNat q).toNat + 3 + i) =
          R.rL ((Ba.setReason (UInt32.ofNat q) false).words.get! (4 * (UInt32.ofNat q).toNat + 3 + i))
        rw [x2 _ (by omega), y2 _ (by omega)]; exact (k3 i hi).1
    · rw [ite_eq_right hm, ite_eq_right hm]; left; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hrA, ite_eq_right hrA]
    right
    rw [s1a, s2a]
    exact ⟨hX1, hM.step hlay hrq hsz' hoA' hoB' k0 k1 k2 (fun i hi => (k3 i hi).1)⟩


/-! ### The move loops -/

theorem MvCtx.memA {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref} {ref : Ref} {A : Arena}
    {N2 : List Ref} (hC : MvCtx w start Q t N ref A N2) {x : Ref} (hx : x ∈ N2) : x ∈ A.chain 0 A.sizeWards := by
  rw [hC.same.chain]
  obtain ⟨P, _, _, hRt, _⟩ := hC.out.chain
  show x ∈ t.refsL; rw [hRt]; exact List.mem_append_right _ (hC.sub x hx)

theorem moveRed_couple {R : RenMap} {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref}
    {ref : Ref} {A B : Arena} {N2 : List Ref} (hC : MvCtx w start Q t N ref A N2) (hAB : ArenaRen R A B) :
    ∀ (L : List Ref) (s sb : Solver) (first : Option Ref) (q : Nat) (pairs : List (Ref × Ref)),
    (∀ x ∈ L, x ∈ N2) → MvI w t ref N2 s q pairs → q + wsum t.arena L = t.arena.sizeWards → ref.toNat ≤ q →
    RenX R s sb → CMv R B ref s.arena sb.arena pairs →
    ((moveRedLoop A.words s first q (L.map UInt32.toNat)).1.notPorted = true ∧
      (moveRedLoop B.words sb first q (L.map UInt32.toNat)).1.notPorted = true) ∨
    ∃ pairs', MvI w t ref N2 (moveRedLoop A.words s first q (L.map UInt32.toNat)).1 t.arena.sizeWards pairs' ∧
      pairs'.map Prod.snd = pairs.map Prod.snd ++ L ∧
      (moveRedLoop B.words sb first q (L.map UInt32.toNat)).2 = (moveRedLoop A.words s first q (L.map UInt32.toNat)).2 ∧
      RenX R (moveRedLoop A.words s first q (L.map UInt32.toNat)).1 (moveRedLoop B.words sb first q (L.map UInt32.toNat)).1 ∧
      CMv R B ref (moveRedLoop A.words s first q (L.map UInt32.toNat)).1.arena
        (moveRedLoop B.words sb first q (L.map UInt32.toNat)).1.arena pairs' := by
  intro L
  induction L with
  | nil =>
    intro s sb first q pairs _ hI hq _ hX hM
    simp only [wsum_nil, Nat.add_zero] at hq
    subst hq
    right; exact ⟨pairs, hI, by simp, rfl, hX, hM⟩
  | cons x L ih =>
    intro s sb first q pairs hR hI hq hrq hX hM
    have hx := hR x (by simp)
    obtain ⟨e1, _, e3⟩ := hC.size_eq hx
    have f1 : B.words.get! (4 * x.toNat + 2) = t.arena.size x := by rw [← e1]; exact (hAB.cl x (hC.memA hx)).2.2.1
    rw [wsum_cons, e3] at hq
    simp only [List.map_cons]
    rw [moveRedLoop.eq_2, moveRedLoop.eq_2]
    rw [e1, f1]
    rcases moveClause_couple hC hI hx (by omega) hrq hAB hX hM with h' | ⟨hX', hM'⟩
    · left; exact ⟨moveRedLoop_np _ _ _ _ _ h'.1, moveRedLoop_np _ _ _ _ _ h'.2⟩
    rcases move_step hC hI hx (by omega) hrq with h | h
    · left; exact ⟨moveRedLoop_np _ _ _ _ _ h, moveRedLoop_np _ _ _ _ _ (by rw [hX'.np_eq]; exact h)⟩
    rcases ih _ _ _ _ _ (fun y hy => hR y (by simp [hy])) h (by omega) (by omega) hX' hM' with
      h'' | ⟨pairs', g1, g2, g3, g4, g5⟩
    · exact Or.inl h''
    · right; exact ⟨pairs', g1, by rw [g2]; simp, g3, g4, g5⟩

theorem moveIrr_couple {R : RenMap} {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref}
    {ref : Ref} {A B : Arena} {N2 : List Ref} (hC : MvCtx w start Q t N ref A N2) (hAB : ArenaRen R A B) :
    ∀ (fuel : Nat) (s sb : Solver) (li : Option Ref) (reds : Array Nat) (r : Ref) (q : Nat) (D rest : List Ref)
      (pairs : List (Ref × Ref)),
    N2 = D ++ rest → LayoutTo t.arena r t.arena.sizeWards rest → rest.length ≤ fuel →
    MvI w t ref N2 s q pairs → pairs.map Prod.snd = D.filter (fun x => !t.arena.redundant x) →
    reds.toList = (D.filter (fun x => t.arena.redundant x)).map UInt32.toNat →
    q + wsum t.arena (D.filter (fun x => t.arena.redundant x)) = r.toNat → ref.toNat ≤ q →
    RenX R s sb → CMv R B ref s.arena sb.arena pairs →
    ((moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).1.notPorted = true ∧
      (moveIrrLoopF B.words A.sizeWards sb li reds r.toNat q fuel).1.notPorted = true) ∨
    ∃ pairs', MvI w t ref N2 (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).1
        (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).2.2.2 pairs' ∧
      pairs'.map Prod.snd = N2.filter (fun x => !t.arena.redundant x) ∧
      (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).2.2.1.toList =
        (N2.filter (fun x => t.arena.redundant x)).map UInt32.toNat ∧
      (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).2.2.2 +
        wsum t.arena (N2.filter (fun x => t.arena.redundant x)) = t.arena.sizeWards ∧
      ref.toNat ≤ (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).2.2.2 ∧
      (moveIrrLoopF B.words A.sizeWards sb li reds r.toNat q fuel).2 =
        (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).2 ∧
      RenX R (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).1
        (moveIrrLoopF B.words A.sizeWards sb li reds r.toNat q fuel).1 ∧
      CMv R B ref (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).1.arena
        (moveIrrLoopF B.words A.sizeWards sb li reds r.toNat q fuel).1.arena pairs' := by
  have hAsw : A.sizeWards = t.arena.sizeWards := by unfold sizeWards; rw [hC.same.wsize]
  intro fuel
  induction fuel with
  | zero =>
    intro s sb li reds r q D rest pairs hN hL hf hI hpr hreds hq hrq hX hM
    rw [moveIrrLoopF.eq_1, moveIrrLoopF.eq_1]
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [List.append_nil] at hN
    subst hN
    have hr : r.toNat = t.arena.sizeWards := hL
    right; exact ⟨pairs, hI, hpr, hreds, by rw [hq, hr], hrq, rfl, hX, hM⟩
  | succ n ih =>
    intro s sb li reds r q D rest pairs hN hL hf hI hpr hreds hq hrq hX hM
    rw [moveIrrLoopF.eq_2, moveIrrLoopF.eq_2]
    cases rest with
    | nil =>
      have hr : r.toNat = t.arena.sizeWards := hL
      have hge : r.toNat ≥ A.sizeWards := by rw [hAsw]; omega
      rw [ite_eq_left hge, ite_eq_left hge]
      simp only [List.append_nil] at hN
      subst hN
      right; exact ⟨pairs, hI, hpr, hreds, by rw [hq, hr], hrq, rfl, hX, hM⟩
    | cons o rest' =>
      obtain ⟨rfl, hlt, _, hnext, hrest⟩ := hL
      have hge : ¬ o.toNat ≥ A.sizeWards := by rw [hAsw]; omega
      rw [ite_eq_right hge, ite_eq_right hge]
      dsimp only
      have ho : o ∈ N2 := by rw [hN]; simp
      obtain ⟨e1, e2, e3⟩ := hC.size_eq ho
      obtain ⟨b0, _, b2, _⟩ := hAB.cl o (hC.memA ho)
      have f1 : B.words.get! (4 * o.toNat + 2) = t.arena.size o := by rw [← e1]; exact b2
      have f2 : ((B.words.get! (4 * o.toNat) &&& ClauseHeader.redundantBit) != 0) = t.arena.redundant o := by
        rw [← e2]; exact congrArg (fun x => (x &&& ClauseHeader.redundantBit) != 0) b0
      rw [e1, e2, f1, f2]
      rw [e3] at hnext
      have hN' : N2 = (D ++ [o]) ++ rest' := by rw [hN]; simp
      have hle := hrest.le
      by_cases hred : t.arena.redundant o = true
      · rw [ite_eq_left hred, ite_eq_left hred]
        have hq' : q + wsum t.arena ((D ++ [o]).filter (fun x => t.arena.redundant x)) =
            (t.arena.nextClause o).toNat := by
          rw [List.filter_append, wsum_append, List.filter_cons, ite_eq_left hred, List.filter_nil, wsum_cons,
            wsum_nil, e3, hnext]; omega
        rw [show o.toNat + wardsOfClause (t.arena.size o).toNat = (t.arena.nextClause o).toNat by rw [hnext]]
        exact ih _ _ _ _ _ _ _ _ _ hN' hrest (by simp at hf; omega) hI
          (by rw [hpr, List.filter_append, List.filter_cons, ite_eq_right (by simp [hred]), List.filter_nil,
            List.append_nil])
          (by rw [Array.toList_push, hreds, List.filter_append, List.filter_cons, ite_eq_left hred, List.filter_nil]; simp)
          hq' hrq hX hM
      · rw [ite_eq_right hred, ite_eq_right hred]
        have hred' : t.arena.redundant o = false := by simpa using hred
        have hfq : wsum t.arena (D.filter (fun x => t.arena.redundant x)) ≤ wsum t.arena D := by
          exact wsum_filter_le _ _ _
        rcases moveClause_couple hC hI ho (by omega) hrq hAB hX hM with h' | ⟨hX', hM'⟩
        · left; exact ⟨moveIrrLoop_np _ _ _ _ _ _ _ _ h'.1, moveIrrLoop_np _ _ _ _ _ _ _ _ h'.2⟩
        rcases move_step hC hI ho (by omega) hrq with h | h
        · left; exact ⟨moveIrrLoop_np _ _ _ _ _ _ _ _ h, moveIrrLoop_np _ _ _ _ _ _ _ _ (by rw [hX'.np_eq]; exact h)⟩
        rw [show o.toNat + wardsOfClause (t.arena.size o).toNat = (t.arena.nextClause o).toNat by rw [hnext]]
        exact ih _ _ _ _ _ _ _ _ _ hN' hrest (by simp at hf; omega) h
          (by rw [List.map_append, hpr, List.filter_append, List.filter_cons, ite_eq_left (by simp [hred']),
            List.filter_nil]; rfl)
          (by rw [hreds, List.filter_append, List.filter_cons, ite_eq_right (by simp [hred']), List.filter_nil,
            List.append_nil])
          (by rw [List.filter_append, List.filter_cons, ite_eq_right (by simp [hred']), List.filter_nil,
            List.append_nil, hnext]; omega) (by omega) hX' hM'

/-! ### The whole move -/

theorem LayoutTo_zero {a : Arena} {r : Ref} {P : List Ref} (h : LayoutTo a r r.toNat P) : P = [] := by
  cases P with
  | nil => rfl
  | cons x xs => exfalso; obtain ⟨_, h2, _⟩ := h; omega

/-- The arenas after the move are renamed. -/
theorem cmv_arenaRen {R : RenMap} {w : Solver} {Q : List Ref} {t : Solver} {N : List Ref} {ref : Ref}
    {A B : Arena} {N1 N2 : List Ref} (hC : MvCtx w 0 Q t N ref A N2) (hN : N = N1 ++ N2)
    (h1 : LayoutTo t.arena 0 ref.toNat N1) {g : Solver} {pairs : List (Ref × Ref)}
    (hI : MvI w t ref N2 g t.arena.sizeWards pairs) (hperm : (pairs.map Prod.snd).Perm N2)
    (hAB : ArenaRen R A B) {Eb : Arena} (hM : CMv R B ref g.arena Eb pairs) : ArenaRen R g.arena Eb := by
  have hO' := mvI_swOut hC hN h1 hI hperm rfl rfl rfl rfl
  obtain ⟨P, _, _, hch, hP⟩ := hO'.chain
  rw [LayoutTo_zero hP, List.nil_append] at hch
  obtain ⟨Pt, _, _, hcht, hPt⟩ := hC.out.chain
  rw [LayoutTo_zero hPt, List.nil_append] at hcht
  have hchg : g.arena.chain 0 g.arena.sizeWards = N1 ++ pairs.map Prod.fst := hch
  have htc : t.arena.chain 0 t.arena.sizeWards = N1 ++ N2 := by rw [← hN]; exact hcht
  have hAc : A.chain 0 A.sizeWards = N1 ++ N2 := by rw [hC.same.chain, htc]
  have hall : ∀ x ∈ g.arena.chain 0 g.arena.sizeWards, Eb.word0 x = g.arena.word0 x ∧
      Eb.searched x = g.arena.searched x ∧ Eb.size x = g.arena.size x ∧
      ∀ i < (g.arena.size x).toNat, Eb.lit x i = R.rL (g.arena.lit x i) ∧ R.KA (g.arena.lit x i) := by
    intro x hx
    rw [hchg] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨_, b2, _⟩ := h1.mem_bounds x hx
      have hw := wardsOfClause_mono (size_le_ext t.arena x)
      have hf := wardsOfClause_fits (t.arena.size x).toNat
      have hxt : x ∈ t.arena.chain 0 t.arena.sizeWards := by rw [htc]; exact List.mem_append_left _ hx
      have hxA : x ∈ A.chain 0 A.sizeWards := by rw [hAc]; exact List.mem_append_left _ hx
      have hAs : A.size x = t.arena.size x := hC.same.size x hxt
      obtain ⟨c0, c1, c2, c3⟩ := hAB.cl x hxA
      have r : ∀ j, j < 4 * x.toNat + 3 + (t.arena.size x).toNat →
          g.arena.words.get! j = A.words.get! j ∧ Eb.words.get! j = B.words.get! j := fun j hj =>
        ⟨by rw [hI.lo j (Nat.zero_le _) (by omega), hC.lo j (Nat.zero_le _) (by omega)], hM.lo j (by omega)⟩
      have e0 := r (4 * x.toNat) (by omega)
      have e1 := r (4 * x.toNat + 1) (by omega)
      have e2 := r (4 * x.toNat + 2) (by omega)
      have hsg : g.arena.size x = A.size x := e2.1
      refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
      · show Eb.words.get! (4 * x.toNat) = g.arena.words.get! (4 * x.toNat); rw [e0.1, e0.2]; exact c0
      · show Eb.words.get! (4 * x.toNat + 1) = g.arena.words.get! (4 * x.toNat + 1); rw [e1.1, e1.2]; exact c1
      · show Eb.words.get! (4 * x.toNat + 2) = g.arena.words.get! (4 * x.toNat + 2); rw [e2.1, e2.2]; exact c2
      · rw [hsg] at hi
        have ei := r (4 * x.toNat + 3 + i) (by rw [← hAs]; omega)
        refine ⟨?_, ?_⟩
        · show Eb.words.get! (4 * x.toNat + 3 + i) = R.rL (g.arena.words.get! (4 * x.toNat + 3 + i))
          rw [ei.1, ei.2]; exact c3 i hi
        · show R.KA (g.arena.words.get! (4 * x.toNat + 3 + i)); rw [ei.1]; exact hAB.kept x hxA i hi
    · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨d0, d1, d2, d3⟩ := hM.cl pr hpr
      obtain ⟨c0, _, c2, _, c4, _⟩ := hI.cl pr hpr
      have hxt : pr.2 ∈ t.arena.chain 0 t.arena.sizeWards := by rw [htc]; exact List.mem_append_right _ c0
      have hxA : pr.2 ∈ A.chain 0 A.sizeWards := by rw [hAc]; exact List.mem_append_right _ c0
      have hl : g.arena.litsL pr.1 = A.litsL pr.2 := by rw [c4, hC.same.lits _ hxt]
      have hs : g.arena.size pr.1 = A.size pr.2 := by rw [c2, hC.same.size _ hxt]
      refine ⟨d0, d1, d2, fun i hi => ⟨d3 i hi, ?_⟩⟩
      rw [lit_of_litsL hl i hi]; exact hAB.kept _ hxA i (by rw [← hs]; exact hi)
  have hshg : ∀ x ∈ g.arena.chain 0 g.arena.sizeWards, g.arena.shrunken x = false := by
    intro x hx; rw [hchg] at hx; exact hO'.shr x hx
  have hsw : g.arena.sizeWards = Eb.sizeWards := by unfold sizeWards; rw [hM.wsize]
  have hEc : g.arena.chain 0 g.arena.sizeWards = Eb.chain 0 g.arena.sizeWards :=
    chain_congr' hsw _ 0 (fun x hx => ⟨(hall x hx).2.2.1.symm, hshg x hx, by
      unfold Arena.shrunken; rw [flag_eq_of_word0 (hall x hx).1]; exact hshg x hx⟩)
  exact ⟨hM.wsize, by rw [← hsw, ← hEc], fun x hx => ⟨(hall x hx).1, (hall x hx).2.1, (hall x hx).2.2.1,
    fun i hi => ((hall x hx).2.2.2 i hi).1⟩, fun x hx i hi => ((hall x hx).2.2.2 i hi).2⟩

theorem RenX.fin {R : RenMap} {a b : Solver} (h : RenX R a b) (x y : Ref) (z : Array Ref) :
    RenX R { a with firstReducible := x, lastIrredundant := y, lastLearned := z }
      { b with firstReducible := x, lastIrredundant := y, lastLearned := z } := by
  have hs : stripRen { b with firstReducible := x, lastIrredundant := y, lastLearned := z } =
      stripRen { a with firstReducible := x, lastIrredundant := y, lastLearned := z } := by
    show { stripRen b with firstReducible := x, lastIrredundant := y, lastLearned := z } =
      { stripRen a with firstReducible := x, lastIrredundant := y, lastLearned := z }
    rw [h.strip]
  exact ⟨hs, h.vars, h.val, h.lvl, h.atrail, h.bits, h.bitsF, h.reason, h.trail, h.trailK, h.asz, h.unassigned, h.unflushed,
    h.ent, h.entK, h.words, h.wsz, h.flags, h.fsize, h.fhi, h.vz, h.ahi, h.entA, h.fdec, h.tsz⟩

/-- `move_redundant_clauses_to_the_end` on renamed states (`start = 0`). -/
theorem move_ren {R : RenMap} {w : Solver} {Q : List Ref} {t u : Solver} {N : List Ref} {ref : Ref}
    (hp : SwPre w 0 Q) (hO : SwOut w 0 Q t N) (href : ref ∈ N) (hR : Ren R t u) :
    ((t.moveRedundantClausesToTheEnd ref).notPorted = true ∧ (u.moveRedundantClausesToTheEnd ref).notPorted = true) ∨
    Ren R (t.moveRedundantClausesToTheEnd ref) (u.moveRedundantClausesToTheEnd ref) := by
  obtain ⟨N1, L2, hN, h1, h2, hC, hI0, hch⟩ := move_setup hp hO href
  obtain ⟨Pt, _, _, hcht, hPt⟩ := hO.chain
  rw [LayoutTo_zero hPt, List.nil_append] at hcht
  have hshr : ∀ x ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.shrunken x = false := by
    intro x hx; exact hO.shr x (by rw [← hcht]; exact hx)
  have hch' : ∀ j < t.asg.trail.size, t.asg.aLevel.get! (IDX (t.asg.trail.get! j)).toNat ≠ 0 →
      t.isBinaryReason (IDX (t.asg.trail.get! j)) = false →
      t.reasonIdx (IDX (t.asg.trail.get! j)) ≠ DECISION_REASON → ¬ t.reasonIdx (IDX (t.asg.trail.get! j)) < ref →
      t.reasonIdx (IDX (t.asg.trail.get! j)) ∈ t.arena.chain 0 t.arena.sizeWards := by
    intro j hj e1 e2 e3 e4
    have hl : t.asg.trail.get! j ∈ t.trailL := U32Vec.get!_mem_view _ _ hj
    have e1' : (t.asg.aLevel.get! (IDX (t.asg.trail.get! j)).toNat).toNat ≠ 0 :=
      fun e => e1 (UInt32.toNat_inj.mp (by rw [e]; rfl))
    refine hch _ hl ⟨Nat.pos_of_ne_zero e1', e2, e3, ?_⟩
    show ref ≤ t.reasonIdx (IDX (t.asg.trail.get! j))
    rw [UInt32.lt_iff_toNat_lt] at e4; rw [UInt32.le_iff_toNat_le]; omega
  obtain ⟨m1, m2, m3, m4⟩ := markReasonLoop_couple (R := R) ref true t.asg.trail.size t hch' (Nat.le_refl _)
    hO.lay hshr _ t u 0 rfl rfl (Arena.Same.refl _) hR.toX hR.arena
  unfold moveRedundantClausesToTheEnd
  dsimp only
  rw [show t.markReasonClauses ref true = markReasonLoop ref true t.asg.trail.size t 0 from rfl,
    show u.markReasonClauses ref true = markReasonLoop ref true t.asg.trail.size u 0 by
      rw [← hR.toX.trail_size]; rfl]
  generalize markReasonLoop ref true t.asg.trail.size t 0 = ma at hC hI0 m1 m2 m3 m4 ⊢
  generalize markReasonLoop ref true t.asg.trail.size u 0 = mb at m1 m2 ⊢
  have hsw : ma.arena.sizeWards = t.arena.sizeWards := by unfold sizeWards; rw [hC.same.wsize]
  have hswb : mb.arena.sizeWards = ma.arena.sizeWards := by unfold sizeWards; rw [m2.wsize]
  have hli : mb.lastIrredundant = ma.lastIrredundant := by have := congrArg Solver.lastIrredundant m1.strip; exact this
  rw [hswb, hli]
  have hlen := h2.length_le
  have hM0 : CMv R mb.arena ref ma.arena mb.arena [] := ⟨m2.wsize, fun _ _ => rfl, fun _ h => by simp at h⟩
  have L1 := moveIrr_couple hC m2 ma.arena.sizeWards ma mb
    (if ma.lastIrredundant == INVALID_REF then none else some ma.lastIrredundant) #[] ref ref.toNat [] (ref :: L2) []
    (by simp) h2 (by rw [hsw]; omega) hI0 (by simp) (by simp) (by simp [wsum]) (Nat.le_refl _) m1 hM0
  rw [moveIrrLoop_eq ma.arena.words ma.arena.sizeWards ma
      (if ma.lastIrredundant == INVALID_REF then none else some ma.lastIrredundant) #[] ref.toNat ref.toNat
      ma.arena.sizeWards (by omega),
    moveIrrLoop_eq mb.arena.words ma.arena.sizeWards mb
      (if ma.lastIrredundant == INVALID_REF then none else some ma.lastIrredundant) #[] ref.toNat ref.toNat
      ma.arena.sizeWards (by omega)]
  generalize moveIrrLoopF ma.arena.words ma.arena.sizeWards ma
    (if ma.lastIrredundant == INVALID_REF then none else some ma.lastIrredundant) #[] ref.toNat ref.toNat
    ma.arena.sizeWards = R1 at L1 ⊢
  generalize moveIrrLoopF mb.arena.words ma.arena.sizeWards mb
    (if ma.lastIrredundant == INVALID_REF then none else some ma.lastIrredundant) #[] ref.toNat ref.toNat
    ma.arena.sizeWards = R1b at L1 ⊢
  obtain ⟨s1, li1, reds1, q1⟩ := R1
  obtain ⟨s1b, li1b, reds1b, q1b⟩ := R1b
  dsimp only at L1 ⊢
  rcases L1 with hnp | ⟨pairs1, hI1, hp1, hr1, hq1, hrq1, hout1, hX1, hM1⟩
  · left
    exact ⟨by rw [sweepFinal_np]; exact moveRedLoop_np _ _ _ _ _ hnp.1,
      by rw [sweepFinal_np]; exact moveRedLoop_np _ _ _ _ _ hnp.2⟩
  simp only [Prod.mk.injEq] at hout1
  obtain ⟨o1, o2, o3⟩ := hout1
  rw [o1, o2, o3]
  rw [hr1]
  have L2' := moveRed_couple hC m2 ((ref :: L2).filter (fun x => t.arena.redundant x)) s1 s1b none q1 pairs1
    (fun x hx => (List.mem_filter.mp hx).1) hI1 hq1 hrq1 hX1 hM1
  generalize moveRedLoop ma.arena.words s1 none q1
    (((ref :: L2).filter (fun x => t.arena.redundant x)).map UInt32.toNat) = R2 at L2' ⊢
  generalize moveRedLoop mb.arena.words s1b none q1
    (((ref :: L2).filter (fun x => t.arena.redundant x)).map UInt32.toNat) = R2b at L2' ⊢
  obtain ⟨s2, fr2, q2⟩ := R2
  obtain ⟨s2b, fr2b, q2b⟩ := R2b
  dsimp only at L2' ⊢
  rcases L2' with hnp | ⟨pairs2, hI2, hp2, hout2, hX2, hM2⟩
  · left
    exact ⟨by rw [sweepFinal_np]; exact hnp.1, by rw [sweepFinal_np]; exact hnp.2⟩
  simp only [Prod.mk.injEq] at hout2
  obtain ⟨o1, o2⟩ := hout2
  rw [o1, o2]
  right
  have hperm : (pairs2.map Prod.snd).Perm (ref :: L2) := by
    rw [hp2, hp1]; exact List.perm_append_comm.trans (List.filter_append_perm _ _)
  have hA := cmv_arenaRen hC hN h1 hI2 hperm m2 hM2
  rw [sweepFinal_eq, sweepFinal_eq]
  exact (hX2.fin (frVal (UInt32.ofNat q2) fr2) (liVal (UInt32.ofNat q2) li1)
    #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF]).toRen hA

end Solver
end LeanKissat
