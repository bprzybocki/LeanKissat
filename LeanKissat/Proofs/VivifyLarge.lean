import LeanKissat.Proofs.VivifyShrink

/-!
# The arena effect of `vivify_learn_large`

`vivify_learn_large` unwatches the candidate, writes the deduced clause over its first literals,
marks it shrunken with an `INVALID_LIT` terminator at the old end (so the arena extent is
unchanged), sets its size and its searched position and possibly promotes it. `vlPre_spec`: before
backtracking, the state differs from the starting state only in the arena, the watches, the flags
and the statistics, with the deduced clause in place of the candidate.
-/

namespace LeanKissat
namespace Solver
open Arena

/-! ### The steps of `vivify_learn_large` -/

def vlS2 (s : Solver) (c : Ref) (irr : Bool) : Solver := if irr then s.markRemovedLiterals (s.arena.lits c) else s

def vlS3 (s : Solver) (c : Ref) : Solver :=
  { s with arena := (List.range s.clause.size).foldl (fun a i => a.setLit c i (s.clause.get! i)) s.arena }

def vlS4 (s : Solver) (c : Ref) (irr : Bool) : Solver := if irr then s.markAddedLiterals (s.arena.lits c) else s

def vlS6 (s : Solver) (c : Ref) (newSize : Nat) : Solver := { s with arena := s.arena.setSize c (UInt32.ofNat newSize) }

def vlS7 (s : Solver) (c : Ref) (irr : Bool) (newSize : Nat) : Solver :=
  if !irr && s.arena.glue c ≥ UInt32.ofNat newSize then s.promoteClause c (UInt32.ofNat newSize - 1) else s

def vlS8 (s : Solver) (c : Ref) : Solver := { s with arena := s.arena.setSearched c 2 }

/-- Unwatching the candidate and marking its literals as removed. -/
def vlMR (s : Solver) (c : Ref) : Solver :=
  vlS2 (s.vivifyUnwatchClause c) c (!(s.vivifyUnwatchClause c).arena.redundant c)

/-- The end of shrinking the candidate in place: the terminator, the size, the promotion and the
  searched position. -/
def vlTail (s : Solver) (c : Ref) (irr : Bool) (oldSize newSize : Nat) : Solver :=
  vlS8 (vlS7 (vlS6 (lgS6 s c oldSize) c newSize) c irr newSize) c

/-- `vivify_learn_large` before backtracking and watching the candidate again. -/
def vlPre (s : Solver) (c : Ref) : Solver :=
  vlTail (vlS4 (vlS3 (vlMR s c) c) c (!(s.vivifyUnwatchClause c).arena.redundant c)) c
    (!(s.vivifyUnwatchClause c).arena.redundant c) ((s.vivifyUnwatchClause c).arena.size c).toNat (vlMR s c).clause.size

theorem learnLarge_eq (s : Solver) (c : Ref) (implied : Lit) :
    s.vivifyLearnLarge c implied =
      if implied == INVALID_LIT && UInt32.ofNat (vlMR s c).clause.size - 2 > (vlPre s c).level then
        { vlPre s c with notPorted := true }
      else (if implied == INVALID_LIT then
        (vlPre s c).backtrackWithoutUpdatingPhases (UInt32.ofNat (vlMR s c).clause.size - 2)
        else vlPre s c).vivifyWatchClause c := rfl

/-- The solver without arena, flags and statistics. -/
def stripAF (s : Solver) : Solver := { s with arena := default, flags := default, stats := default }

theorem stripAF_of_strip {x y : Solver} (h : strip y = strip x) : stripAF y = stripAF x :=
  congrArg (fun z : Solver => ({ z with arena := default } : Solver)) h

theorem eq_of_stripAF {x y : Solver} (h : stripAF y = stripAF x) :
    y = { x with arena := y.arena, flags := y.flags, stats := y.stats } := by
  have := congrArg (fun z : Solver => ({ z with arena := y.arena, flags := y.flags, stats := y.stats } : Solver)) h
  exact this

/-- Writing literals to the first slots of a clause. -/
theorem setLitFold_spec (a0 : Arena) (c : Ref) (f : Nat → Lit) (N : Nat) (hN : litPos c N ≤ a0.words.size) :
    ∀ n, n ≤ N →
    Diff a0 ((List.range n).foldl (fun a i => a.setLit c i (f i)) a0) c N ∧
    ((List.range n).foldl (fun a i => a.setLit c i (f i)) a0).word0 c = a0.word0 c ∧
    ((List.range n).foldl (fun a i => a.setLit c i (f i)) a0).size c = a0.size c ∧
    ((List.range n).foldl (fun a i => a.setLit c i (f i)) a0).searched c = a0.searched c ∧
    (∀ k, ((List.range n).foldl (fun a i => a.setLit c i (f i)) a0).lit c k = if k < n then f k else a0.lit c k) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨Diff.refl _ _ _, rfl, rfl, rfl, fun k => by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨d, w, sz, se, l⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (fun a i => a.setLit c i (f i)) a0 = a at d w sz se l
    have hp : litPos c n < a.words.size := by rw [d.size]; unfold litPos at *; omega
    refine ⟨d.trans (Diff.setLit a c N n (by omega) (f n)), by rw [word0_setLit, w], by rw [size_setLit, sz],
      by rw [searched_setLit, se], fun k => ?_⟩
    rw [lit_setLit _ _ _ _ _ hp, l k]
    by_cases e : k = n
    · subst e; simp
    · rw [ite_eq_right e]
      by_cases hk : k < n
      · rw [ite_eq_left hk, ite_eq_left (by omega)]
      · rw [ite_eq_right hk, ite_eq_right (by omega)]

/-- Unwatching the candidate removes its two watches. -/
theorem vivifyUnwatch_spec {u : Solver} (hW : u.WatchStruct) (hl : u.arena.Layout) {cand : Ref} (hc : u.LiveRef cand) :
    u.vivifyUnwatchClause cand = { u with watches := (u.vivifyUnwatchClause cand).watches } ∧
    (∀ l, (u.vivifyUnwatchClause cand).entries l = (u.entries l).filter (keepRef cand)) ∧
    (∀ l, WordsOK ((u.vivifyUnwatchClause cand).watchesOf l).data.toList) ∧
    (u.vivifyUnwatchClause cand).watches.size = u.watches.size := by
  obtain ⟨g1, g2, _, _, g5, g6, g7⟩ := hW.live cand hc
  have hr : cand.toNat < 2 ^ 31 := ref_lt_of_mem hl hc.1
  have hv0 : u.ValidLit (u.arena.lit cand 0) := g7 _ (lit_mem_litsL' _ _ 0 (by omega))
  have hv1 : u.ValidLit (u.arena.lit cand 1) := g7 _ (lit_mem_litsL' _ _ 1 (by omega))
  have hne : u.arena.lit cand 0 ≠ u.arena.lit cand 1 := nodup_lit01 g2 (by omega)
  have hfix : ∀ l, l ≠ u.arena.lit cand 0 → l ≠ u.arena.lit cand 1 →
      (u.entries l).filter (keepRef cand) = u.entries l := by
    intro l h0 h1
    apply List.filter_eq_self.mpr
    intro e he
    cases e with
    | bin _ => rfl
    | large b r =>
      simp only [keepRef, bne_iff_ne, ne_eq]
      intro hrc
      rw [hrc] at he
      obtain ⟨_, k2⟩ := hW.refOK l b cand he
      rcases (k2 hc.2).1 with e | e
      · exact h0 e
      · exact h1 e
  obtain ⟨U1, U1s⟩ := unwatchBlocking_spec hW hv0 hr g5
  refine ⟨rfl, ?_⟩
  unfold vivifyUnwatchClause
  dsimp only
  generalize hu1 : u.unwatchBlocking (u.arena.lit cand 0) cand = u1 at U1 U1s
  have hc1 : countRef cand (u1.entries (u.arena.lit cand 1)) = 1 := by
    rw [(U1 _).1, ite_eq_right (Ne.symm hne)]; exact g6
  obtain ⟨U2, U2s⟩ := unwatchBlocking_spec' (fun l => (U1 l).2) (by rw [U1s]; exact (validLit_toNat hW hv1).2.2) hr hc1
  refine ⟨fun l => ?_, fun l => (U2 l).2, by rw [U2s, U1s]⟩
  rw [(U2 l).1, (U1 l).1]
  by_cases e1 : l = u.arena.lit cand 1
  · rw [ite_eq_left e1, ite_eq_right (fun e => hne (e.symm.trans e1))]
  · rw [ite_eq_right e1]
    by_cases e0 : l = u.arena.lit cand 0
    · rw [ite_eq_left e0]
    · rw [ite_eq_right e0, hfix l e0 e1]

theorem vlS7_spec (t : Solver) (R : Ref) (irr : Bool) (m N : Nat) (hb0 : base R < t.arena.words.size) :
    Diff t.arena (vlS7 t R irr m).arena R N ∧ (vlS7 t R irr m).arena.size R = t.arena.size R ∧
    (vlS7 t R irr m).arena.searched R = t.arena.searched R ∧
    ((vlS7 t R irr m).arena.word0 R &&& grMask) = (t.arena.word0 R &&& grMask) ∧
    (vlS7 t R irr m).arena.shrunken R = t.arena.shrunken R ∧
    (∀ k, (vlS7 t R irr m).arena.lit R k = t.arena.lit R k) ∧ stripAF (vlS7 t R irr m) = stripAF t ∧
    (vlS7 t R irr m).flags = t.flags := by
  unfold vlS7 promoteClause
  split
  · split
    · exact ⟨Diff.refl _ _ _, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
    · refine ⟨Diff.setWord0 _ _ _ _, size_setWord0 _ _ _, searched_setWord0 _ _ _, ?_, ?_,
        fun k => lit_setWord0 _ _ _ _, rfl, rfl⟩
      · show (t.arena.setGlue R _).word0 R &&& grMask = _
        unfold Arena.setGlue; rw [word0_setWord0 _ _ _ hb0, gr_setGlue]
      · show (t.arena.setGlue R _).shrunken R = _
        unfold Arena.shrunken Arena.flag Arena.setGlue; rw [word0_setWord0 _ _ _ hb0, shrunken_setGlue]
  · exact ⟨Diff.refl _ _ _, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem lgS6_stripAF (t : Solver) (R : Ref) (n : Nat) : stripAF (lgS6 t R n) = stripAF t := by
  unfold lgS6 stripAF; split
  · rfl
  · rfl

theorem lgS6_flags' (t : Solver) (R : Ref) (n : Nat) : (lgS6 t R n).flags = t.flags := by
  unfold lgS6; split
  · rfl
  · rfl

/-- The end of shrinking the candidate in place: given the literals written to the first `m`
  positions of the unwatched candidate, the state differs from `u` only in the arena, the watches,
  the flags and the statistics. -/
theorem vlTail_spec {Φ : (Nat → Bool) → Prop} {u : Solver} (hs : SInv Φ u) {cand : Ref} (hc : u.LiveRef cand)
    {s4 : Solver} (irr : Bool) {m : Nat} (f : Nat → Lit) (hlt : m < (u.arena.size cand).toNat)
    (hstr4 : stripAF s4 = stripAF (u.vivifyUnwatchClause cand))
    (hfl : actF s4.flags = actF u.flags) (hfx : fxS s4.flags = fxS u.flags)
    (d3 : Diff u.arena s4.arena cand (u.arena.size cand).toNat) (w3 : s4.arena.word0 cand = u.arena.word0 cand)
    (l3 : ∀ k, s4.arena.lit cand k = if k < m then f k else u.arena.lit cand k)
    {P : Solver} (hP : vlTail s4 cand irr (u.arena.size cand).toNat m = P) :
    P = { u with arena := P.arena, watches := P.watches, flags := P.flags, stats := P.stats } ∧
    (∀ l, ({ u with watches := P.watches } : Solver).entries l = (u.entries l).filter (keepRef cand)) ∧
    (∀ l, WordsOK (({ u with watches := P.watches } : Solver).watchesOf l).data.toList) ∧
    P.watches.size = u.watches.size ∧ actF P.flags = actF u.flags ∧ fxS P.flags = fxS u.flags ∧
    P.arena.Layout ∧ P.arena.chain 0 P.arena.sizeWards = u.arena.chain 0 u.arena.sizeWards ∧
    (∀ x ∈ u.refsL, x ≠ cand → P.arena.word0 x = u.arena.word0 x ∧ P.arena.size x = u.arena.size x ∧
      P.arena.litsL x = u.arena.litsL x ∧ P.arena.searched x = u.arena.searched x) ∧
    P.arena.garbage cand = u.arena.garbage cand ∧ P.arena.redundant cand = u.arena.redundant cand ∧
    P.arena.litsL cand = (List.range m).map f ∧ P.arena.searched cand = 2 := by
  have hW := hs.ws
  have hl := hs.layout
  have hR : cand ∈ u.arena.chain 0 u.arena.sizeWards := hc.1
  obtain ⟨g1, _, _, _, _, _, g7⟩ := hW.live cand hc
  obtain ⟨U0, U1, U2, U3⟩ := vivifyUnwatch_spec hW hl hc
  have hvalid : ∀ k, k < (u.arena.size cand).toNat → u.arena.lit cand k ≠ INVALID_LIT := by
    intro k hk e
    have hv := g7 _ (lit_mem_litsL' _ _ k hk)
    rw [e] at hv; unfold ValidLit at hv; rw [IDX_toNat] at hv
    have := hW.varsBound; simp [INVALID_LIT] at hv; omega
  have hbnd := hl.mem_bounds hR
  have hfit := fits_ext' u.arena cand
  have hsle := size_le_ext u.arena cand
  have hws := hl.mult4
  have hpos : litPos cand (u.arena.ext cand) ≤ u.arena.words.size := by unfold litPos base; omega
  have hb2 : base cand + 2 < u.arena.words.size := by unfold litPos base at *; omega
  unfold vlTail at hP
  -- step 5: the terminator
  have hsz4 : s4.arena.words.size = u.arena.words.size := d3.size
  have hsh4 : s4.arena.shrunken cand = u.arena.shrunken cand := by unfold Arena.shrunken Arena.flag; rw [w3]
  obtain ⟨d5, sz5, se5, sh5, gr5, l5, i5, k5, -⟩ := lgS6_spec s4 cand (u.arena.size cand).toNat (by omega)
    (by rw [hsz4]; unfold litPos base at *; omega) (by rw [hsz4]; unfold litPos at *; omega)
  rw [hsh4] at i5 k5
  have e5s := lgS6_stripAF s4 cand (u.arena.size cand).toNat
  have e5f := lgS6_flags' s4 cand (u.arena.size cand).toNat
  generalize lgS6 s4 cand (u.arena.size cand).toNat = s5 at hP d5 sz5 se5 sh5 gr5 l5 i5 k5 e5s e5f
  -- step 6: the size
  have hsz5 : s5.arena.words.size = u.arena.words.size := by rw [d5.size, hsz4]
  have e6a : (vlS6 s5 cand m).arena = s5.arena.setSize cand (UInt32.ofNat m) := rfl
  have e6s : stripAF (vlS6 s5 cand m) = stripAF s5 := rfl
  have e6f : (vlS6 s5 cand m).flags = s5.flags := rfl
  generalize vlS6 s5 cand m = s6 at hP e6a e6s e6f
  have d6 : Diff s5.arena s6.arena cand (u.arena.size cand).toNat := by rw [e6a]; exact Diff.setSize _ _ _ _
  have sz6 : (s6.arena.size cand).toNat = m := by
    rw [e6a, size_setSize _ _ _ (by rw [hsz5]; exact hb2)]
    have := UInt32.toNat_lt (u.arena.size cand)
    exact UInt32.toNat_ofNat_of_lt (show m < 2 ^ 32 by omega)
  have se6 : s6.arena.searched cand = s5.arena.searched cand := by rw [e6a, searched_setSize]
  have w6 : s6.arena.word0 cand = s5.arena.word0 cand := by rw [e6a, word0_setSize]
  have l6 : ∀ k, s6.arena.lit cand k = s5.arena.lit cand k := fun k => by rw [e6a, lit_setSize]
  -- step 7: the promotion
  have hsz6 : s6.arena.words.size = u.arena.words.size := by rw [d6.size, hsz5]
  obtain ⟨d7, sz7, se7, gr7, sh7, l7, e7s, e7f⟩ := vlS7_spec s6 cand irr m (u.arena.size cand).toNat
    (by rw [hsz6]; unfold litPos base at *; omega)
  generalize vlS7 s6 cand irr m = s7 at hP d7 sz7 se7 gr7 sh7 l7 e7s e7f
  -- step 8: the searched position
  subst hP
  have hsz7 : s7.arena.words.size = u.arena.words.size := by rw [d7.size, hsz6]
  have e8a : (vlS8 s7 cand).arena = s7.arena.setSearched cand 2 := rfl
  have e8s : stripAF (vlS8 s7 cand) = stripAF s7 := by unfold vlS8 stripAF; rfl
  have e8f : (vlS8 s7 cand).flags = s7.flags := rfl
  generalize vlS8 s7 cand = P at e8a e8s e8f ⊢
  -- the other fields
  have hstr : stripAF P = stripAF (u.vivifyUnwatchClause cand) :=
    e8s.trans (e7s.trans (e6s.trans (e5s.trans hstr4)))
  have hPw : P.watches = (u.vivifyUnwatchClause cand).watches := by
    have := congrArg Solver.watches hstr; exact this
  have hPf : actF P.flags = actF u.flags ∧ fxS P.flags = fxS u.flags := by
    rw [e8f, e7f, e6f, e5f]; exact ⟨hfl, hfx⟩
  -- the arena
  have d8 : Diff s7.arena P.arena cand (u.arena.size cand).toNat := by rw [e8a]; exact Diff.setSearched _ _ _ _
  have dtot : Diff u.arena P.arena cand (u.arena.size cand).toNat := d3.trans (d5.trans (d6.trans (d7.trans d8)))
  have hszP : P.arena.words.size = u.arena.words.size := dtot.size
  have szP : (P.arena.size cand).toNat = m := by rw [e8a, size_setSearched, sz7]; exact sz6
  have seP : P.arena.searched cand = 2 := by
    rw [e8a, searched_setSearched _ _ _ (by rw [hsz7]; unfold base at *; omega)]
  have wP : P.arena.word0 cand = s7.arena.word0 cand := by rw [e8a, word0_setSearched]
  have shP : P.arena.shrunken cand = true := by
    have k1 : P.arena.shrunken cand = s7.arena.shrunken cand := by unfold Arena.shrunken Arena.flag; rw [wP]
    have k2 : s6.arena.shrunken cand = s5.arena.shrunken cand := by unfold Arena.shrunken Arena.flag; rw [w6]
    rw [k1, sh7, k2, sh5]
  have grP : (P.arena.word0 cand &&& grMask) = (u.arena.word0 cand &&& grMask) := by
    rw [wP, gr7, w6, gr5, w3]
  have lP : ∀ k, P.arena.lit cand k = s5.arena.lit cand k := fun k => by rw [e8a, lit_setSearched, l7, l6]
  have lP1 : ∀ k, k < (u.arena.size cand).toNat - 1 →
      P.arena.lit cand k = if k < m then f k else u.arena.lit cand k :=
    fun k hk => by rw [lP, l5 k hk, l3]
  -- the extent is unchanged
  have htail : ∀ k, (u.arena.size cand).toNat ≤ k → k + 1 < u.arena.ext cand → u.arena.shrunken cand = true →
      u.arena.lit cand k ≠ INVALID_LIT := by
    intro k hk1 hk2 hsh
    have he : u.arena.ext cand = actualWards.go u.arena (litPos cand 0 + (u.arena.size cand).toNat)
        (u.arena.words.size - (litPos cand 0 + (u.arena.size cand).toNat)) - litPos cand 0 := by
      unfold ext; rw [ite_eq_left hsh]
    have hge := go_ge u.arena (u.arena.words.size - (litPos cand 0 + (u.arena.size cand).toNat))
      (litPos cand 0 + (u.arena.size cand).toNat)
    exact (go_spec u.arena (u.arena.words.size - (litPos cand 0 + (u.arena.size cand).toNat))
      (litPos cand 0 + (u.arena.size cand).toNat)).1 (litPos cand k) (by unfold litPos; omega)
      (by unfold litPos at *; omega)
  have hTs := hl.termOK hR
  have hshs : ∀ k, (u.arena.size cand).toNat ≤ k + 1 → k + 1 < u.arena.ext cand → u.arena.shrunken cand = true := by
    intro k h1 h2
    cases e : u.arena.shrunken cand
    · rw [ext_of_not_shrunken _ _ e] at h2; omega
    · rfl
  have hE : P.arena.ext cand = u.arena.ext cand ∧ P.arena.TermOK cand := by
    apply ext_shrunk shP
    · rw [szP]; omega
    · rw [hszP]; unfold litPos at *; omega
    · intro k hk1 hk2
      rw [szP] at hk1
      by_cases hkn : k < (u.arena.size cand).toNat
      · by_cases hk1' : k < (u.arena.size cand).toNat - 1
        · rw [lP1 k hk1', ite_eq_right (by omega)]; exact hvalid k hkn
        · have hkn1 : k = (u.arena.size cand).toNat - 1 := by omega
          rw [hkn1, lP, k5 (hshs k (by omega) (by omega)), l3, ite_eq_right (by omega)]
          exact hvalid _ (by omega)
      · unfold Arena.lit; rw [dtot.out _ (Or.inr (by unfold litPos; omega))]
        exact htail k (by omega) (by omega) (hshs k (by omega) (by omega))
    · cases e : u.arena.shrunken cand
      · rw [ext_of_not_shrunken _ _ e, lP, i5 e]
      · obtain ⟨t1, _, t3⟩ := hTs e
        unfold Arena.lit; rw [dtot.out _ (Or.inr (by unfold litPos; omega))]; exact t3
  obtain ⟨b1, _, b3, b4⟩ := shrink_layout hl hR hszP (dtot.outEq hsle) hE.1 hE.2
  obtain ⟨gg, gr⟩ := gr_flags grP
  have hlits : P.arena.litsL cand = (List.range m).map f := by
    apply List.ext_getElem
    · rw [length_litsL, szP]; simp
    · intro k h1 h2
      rw [getElem_litsL]
      have hk : k < m := by rw [length_litsL, szP] at h1; exact h1
      rw [lP1 k (by omega), ite_eq_left hk]; simp
  refine ⟨?_, fun l => ?_, fun l => ?_, by rw [hPw, U3], hPf.1, hPf.2, b1, b3, fun x hx hne => ?_, gg, gr,
    hlits, seP⟩
  · have e := eq_of_stripAF hstr
    rw [U0] at e; rw [hPw]; exact e
  · have := U1 l; rw [U0] at this; rw [hPw]; exact this
  · have := U2 l; rw [U0] at this; rw [hPw]; exact this
  · obtain ⟨a1, a2, a3, a4, _, _⟩ := b4 x hx hne
    exact ⟨a1, a2, a3, a4⟩


/-- The state of `vivify_learn_large` before backtracking: the arena, watches and flags changed,
  with the deduced clause in place of the candidate. -/
theorem vlPre_spec {Φ : (Nat → Bool) → Prop} {u : Solver} (hs : SInv Φ u) {cand : Ref} (hc : u.LiveRef cand)
    (hlt : u.clause.size < (u.arena.size cand).toNat) {P : Solver} (hP : vlPre u cand = P) :
    P = { u with arena := P.arena, watches := P.watches, flags := P.flags, stats := P.stats } ∧
    (vlMR u cand).clause = u.clause ∧
    (∀ l, ({ u with watches := P.watches } : Solver).entries l = (u.entries l).filter (keepRef cand)) ∧
    (∀ l, WordsOK (({ u with watches := P.watches } : Solver).watchesOf l).data.toList) ∧
    P.watches.size = u.watches.size ∧ actF P.flags = actF u.flags ∧ fxS P.flags = fxS u.flags ∧
    P.arena.Layout ∧ P.arena.chain 0 P.arena.sizeWards = u.arena.chain 0 u.arena.sizeWards ∧
    (∀ x ∈ u.refsL, x ≠ cand → P.arena.word0 x = u.arena.word0 x ∧ P.arena.size x = u.arena.size x ∧
      P.arena.litsL x = u.arena.litsL x ∧ P.arena.searched x = u.arena.searched x) ∧
    P.arena.garbage cand = u.arena.garbage cand ∧ P.arena.redundant cand = u.arena.redundant cand ∧
    P.arena.litsL cand = u.clause.view ∧ P.arena.searched cand = 2 := by
  have hW := hs.ws
  have hl := hs.layout
  have hR : cand ∈ u.arena.chain 0 u.arena.sizeWards := hc.1
  obtain ⟨g1, g2, g3, g4, _, _, g7⟩ := hW.live cand hc
  obtain ⟨U0, U1, U2, U3⟩ := vivifyUnwatch_spec hW hl hc
  have hvalid : ∀ k, k < (u.arena.size cand).toNat → u.arena.lit cand k ≠ INVALID_LIT := by
    intro k hk e
    have hv := g7 _ (lit_mem_litsL' _ _ k hk)
    rw [e] at hv; unfold ValidLit at hv; rw [IDX_toNat] at hv
    have := hW.varsBound; simp [INVALID_LIT] at hv; omega
  have hbnd := hl.mem_bounds hR
  have hfit := fits_ext' u.arena cand
  have hsle := size_le_ext u.arena cand
  have hws := hl.mult4
  have hpos : litPos cand (u.arena.ext cand) ≤ u.arena.words.size := by unfold litPos base; omega
  have hb2 : base cand + 2 < u.arena.words.size := by unfold litPos base at *; omega
  -- unwatching and marking the removed literals
  have e1a : (u.vivifyUnwatchClause cand).arena = u.arena := by rw [U0]
  have f2 : stripAF (vlMR u cand) = stripAF (u.vivifyUnwatchClause cand) ∧
      (vlMR u cand).arena = u.arena ∧ (vlMR u cand).clause = u.clause ∧
      actF (vlMR u cand).flags = actF u.flags ∧ fxS (vlMR u cand).flags = fxS u.flags := by
    unfold vlMR vlS2
    split
    · have h1 := strip_markRemovedLiterals (u.vivifyUnwatchClause cand) ((u.vivifyUnwatchClause cand).arena.lits cand)
      refine ⟨stripAF_of_strip h1, (congrArg Solver.arena h1).trans e1a,
        (congrArg Solver.clause h1).trans (by rw [U0]; rfl), ?_, ?_⟩
      · unfold markRemovedLiterals; rw [← Array.foldl_toList, actF_markRemovedLiterals]; rw [U0]
      · unfold markRemovedLiterals; rw [← Array.foldl_toList, fxS_markRemovedLiterals]; rw [U0]
    · exact ⟨rfl, e1a, by rw [U0], by rw [U0], by rw [U0]⟩
  obtain ⟨f2s, f2a, f2c, f2f, f2x⟩ := f2
  have f4 : ∀ (t : Solver) (irr : Bool), stripAF (vlS4 t cand irr) = stripAF t ∧ (vlS4 t cand irr).arena = t.arena ∧
      actF (vlS4 t cand irr).flags = actF t.flags ∧ fxS (vlS4 t cand irr).flags = fxS t.flags := by
    intro t irr; unfold vlS4; split
    · have h1 := strip_markAddedLiterals t (t.arena.lits cand)
      obtain ⟨k1, k2, -⟩ := markAddedLiterals_flags t (t.arena.lits cand)
      exact ⟨stripAF_of_strip h1, by have := congrArg Solver.arena h1; exact this, k1, k2⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  unfold vlPre at hP
  rw [e1a, f2c] at hP
  generalize (!u.arena.redundant cand) = irr at hP
  have f2c' := f2c
  generalize vlMR u cand = s2 at hP f2s f2a f2c' f2f f2x
  -- step 3: the literals
  have hN : litPos cand (u.arena.size cand).toNat ≤ u.arena.words.size := by unfold litPos at *; omega
  obtain ⟨d3, w3, sz3, se3, l3⟩ := setLitFold_spec u.arena cand u.clause.get! (u.arena.size cand).toNat hN
    u.clause.size (by omega)
  have e3a : (vlS3 s2 cand).arena =
      (List.range u.clause.size).foldl (fun a i => a.setLit cand i (u.clause.get! i)) u.arena := by
    show (List.range s2.clause.size).foldl (fun a i => a.setLit cand i (s2.clause.get! i)) s2.arena = _
    rw [f2c', f2a]
  have e3s : stripAF (vlS3 s2 cand) = stripAF s2 := rfl
  have e3f : (vlS3 s2 cand).flags = s2.flags := rfl
  rw [← e3a] at d3 w3 sz3 se3 l3
  generalize vlS3 s2 cand = s3 at hP d3 w3 sz3 se3 l3 e3s e3f
  -- step 4: the added literals
  obtain ⟨e4s, e4a, e4f, e4x⟩ := f4 s3 irr
  rw [← e4a] at d3 w3 sz3 se3 l3
  generalize vlS4 s3 cand irr = s4 at hP d3 w3 sz3 se3 l3 e4s e4a e4f e4x
  obtain ⟨T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12⟩ := vlTail_spec hs hc irr u.clause.get! hlt
    (e4s.trans (e3s.trans f2s)) (e4f.trans (by rw [e3f]; exact f2f)) (e4x.trans (by rw [e3f]; exact f2x)) d3 w3 l3 hP
  have hview : (List.range u.clause.size).map u.clause.get! = u.clause.view := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  exact ⟨T0, f2c', T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, by rw [T11, hview], T12⟩

end Solver
end LeanKissat
