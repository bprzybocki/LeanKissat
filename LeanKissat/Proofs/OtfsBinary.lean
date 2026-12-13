import LeanKissat.Proofs.OtfsLarge
import LeanKissat.Proofs.Eager

/-!
# Binary on-the-fly strengthening

With exactly two non-root antecedent literals, the reason of `uip` is replaced by the binary
clause of these two literals (`binary_on_the_fly_strengthen`): the binary clause is added and
watched, the reason is unwatched and marked garbage. The binary clause is the new conflict.
-/

namespace LeanKissat
namespace Solver
open Arena Std.Do
set_option linter.deprecated.syntax false

/-- The loop of `binary_on_the_fly_strengthen`: the first and the last non-root literal other
  than `lit`. -/
def firstTwo (s : Solver) (lit : Lit) : List Lit → Lit × Lit → Lit × Lit
  | [], p => p
  | x :: xs, (f, g) =>
    if x == lit then firstTwo s lit xs (f, g)
    else if s.level' x == 0 then firstTwo s lit xs (f, g)
    else if f == INVALID_LIT then firstTwo s lit xs (x, g)
    else firstTwo s lit xs (f, x)

/-- The steps after the literal loop. -/
def binTail (s : Solver) (ref : Ref) (p : Lit × Lit) : Solver :=
  let s := s.newBinaryClause p.1 p.2
  let s := s.unwatchBlocking (s.arena.lit ref 0) ref
  let s := s.unwatchBlocking (s.arena.lit ref 1) ref
  let s := s.markClauseAsGarbage ref
  { s with conflictLit0 := p.1, conflictLit1 := p.2 }

/-- The literal loop as a function. -/
def binLoop (s : Solver) (ref : Ref) (lit : Lit) : Lit × Lit := Id.run do
  let mut first := INVALID_LIT
  let mut second := INVALID_LIT
  for i in [0:(s.arena.size ref).toNat] do
    let other := s.arena.lit ref i
    if other == lit then continue
    if s.level' other == 0 then continue
    if first == INVALID_LIT then first := other
    else second := other
  return (first, second)

theorem binLoop_eq (s : Solver) (ref : Ref) (lit : Lit) :
    binLoop s ref lit = firstTwo s lit (s.clauseL ref) (INVALID_LIT, INVALID_LIT) := by
  generalize h : binLoop s ref lit = r
  unfold binLoop at h
  apply Id.of_wp_run_eq h
  mvcgen invariants
  · ⇓⟨xs, st⟩ => ⌜firstTwo s lit (xs.suffix.map (s.arena.lit ref)) st =
      firstTwo s lit ((List.range (s.arena.size ref).toNat).map (s.arena.lit ref)) (INVALID_LIT, INVALID_LIT)⌝
  all_goals (try simp_all (config := { zetaDelta := true }) [firstTwo])
  all_goals (simp [List.range_eq_range', Std.Legacy.Range.toList])

theorem bin_eq (s : Solver) (ref : Ref) (lit : Lit) :
    s.binaryOnTheFlyStrengthen ref lit = binTail s ref (binLoop s ref lit) := rfl

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- The literals the loop takes. -/
def ftC (s : Solver) (lit : Lit) (x : Lit) : Bool := x != lit && s.level' x != 0

theorem firstTwo_nil (s : Solver) (lit : Lit) : ∀ (L : List Lit) (p : Lit × Lit),
    L.filter (ftC s lit) = [] → firstTwo s lit L p = p
  | [], p, _ => rfl
  | x :: xs, (f, g), h => by
    unfold firstTwo
    by_cases hc : ftC s lit x = true
    · rw [List.filter_cons_of_pos hc] at h; simp at h
    · rw [List.filter_cons_of_neg hc] at h
      have := firstTwo_nil s lit xs (f, g) h
      unfold ftC at hc; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hc
      by_cases e : x = lit
      · rw [ite_eq_left (by simpa using e)]; exact this
      · rw [ite_eq_right (by simpa using e), ite_eq_left (by simpa using hc e)]; exact this

theorem firstTwo_one (s : Solver) (lit : Lit) {b : Lit} : ∀ (L : List Lit) (f g : Lit), f ≠ INVALID_LIT →
    L.filter (ftC s lit) = [b] → firstTwo s lit L (f, g) = (f, b)
  | [], f, g, _, h => by simp at h
  | x :: xs, f, g, hf, h => by
    unfold firstTwo
    by_cases hc : ftC s lit x = true
    · rw [List.filter_cons_of_pos hc] at h
      obtain ⟨rfl, h2⟩ := List.cons.inj h
      unfold ftC at hc; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      rw [ite_eq_right (by simpa using hc.1), ite_eq_right (by simpa using hc.2), ite_eq_right (by simpa using hf)]
      exact firstTwo_nil s lit xs _ h2
    · rw [List.filter_cons_of_neg hc] at h
      have := firstTwo_one s lit xs f g hf h
      unfold ftC at hc; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hc
      by_cases e : x = lit
      · rw [ite_eq_left (by simpa using e)]; exact this
      · rw [ite_eq_right (by simpa using e), ite_eq_left (by simpa using hc e)]; exact this

theorem firstTwo_two (s : Solver) (lit : Lit) {a b : Lit} (ha : a ≠ INVALID_LIT) : ∀ (L : List Lit) (g : Lit),
    L.filter (ftC s lit) = [a, b] → firstTwo s lit L (INVALID_LIT, g) = (a, b)
  | [], g, h => by simp at h
  | x :: xs, g, h => by
    unfold firstTwo
    by_cases hc : ftC s lit x = true
    · rw [List.filter_cons_of_pos hc] at h
      obtain ⟨rfl, h2⟩ := List.cons.inj h
      unfold ftC at hc; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      rw [ite_eq_right (by simpa using hc.1), ite_eq_right (by simpa using hc.2), ite_eq_left (by simp)]
      exact firstTwo_one s lit xs x g ha h2
    · rw [List.filter_cons_of_neg hc] at h
      have := firstTwo_two s lit ha xs g h
      unfold ftC at hc; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hc
      by_cases e : x = lit
      · rw [ite_eq_left (by simpa using e)]; exact this
      · rw [ite_eq_right (by simpa using e), ite_eq_left (by simpa using hc e)]; exact this

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- `unwatchBlocking_spec` from the parsing facts only. -/
theorem unwatchBlocking_spec' {s : Solver} (hwo : ∀ l, WordsOK (s.watchesOf l).data.toList) {lit : Lit}
    (hlw : lit.toNat < s.watches.size) {r : Ref}
    (hr : r.toNat < 2 ^ 31) (hc : countRef r (s.entries lit) = 1) :
    (∀ l, (s.unwatchBlocking lit r).entries l = (if l = lit then (s.entries l).filter (keepRef r) else s.entries l) ∧
      WordsOK ((s.unwatchBlocking lit r).watchesOf l).data.toList) ∧
    (s.unwatchBlocking lit r).watches.size = s.watches.size := by
  have hsz : (s.unwatchBlocking lit r).watches.size = s.watches.size := by
    simp [unwatchBlocking, modifyWatches]
  refine ⟨fun l => ?_, hsz⟩
  have hwl : ((s.unwatchBlocking lit r).watchesOf l).data.toList =
      if l = lit then encodeWatches ((s.entries l).filter (keepRef r)) else (s.watchesOf l).data.toList := by
    show ((s.watches.modify lit.toNat (removeBlockingWatch · r))[l.toNat]!).data.toList = _
    by_cases hlt : l.toNat < s.watches.size
    · rw [getElem!_pos (s.watches.modify lit.toNat (removeBlockingWatch · r)) l.toNat (by simpa using hlt),
        Array.getElem_modify]
      by_cases e : l = lit
      · subst e
        simp only [ite_true]
        have h1 := removeBlockingWatch_spec (s.watchesOf l) r hr (hwo l) hc
        rw [show s.watches[l.toNat] = s.watchesOf l by simp [watchesOf, getElem!_pos s.watches l.toNat hlt]]
        exact h1
      · have : lit.toNat ≠ l.toNat := fun h => e (UInt32.toNat_inj.mp h).symm
        simp only [this, ite_false, e]
        simp [watchesOf, getElem!_pos s.watches l.toNat hlt]
    · have e : l ≠ lit := by intro h; subst h; exact hlt hlw
      simp only [watchesOf, e, ite_false]
      rw [getElem!_neg _ l.toNat (by simpa using hlt), getElem!_neg s.watches l.toNat hlt]
  unfold Solver.entries
  rw [hwl]
  split
  · rename_i e; subst e
    exact parse_encode _ (fun x hx => parse_wf _ x (List.mem_filter.mp hx).1)
  · exact ⟨rfl, hwo l⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem markRemovedLiterals_lf (L : List Lit) : ∀ (s : Solver),
    lfTuple (L.foldl markRemovedLiteral s) = lfTuple s ∧ (L.foldl markRemovedLiteral s).arena = s.arena ∧
    (L.foldl markRemovedLiteral s).watches = s.watches ∧ actF (L.foldl markRemovedLiteral s).flags = actF s.flags ∧
    (L.foldl markRemovedLiteral s).conflictLit0 = s.conflictLit0 := by
  induction L with
  | nil => intro s; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    intro s
    obtain ⟨a1, a2, a3, a4⟩ := markRemovedLiteral_lf s x
    have a5 : (s.markRemovedLiteral x).conflictLit0 = s.conflictLit0 := by
      unfold markRemovedLiteral setVarFlag; dsimp only; split
      · rfl
      · split <;> rfl
    obtain ⟨b1, b2, b3, b4, b5⟩ := ih (s.markRemovedLiteral x)
    simp only [List.foldl_cons]
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

theorem markClauseAsGarbage_lf (s : Solver) (r : Ref) :
    lfTuple (s.markClauseAsGarbage r) = lfTuple s ∧
    (s.markClauseAsGarbage r).arena = s.arena.setGarbage r true ∧
    (s.markClauseAsGarbage r).watches = s.watches ∧ actF (s.markClauseAsGarbage r).flags = actF s.flags := by
  unfold markClauseAsGarbage
  dsimp only
  have key : ∀ u : Solver, lfTuple u = lfTuple s → u.arena = s.arena → u.watches = s.watches →
      actF u.flags = actF s.flags →
      lfTuple ({ u.decClause (s.arena.redundant r) false with arena := (u.decClause (s.arena.redundant r) false).arena.setGarbage r true } : Solver) = lfTuple s ∧
      ({ u.decClause (s.arena.redundant r) false with arena := (u.decClause (s.arena.redundant r) false).arena.setGarbage r true } : Solver).arena = s.arena.setGarbage r true ∧
      ({ u.decClause (s.arena.redundant r) false with arena := (u.decClause (s.arena.redundant r) false).arena.setGarbage r true } : Solver).watches = s.watches ∧
      actF ({ u.decClause (s.arena.redundant r) false with arena := (u.decClause (s.arena.redundant r) false).arena.setGarbage r true } : Solver).flags = actF s.flags := by
    intro u h1 h2 h3 h4
    have e : lfTuple (u.decClause (s.arena.redundant r) false) = lfTuple u ∧
        (u.decClause (s.arena.redundant r) false).arena = u.arena ∧ (u.decClause (s.arena.redundant r) false).watches = u.watches ∧
        (u.decClause (s.arena.redundant r) false).flags = u.flags := by
      unfold decClause; split
      · unfold lfTuple anaSide; exact ⟨rfl, rfl, rfl, rfl⟩
      · split
        · unfold lfTuple anaSide; exact ⟨rfl, rfl, rfl, rfl⟩
        · unfold lfTuple anaSide; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨e1, e2, e3, e4⟩ := e
    refine ⟨?_, by rw [e2, h2], by rw [← h3, ← e3], by rw [← h4, ← e4]⟩
    rw [← h1, ← e1]; unfold lfTuple anaSide; rfl
  split
  · have := markRemovedLiterals_lf (s.arena.lits r).toList s
    unfold markRemovedLiterals; rw [← Array.foldl_toList]
    exact key _ this.1 this.2.1 this.2.2.1 this.2.2.2.1
  · exact key s rfl rfl rfl rfl

theorem markClauseAsGarbage_fxS (s : Solver) (r : Ref) :
    fxS (s.markClauseAsGarbage r).flags = fxS s.flags := by
  unfold markClauseAsGarbage
  dsimp only
  have hd : ∀ (u : Solver) (red : Bool), (u.decClause red false).flags = u.flags := by
    intro u red; unfold decClause; split
    · rfl
    · split <;> rfl
  show fxS (_ : Solver).flags = _
  rw [hd]
  split
  · unfold markRemovedLiterals; rw [← Array.foldl_toList, fxS_markRemovedLiterals]
  · rfl

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem newBinaryClause_lf (s : Solver) (a b : Lit) : lfTuple (s.newBinaryClause a b) = lfTuple s := by
  unfold newBinaryClause newBinaryClauseAux incClause markAddedLiteral watchBinary watchOther modifyWatches lfTuple anaSide
  simp only [ite_true]

theorem newBinaryClause_frame (s : Solver) (a b : Lit) : (s.newBinaryClause a b).arena = s.arena ∧
    (s.newBinaryClause a b).watches = (s.watchBinary a b).watches ∧ actF (s.newBinaryClause a b).flags = actF s.flags ∧
    fxS (s.newBinaryClause a b).flags = fxS s.flags := by
  have hq : Quiet (s.newBinaryClauseAux false true a b) (s.watchBinary a b) := by
    unfold newBinaryClauseAux
    simp only [ite_true]
    exact (incClause_quiet _ _ _ _).trans ((markAddedLiteral_quiet _ _).trans (markAddedLiteral_quiet _ _))
  exact ⟨hq.same.arena, hq.same.watches, hq.act, hq.hq.2.2.2⟩

/-- The relation between the states before and after binary strengthening. -/
structure BnRel (s t : Solver) (R : Ref) (a b : Lit) : Prop where
  fr : OFr t s
  act : actF t.flags = actF s.flags
  fx : fxS t.flags = fxS s.flags
  c0 : t.conflictLit0 = a
  c1 : t.conflictLit1 = b
  arena : t.arena = s.arena.setGarbage R true
  words : ∀ l, WordsOK (t.watchesOf l).data.toList
  wsize : t.watches.size = s.watches.size
  bin : ∀ x y, t.BinWatched x y ↔ s.BinWatched x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  large : ∀ l b' r, r ≠ R → (WEntry.large b' r ∈ t.entries l ↔ WEntry.large b' r ∈ s.entries l)
  count : ∀ l r, r ≠ R → countRef r (t.entries l) = countRef r (s.entries l)
  bcnt : ∀ x y, (t.entries x).count (.bin y) = (t.entries y).count (.bin x)
  high : ∀ l : Lit, 2 * s.vars.toNat ≤ l.toNat → t.entries l = []
  li : LKey t = LKey s

theorem filter_keep_bin {r : Ref} {E : List WEntry} {x : Lit} : WEntry.bin x ∈ E.filter (keepRef r) ↔ WEntry.bin x ∈ E := by
  rw [mem_filter_keepRef]; exact ⟨fun h => h.1, fun h => ⟨h, fun b e => by cases e⟩⟩

theorem filter_keep_ne {r r' : Ref} (hr : r' ≠ r) {E : List WEntry} {b : Lit} :
    WEntry.large b r' ∈ E.filter (keepRef r) ↔ WEntry.large b r' ∈ E := by
  rw [mem_filter_keepRef]; exact ⟨fun h => h.1, fun h => ⟨h, fun b' e => by cases e; exact hr rfl⟩⟩

theorem bin_rel {s : Solver} (hW : s.WatchStruct) {R : Ref} (hR : s.LiveRef R) (hRb : R.toNat < 2 ^ 31)
    {a b : Lit} (ha : s.ValidLit a) (hb : s.ValidLit b) (hab : a ≠ b) : BnRel s (binTail s R (a, b)) R a b := by
  obtain ⟨w1, w2, w3, w4⟩ := watchBinary_ws hW ha hb hab
  obtain ⟨n1, n2, n3, n4⟩ := newBinaryClause_frame s a b
  have nlf := newBinaryClause_lf s a b
  obtain ⟨g1, _, _, _, gc0, gc1, _⟩ := hW.live R hR
  have h01 : s.lit0 R ≠ s.lit1 R := by
    intro e
    have hnd := (hW.live R hR).2.1
    have := clauseL_lit_inj hnd (a := 0) (b := 1) (by omega) (by omega) e
    omega
  unfold binTail
  simp only
  generalize hs1 : s.newBinaryClause a b = s1 at n1 n2 n3 n4 nlf
  have e1 : ∀ l, s1.entries l = (s.watchBinary a b).entries l := by
    intro l; unfold Solver.entries watchesOf; rw [n2]
  have e1w : ∀ l, s1.watchesOf l = (s.watchBinary a b).watchesOf l := by intro l; unfold watchesOf; rw [n2]
  have hsz1 : s1.watches.size = s.watches.size := by
    rw [n2]; simp [watchBinary, watchOther, modifyWatches]
  have hl0 : s1.arena.lit R 0 = s.lit0 R := by rw [n1]; rfl
  have hl1 : s1.arena.lit R 1 = s.lit1 R := by rw [n1]; rfl
  rw [hl0, unwatchBlocking_arena, hl1]
  have hv0 := (validLit_lt31 hW ((hW.live R hR).2.2.2.2.2.2 _ (lit_mem_litsL _ _ 0 (by omega)))).2
  have hv1 := (validLit_lt31 hW ((hW.live R hR).2.2.2.2.2.2 _ (lit_mem_litsL _ _ 1 (by omega)))).2
  obtain ⟨u1, u2⟩ := unwatchBlocking_spec' (s := s1) (lit := s.lit0 R) (fun l => by rw [e1w]; exact w1.words l)
    (by rw [hsz1]; exact hv0) hRb (by rw [e1, w4]; exact gc0)
  generalize hs2 : s1.unwatchBlocking (s.lit0 R) R = s2 at u1 u2
  have hc2 : countRef R (s2.entries (s.lit1 R)) = 1 := by
    rw [(u1 _).1, ite_eq_right (Ne.symm h01), e1, w4]; exact gc1
  obtain ⟨v1, v2⟩ := unwatchBlocking_spec' (s := s2) (lit := s.lit1 R) (fun l => (u1 l).2) (by rw [u2, hsz1]; exact hv1) hRb hc2
  generalize hs3 : s2.unwatchBlocking (s.lit1 R) R = s3 at v1 v2
  have hs3f : lfTuple s3 = lfTuple s ∧ s3.arena = s.arena ∧ actF s3.flags = actF s.flags := by
    rw [← hs3, ← hs2]
    unfold unwatchBlocking modifyWatches lfTuple anaSide
    have := nlf; unfold lfTuple anaSide at this
    refine ⟨this, n1, n3⟩
  have hs3x : fxS s3.flags = fxS s.flags := by
    rw [← hs3, ← hs2]; unfold unwatchBlocking modifyWatches; exact n4
  obtain ⟨m1, m2, m3, m4⟩ := markClauseAsGarbage_lf s3 R
  generalize hs4 : s3.markClauseAsGarbage R = s4 at m1 m2 m3 m4
  have hent4 : ∀ l, s4.entries l = s3.entries l := by intro l; unfold Solver.entries watchesOf; rw [m3]
  have hent : ∀ l, s4.entries l = (if l = s.lit1 R then (if l = s.lit0 R then ((s.watchBinary a b).entries l).filter (keepRef R)
      else (s.watchBinary a b).entries l).filter (keepRef R)
      else (if l = s.lit0 R then ((s.watchBinary a b).entries l).filter (keepRef R) else (s.watchBinary a b).entries l)) := by
    intro l; rw [hent4, (v1 l).1, (u1 l).1, e1]
  have hm5 : fxS s4.flags = fxS s3.flags := by rw [← hs4]; exact markClauseAsGarbage_fxS s3 R
  refine ⟨?_, by rw [show ({ s4 with conflictLit0 := a, conflictLit1 := b } : Solver).flags = s4.flags from rfl, m4, hs3f.2.2],
    by rw [show ({ s4 with conflictLit0 := a, conflictLit1 := b } : Solver).flags = s4.flags from rfl, hm5, hs3x],
    rfl, rfl, by rw [show ({ s4 with conflictLit0 := a, conflictLit1 := b } : Solver).arena = s4.arena from rfl, m2, hs3f.2.1],
    fun l => ?_, by rw [show ({ s4 with conflictLit0 := a, conflictLit1 := b } : Solver).watches = s4.watches from rfl, m3, v2, u2, hsz1],
    fun x y => ?_, fun l b' r hr => ?_, fun l r hr => ?_, fun x y => ?_, fun l hl => ?_,
    by show LKey s4 = LKey s; exact lfTuple_li (m1.trans hs3f.1)⟩
  · have := OFr.of_lf (m1.trans hs3f.1)
    exact ⟨this.asg, this.level, this.frameTrail, this.propagate, this.delayed, this.marks, this.ll, this.queue,
      this.scores, this.stable, this.vars, this.options, this.watching, this.clause, this.analyzed, this.inconsistent,
      this.overflowed, this.outOfResources, this.probing, this.importLit, this.importBits, this.notPorted,
      this.removable, this.poisoned, this.shrinkable, this.minimize, this.levels, this.frameUsed, this.resolventSize,
      this.exportMap, this.units, this.frameDecision, this.extend, this.extended, this.eliminated, this.etrail⟩
  · show WordsOK (s4.watchesOf l).data.toList
    unfold watchesOf; rw [m3]; exact (v1 l).2
  · show WEntry.bin y ∈ s4.entries x ↔ _
    rw [hent x, ← w2 x y]
    show _ ↔ WEntry.bin y ∈ (s.watchBinary a b).entries x
    split <;> split <;> simp only [filter_keep_bin]
  · show WEntry.large b' r ∈ s4.entries l ↔ _
    rw [hent l, ← w3 l b' r]
    split <;> split <;> simp only [filter_keep_ne hr]
  · show countRef r (s4.entries l) = _
    rw [hent l, ← w4 l r]
    split <;> split <;> simp only [countRef_filter_ne R r hr]
  · have hbc : ∀ l z, (s4.entries l).count (.bin z) = ((s.watchBinary a b).entries l).count (.bin z) := by
      intro l z; rw [hent l]; split <;> split <;> simp only [count_bin_filter_keepRef]
    show (s4.entries x).count _ = (s4.entries y).count _
    rw [hbc, hbc]; exact w1.binCnt x y
  · show s4.entries l = []
    have g7 := (hW.live R hR).2.2.2.2.2.2
    have h0 : l ≠ s.lit0 R := by
      intro e; subst e; have := validLit_lt (g7 _ (lit_mem_litsL _ _ 0 (by omega))); unfold lit0 at hl; omega
    have h1 : l ≠ s.lit1 R := by
      intro e; subst e; have := validLit_lt (g7 _ (lit_mem_litsL _ _ 1 (by omega))); unfold lit1 at hl; omega
    rw [hent l, ite_eq_right h1, ite_eq_right h0]
    exact w1.high l (by simpa [watchBinary, watchOther, modifyWatches] using hl)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem filter_ftC (s : Solver) (uip : Lit) (R : Ref) (hR : s.reasonOf uip = R) :
    (s.clauseL R).filter (ftC s uip) = antL s uip := by
  unfold antL ftC; rw [hR]
  apply List.filter_congr; intro x _
  have : (s.level' x != 0) = (s.lvl x != 0) := by
    unfold lvl level'
    by_cases h : s.asg.aLevel.get! (IDX x).toNat = 0
    · rw [h]; rfl
    · have h' : (s.asg.aLevel.get! (IDX x).toNat).toNat ≠ 0 := fun e => h (UInt32.toNat_inj.mp (by simpa using e))
      have e1 : (s.asg.aLevel.get! (IDX x).toNat != 0) = true := by simpa using h
      have e2 : ((s.asg.aLevel.get! (IDX x).toNat).toNat != 0) = true := by simpa using h'
      rw [e1, e2]
  rw [this]

/-- The invariants after binary strengthening of the reason of `uip`. -/
theorem bin_next {Φ : (Nat → Bool) → Prop} {s : Solver} {L P p : Nat} {uip a b : Lit}
    (hs : SInvA Φ s) (hst : StaleOK s) (hP : StaleP s P)
    (hinvP : ∀ d, s.InDB d → s.InvSAt (s.framesL[L - 1]!) d)
    (hlev : s.level.toNat = L) (hL2 : 2 ≤ L) (hp : s.trailL[p]? = some uip) (hpP : p < P)
    (hul : s.lvl uip = L) (hbin : s.binOf uip = false) (hlive : s.LiveRef (s.reasonOf uip))
    (hwatch : uip ∈ (s.clauseL (s.reasonOf uip)).take 2)
    (hante : ∀ x ∈ s.clauseL (s.reasonOf uip), x ≠ uip → s.Ante uip x)
    (himp : Implied Φ (antL s uip)) (hab : antL s uip = [a, b]) (hhasL : ∃ y ∈ antL s uip, s.lvl y = L) :
    ONext Φ s (s.binaryOnTheFlyStrengthen (s.reasonOf uip) uip) .binConflict L ∧
    (s.binaryOnTheFlyStrengthen (s.reasonOf uip) uip).conflictLit0 = a ∧
    (s.binaryOnTheFlyStrengthen (s.reasonOf uip) uip).conflictLit1 = b ∧
    (∀ x ∈ s.refsL, x ≠ s.reasonOf uip → ((s.binaryOnTheFlyStrengthen (s.reasonOf uip) uip).LiveRef x ↔ s.LiveRef x) ∧
      (s.binaryOnTheFlyStrengthen (s.reasonOf uip) uip).clauseL x = s.clauseL x) := by
  generalize hR : s.reasonOf uip = R at hlive hwatch hante
  have hb : DBase Φ s L := ⟨hs, hlev, by omega⟩
  have huT : s.IsTrue uip := hs.core.trailTrue _ (List.mem_of_getElem? hp)
  obtain ⟨g1, g2, _, _, _, _, g7⟩ := hs.ws.live R hlive
  have hRb : R.toNat < 2 ^ 31 := by
    have := hs.layout.mem_bounds hlive.1; have := hs.layout.bound; have := wardsOfClause_pos (s.arena.ext R); omega
  -- the two literals
  have hmemA : ∀ x, x ∈ antL s uip ↔ x ∈ s.clauseL R ∧ x ≠ uip ∧ s.lvl x ≠ 0 := by
    intro x; unfold antL; rw [hR]; simp [List.mem_filter]
  have haA : a ∈ antL s uip := by rw [hab]; simp
  have hbA : b ∈ antL s uip := by rw [hab]; simp
  have hndA := antL_nodup hs (by rw [hR]; exact hlive)
  rw [hab] at hndA
  have hab' : a ≠ b := by simp at hndA; exact hndA
  have hva : s.ValidLit a := g7 a ((hmemA a).mp haA).1
  have hvb : s.ValidLit b := g7 b ((hmemA b).mp hbA).1
  have hai : a ≠ INVALID_LIT := by
    intro e; unfold ValidLit at hva; rw [e, IDX_toNat] at hva
    have := hs.ws.varsBound; simp [INVALID_LIT] at hva; omega
  have hloop : binLoop s R uip = (a, b) := by
    rw [binLoop_eq]; exact firstTwo_two s uip hai _ _ (by rw [filter_ftC s uip R hR, hab])
  rw [bin_eq, hloop]
  have H := bin_rel hs.ws hlive hRb hva hvb hab'
  generalize htd : binTail s R (a, b) = t at H
  have F := H.fr
  have G := (setGarbage_gset hs.layout hlive.1)
  obtain ⟨G1, G2, G3⟩ := G
  rw [← H.arena] at G1 G2 G3
  have hlay : t.arena.Layout := G1.layout hs.layout
  have hch : t.arena.chain 0 t.arena.sizeWards = s.arena.chain 0 s.arena.sizeWards := G1.chain hs.layout
  have hrefs : t.refsL = s.refsL := hch
  have hgx : ∀ x ∈ s.refsL, x ≠ R → t.arena.garbage x = s.arena.garbage x := by
    intro x hx hne; unfold garbage flag; rw [G3 x hx hne]
  have hlive' : ∀ x, x ≠ R → (t.LiveRef x ↔ s.LiveRef x) := by
    intro x hne; unfold LiveRef; rw [hrefs]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← hgx x h1 hne]; exact h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rw [hgx x h1 hne]; exact h2⟩⟩
  have hnotR : ¬ t.LiveRef R := fun h => by have := h.2; rw [G2] at this; exact absurd this (by simp)
  have hcl : ∀ x ∈ s.refsL, t.clauseL x = s.clauseL x := fun x hx => (G1.size hs.layout hx).2.2
  have eT : t.IsTrue = s.IsTrue := by funext l; simp [IsTrue, F.asg]
  have eF : t.IsFalse = s.IsFalse := by funext l; simp [IsFalse, F.asg]
  have eL : t.lvl = s.lvl := by funext l; simp [lvl, F.asg]
  have eTr : t.trailL = s.trailL := by simp [trailL, F.asg]
  have eRo : t.reasonOf = s.reasonOf := by funext l; simp [reasonOf, reasonIdx, F.asg]
  have eB : t.binOf = s.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, F.asg]
  have eA : ∀ l x, t.Ante l x ↔ s.Ante l x := fun l x => ante_congr F.asg
  have eFr : t.framesL = s.framesL := by unfold framesL; rw [F.frameTrail]
  have hInDB : ∀ d, t.InDB d → d = [a, b] ∨ d = [b, a] ∨ s.InDB d := by
    intro d hd
    rcases (inDB_iff _ _).mp hd with ⟨r, hr, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · have hne : r ≠ R := fun e => hnotR (e ▸ hr)
      right; right
      exact (inDB_iff _ _).mpr (Or.inl ⟨r, (hlive' r hne).mp hr, hcl r (by rw [← hrefs]; exact hr.1)⟩)
    · rcases (H.bin x y).mp hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ((inDB_iff _ _).mpr (Or.inr ⟨x, y, h, rfl⟩)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hInDB' : ∀ d, s.InDB d → d = s.clauseL R ∨ t.InDB d := by
    intro d hd
    rcases (inDB_iff _ _).mp hd with ⟨r, hr, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · by_cases e : r = R
      · subst e; exact Or.inl rfl
      · exact Or.inr ((inDB_iff _ _).mpr (Or.inl ⟨r, (hlive' r e).mpr hr, (hcl r hr.1).symm⟩))
    · exact Or.inr ((inDB_iff _ _).mpr (Or.inr ⟨x, y, (H.bin x y).mpr (Or.inl hxy), rfl⟩))
  have hDBab : t.InDB [a, b] := (inDB_iff _ _).mpr (Or.inr ⟨a, b, (H.bin a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩)
  have habR : ∀ x ∈ [a, b], x ∈ s.clauseL R ∧ x ≠ uip ∧ s.lvl x ≠ 0 := by
    intro x hx; rw [← hab] at hx; exact (hmemA x).mp hx
  have hRr : R ∈ s.refsL := hlive.1
  have hclR := hcl R hRr
  -- the watch structure
  have hWt : t.WatchStruct := by
    refine ⟨H.words, fun l b' r he => ?_, fun r hr => ?_, fun x y hxy => ?_, by rw [F.delayed]; exact hs.ws.delayed,
      by rw [H.wsize, F.vars]; exact hs.ws.watchesSize, by rw [F.vars]; exact hs.ws.varsBound, H.bcnt,
      fun l hl => H.high l (by rw [F.vars] at hl; exact hl)⟩
    · by_cases hr : r = R
      · subst hr; exact ⟨by rw [hrefs]; exact hRr, fun hg => by rw [G2] at hg; exact absurd hg (by simp)⟩
      · obtain ⟨g1', g2'⟩ := hs.ws.refOK l b' r ((H.large l b' r hr).mp he)
        refine ⟨by rw [hrefs]; exact g1', fun hg => ?_⟩
        have hg' : s.arena.garbage r = false := by rw [← hgx r g1' hr]; exact hg
        obtain ⟨g3, g4⟩ := g2' hg'
        have h3 := (hs.ws.live r ⟨g1', hg'⟩).1
        have e0 : t.lit0 r = s.lit0 r := lit_eq_of_clauseL (hcl r g1') (by omega)
        have e1 : t.lit1 r = s.lit1 r := lit_eq_of_clauseL (hcl r g1') (by omega)
        exact ⟨by rw [e0, e1]; exact g3, by rw [hcl r g1']; exact g4⟩
    · have hne : r ≠ R := fun e => hnotR (e ▸ hr)
      have hrs := (hlive' r hne).mp hr
      obtain ⟨f1', f2', f3', f4', f5', f6', f7'⟩ := hs.ws.live r hrs
      obtain ⟨z1, z2, _⟩ := G1.size hs.layout hrs.1
      have e0 : t.lit0 r = s.lit0 r := lit_eq_of_clauseL (hcl r hrs.1) (by omega)
      have e1 : t.lit1 r = s.lit1 r := lit_eq_of_clauseL (hcl r hrs.1) (by omega)
      refine ⟨by rw [z1]; exact f1', by rw [hcl r hrs.1]; exact f2', by rw [z2]; exact f3', by rw [z2, z1]; exact f4',
        by rw [e0, H.count _ _ hne]; exact f5', by rw [e1, H.count _ _ hne]; exact f6', fun x hx => ?_⟩
      rw [hcl r hrs.1] at hx
      have := f7' x hx; unfold ValidLit at *; rw [F.vars]; exact this
    · have hv : ∀ z, s.ValidLit z → t.ValidLit z := fun z hz => by unfold ValidLit at *; rw [F.vars]; exact hz
      rcases (H.bin x y).mp hxy with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨k1, k2, k3, k4⟩ := hs.ws.bin x y h'
        exact ⟨(H.bin y x).mpr (Or.inl k1), hv _ k2, hv _ k3, k4⟩
      · exact ⟨(H.bin _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), hv _ hva, hv _ hvb, hab'⟩
      · exact ⟨(H.bin _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hv _ hvb, hv _ hva, Ne.symm hab'⟩
  have hneR : ∀ l, s.IsTrue l → l ≠ uip → (∀ x ∈ s.clauseL (s.reasonOf l), x ≠ l → s.Ante l x) →
      s.reasonOf l ≠ R := by
    intro l _ hne hA e
    rw [e] at hA
    have := (hA uip (List.mem_of_mem_take hwatch) (Ne.symm hne)).1
    exact (hs.core.valCons uip).2 ⟨huT, this⟩
  have hRA : ∀ l, s.IsTrue l → l ≠ uip → s.ReasonAt l → t.ReasonAt l := by
    intro l htl hne hr
    unfold ReasonAt at *
    rw [eRo, eB]
    rcases hr with e | ⟨b1, b3, b5⟩ | ⟨b1, b2, b3, b4, b6⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨b1, (eA _ _).mpr b3, by rw [eL]; exact b5.1, by rw [eL]; exact b5.2⟩)
    · have hne' := hneR l htl hne b4
      refine Or.inr (Or.inr ⟨b1, (hlive' _ hne').mpr b2, by rw [hcl _ b2.1]; exact b3, fun x hx hxl => ?_,
        tight_of_lvl (congrFun eL) (fun x hx => by rw [hcl _ b2.1]; exact hx) b6⟩)
      rw [hcl _ b2.1] at hx
      exact (eA _ _).mpr (b4 x hx hxl)
  have hinvA : SInvA Φ t := by
    refine ⟨core_congr F.asg F.vars hs.core, levelOK_congr F.asg F.level F.frameTrail F.propagate hs.levelOK F.frameDecision F.frameUsed F.levels, hWt,
      hlay, fun l htl hll => ?_, rootImplied_transfer F.asg hs.roots, ?_, fun d hd => ?_, hs.binImp.congr F.asg⟩
    · rw [eT] at htl; rw [eL] at hll
      unfold ReasonAtA
      rw [eRo, eB]
      by_cases e : l = uip
      · subst e
        rw [hR]
        refine Or.inr (Or.inr ⟨hbin, by rw [hrefs]; exact hRr,
          ⟨[a, b], hDBab, fun x hx => Or.inr (Or.inl (by rw [hclR]; exact (habR x hx).1))⟩,
          fun x hx hne => (eA _ _).mpr (hante x (by rw [hclR] at hx; exact hx) hne), ?_⟩)
        -- the old reason keeps a literal of `uip`'s level
        obtain ⟨y, hy, hyl⟩ := hhasL
        rw [hab] at hy
        exact ⟨y, by rw [hclR]; exact (habR y hy).1, (habR y hy).2.1, by rw [eL, hyl, hul]⟩
      · rcases hs.reasons l htl hll with e1 | e1 | ⟨b1, b2, ⟨d, hd, hdp⟩, b4, b6⟩
        · exact Or.inl e1
        · exact Or.inr (Or.inl ⟨e1.1, (eA _ _).mpr e1.2.1, by rw [eL]; exact e1.2.2.1, by rw [eL]; exact e1.2.2.2⟩)
        · have hne' := hneR l htl e b4
          have hcl' := hcl _ b2
          refine Or.inr (Or.inr ⟨b1, by rw [hrefs]; exact b2, ?_, fun x hx hxl => ?_,
            tight_of_lvl (congrFun eL) (fun x hx => by rw [hcl']; exact hx) b6⟩)
          · rcases hInDB' d hd with rfl | hd'
            · refine ⟨[a, b], hDBab, fun x hx => ?_⟩
              rcases hdp x (habR x hx).1 with h1 | h1 | h1
              · exact Or.inl h1
              · exact Or.inr (Or.inl (by rw [hcl']; exact h1))
              · exact Or.inr (Or.inr (by rw [eF, eL]; exact h1))
            · refine ⟨d, hd', fun x hx => ?_⟩
              rcases hdp x hx with h1 | h1 | h1
              · exact Or.inl h1
              · exact Or.inr (Or.inl (by rw [hcl']; exact h1))
              · exact Or.inr (Or.inr (by rw [eF, eL]; exact h1))
          · rw [hcl'] at hx; exact (eA _ _).mpr (b4 x hx hxl)
    · have := hs.rsizes; unfold ReasonSizes at *; rw [F.asg, F.vars, eTr]; exact this
    · rcases hInDB d hd with rfl | rfl | hd'
      · exact himp.perm (fun x hx => by rw [hab] at hx; exact hx)
      · exact himp.perm (fun x hx => by rw [hab] at hx; simp at hx ⊢; rcases hx with h | h <;> simp [h])
      · exact hs.db d hd'
  have hstale : StaleOK t := by
    intro l htl hll hn'
    rw [eT] at htl; rw [eL] at hll ⊢; rw [F.level]
    by_cases e : l = uip
    · subst e; rw [hul, hlev]; exact ⟨rfl, hL2⟩
    · exact hst l htl hll (fun h' => hn' (hRA l htl e h'))
  have habF : s.IsFalse a ∧ s.IsFalse b := ⟨(hante a (habR a (by simp)).1 (habR a (by simp)).2.1).1,
    (hante b (habR b (by simp)).1 (habR b (by simp)).2.1).1⟩
  have hstp : StaleC t .binConflict := by
    refine ⟨p, fun l htl hll hn' q hq => ?_, fun k hk hl0 _ => ?_⟩
    · rw [eT] at htl; rw [eL] at hll; rw [eTr] at hq
      by_cases e : l = uip
      · subst e; have := nodup_pos_unique hb.trail_nodup hq hp; omega
      · have := hP l htl hll (fun h' => hn' (hRA l htl e h')) q hq; omega
    · have hx : t.crefLit .binConflict k = a ∨ t.crefLit .binConflict k = b := by
        show (if (k == 0) = true then t.conflictLit0 else t.conflictLit1) = a ∨
          (if (k == 0) = true then t.conflictLit0 else t.conflictLit1) = b
        split
        · left; exact H.c0
        · right; exact H.c1
      have hxm : t.crefLit .binConflict k ∈ [a, b] := by rcases hx with h | h <;> simp [h]
      obtain ⟨hx1, hx2, _⟩ := habR _ hxm
      rw [eL] at hl0
      obtain ⟨q, hq, hqx⟩ := hb.ante_before hp (hante _ hx1 hx2) hl0
      exact ⟨q, hq, by rw [eTr]; exact hqx⟩
  have hconf : ConflictOK t t .binConflict := by
    refine ⟨by rw [H.c0, H.c1]; exact (H.bin a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_, ?_⟩
    · rw [H.c0, eF]; exact habF.1
    · rw [H.c1, eF]; exact habF.2
  have hinvP' : ∀ d, t.InDB d → t.InvSAt (t.framesL[L - 1]!) d := by
    intro d hd
    have hlvt : t.level.toNat = L := by rw [F.level, hlev]
    have hc := core_congr F.asg F.vars hs.core
    have hlo := levelOK_congr F.asg F.level F.frameTrail F.propagate hs.levelOK F.frameDecision F.frameUsed F.levels
    obtain ⟨y, hy, hyL⟩ := hhasL
    rw [hab] at hy
    have key : ∀ x z, (x = a ∧ z = b) ∨ (x = b ∧ z = a) → t.InvSAt (t.framesL[L - 1]!) [x, z] := by
      intro x z hxz
      refine ⟨fun w0 w1 rest heq k0 k1 h0 h1 => ?_, fun w0 w1 rest hab'' k hk hl => ?_,
        fun w0 w1 y rest he => by simp at he⟩
      · exfalso
        simp only [List.cons.injEq] at heq
        obtain ⟨rfl, rfl, _⟩ := heq
        simp at hy
        rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with rfl | rfl
        · exact not_propFalse_last hlo hc hlvt (by omega) (by rw [eL]; exact hyL) k0 h0
        · exact not_propFalse_last hlo hc hlvt (by omega) (by rw [eL]; exact hyL) k1 h1
        · exact not_propFalse_last hlo hc hlvt (by omega) (by rw [eL]; exact hyL) k1 h1
        · exact not_propFalse_last hlo hc hlvt (by omega) (by rw [eL]; exact hyL) k0 h0
      · exfalso
        simp only [List.cons.injEq] at hab''
        obtain ⟨_, rfl, _⟩ := hab''
        rw [eL] at hl
        rcases hxz with ⟨_, hz⟩ | ⟨_, hz⟩
        · rw [hz] at hl; exact (habR b (by simp)).2.2 hl
        · rw [hz] at hl; exact (habR a (by simp)).2.2 hl
    rcases hInDB d hd with rfl | rfl | hd'
    · exact key a b (Or.inl ⟨rfl, rfl⟩)
    · exact key b a (Or.inr ⟨rfl, rfl⟩)
    · rw [eFr, invSAt_congr F.asg F.frameTrail]; exact hinvP d hd'
  refine ⟨⟨hinvA, hstale, hstp, hconf, hinvP', F, hrefs, ?_, fun ha' => ?_, fun hx => ?_⟩, H.c0, H.c1,
    fun x hx hne => ⟨hlive' x hne, hcl x hx⟩⟩
  rotate_left 2
  · refine hx.of_new H.li (fun r hr => ?_) ?_ (fun d hd => ?_) (fun r hr => ?_)
    · have hne : r ≠ R := fun e => hnotR (e ▸ hr)
      have hr' := (hlive' r hne).mp hr
      exact ⟨hr', (G1.flags hr'.1).1⟩
    · intro x hx; unfold refsL at *; rw [G1.chain hs.layout]; exact hx
    · have hntR := hx.taut R hlive
      rcases hInDB d hd with rfl | rfl | hd'
      · exact Or.inr (hntR.sub (fun y hy => (habR y hy).1))
      · exact Or.inr (hntR.sub (fun y hy => (habR y (by simp at hy ⊢; rcases hy with h | h <;> simp [h])).1))
      · exact Or.inl hd'
    · have hne : r ≠ R := fun e => hnotR (e ▸ hr)
      exact G1.reason ((hlive' r hne).mp hr).1
  · apply IrrMono.mk'
    · intro d hd
      right
      rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨x, y, hxy, rfl⟩
      · by_cases e : r = R
        · subst e
          exact ⟨[a, b], Or.inr ⟨a, b, (H.bin a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩,
            fun x hx => (habR x hx).1⟩
        · refine ⟨t.clauseL r, Or.inl ⟨r, (hlive' r e).mpr hr, ?_, rfl⟩, fun x hx => by rw [hcl r hr.1] at hx; exact hx⟩
          rw [(G1.flags hr.1).1]; exact hred
      · exact ⟨[x, y], Or.inr ⟨x, y, (H.bin x y).mpr (Or.inl hxy), rfl⟩, fun _ h => h⟩
    · intro l hl; unfold RootTrue IsTrue lvl at *; rw [F.asg]; exact hl
  · refine ha'.of_mem H.act F.asg F.vars F.queue F.scores F.stable H.fx
      (unitsKey_eq F.units F.importLit F.importBits F.exportMap F.extend) (fun c hc x hx => Or.inl ?_)
    rcases hInDB c hc with rfl | rfl | hc'
    · exact ⟨_, (inDB_iff _ _).mpr (Or.inl ⟨R, hlive, rfl⟩), (habR x hx).1⟩
    · exact ⟨_, (inDB_iff _ _).mpr (Or.inl ⟨R, hlive, rfl⟩), (habR x (by simp at hx ⊢; rcases hx with h | h <;> simp [h])).1⟩
    · exact ⟨c, hc', hx⟩

end Solver
end LeanKissat
