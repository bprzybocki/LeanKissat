import LeanKissat.Proofs.OtfsWatch

/-!
# The invariants after large on-the-fly strengthening

The strengthened clause `D` (the reason of `uip` without `uip` and the root-level literals after
the watches) replaces the reason clause. It is implied (it contains the resolvent), it is
watched by its first literal and a literal of the highest level (which is the conflict level),
and `uip` keeps `D` as a stale reason.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The fields unchanged by large strengthening. -/
def lfTuple (s : Solver) := (s.asg, anaSide s, s.level, s.frameTrail, s.propagate, s.delayed, s.marks,
  s.lastLearned, s.queue, s.scores, s.stable, s.frameUsed, s.resolventSize, s.units, s.frameDecision)

theorem lfTuple_ukey {s t : Solver} (h : lfTuple t = lfTuple s) : unitsKey t = unitsKey s :=
  ukey_of_ana (congrArg (fun x => x.2.1) h) (congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h)

theorem lf_frameDecision {s t : Solver} (h : lfTuple t = lfTuple s) : t.frameDecision = s.frameDecision :=
  congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2) h

theorem lf_frameUsed {s t : Solver} (h : lfTuple t = lfTuple s) : t.frameUsed = s.frameUsed :=
  congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.1) h

theorem lf_levels {s t : Solver} (h : lfTuple t = lfTuple s) : t.levels = s.levels :=
  anaSide_levels (congrArg (fun x => x.2.1) h)
theorem lf_shrinkable {s t : Solver} (h : lfTuple t = lfTuple s) : t.shrinkable = s.shrinkable :=
  anaSide_shrinkable (congrArg (fun x => x.2.1) h)
theorem lf_analyzed {s t : Solver} (h : lfTuple t = lfTuple s) : t.analyzed = s.analyzed :=
  anaSide_analyzed (congrArg (fun x => x.2.1) h)

theorem lgTail_lf (t : Solver) (R : Ref) : lfTuple (lgTail t R) = lfTuple t := by
  unfold lgTail lfTuple anaSide; dsimp only; split <;> rfl

theorem lgS_lf (t : Solver) (R : Ref) (m n h : Nat) :
    lfTuple ((((t.lgS4 R m).lgS5 R m).lgS6 R n).lgS7 R h) = lfTuple t := by
  have e4 : lfTuple (t.lgS4 R m) = lfTuple t := by unfold lgS4 lfTuple anaSide; rfl
  have e5 : ∀ u : Solver, lfTuple (u.lgS5 R m) = lfTuple u := by
    intro u; unfold lgS5 promoteClause lfTuple anaSide; split
    · split <;> rfl
    · rfl
  have e6 : ∀ u : Solver, lfTuple (u.lgS6 R n) = lfTuple u := by
    intro u; unfold lgS6 lfTuple anaSide; split <;> rfl
  have e7 : ∀ u : Solver, lfTuple (u.lgS7 R h) = lfTuple u := by
    intro u; unfold lgS7 lfTuple anaSide; split <;> rfl
  rw [e7, e6, e5, e4]

theorem otfsFilter_lf (t : Solver) (ref : Ref) (irr : Bool) (i n m : Nat) :
    lfTuple (t.otfsFilter ref irr i n m).1 = lfTuple t := by
  fun_induction otfsFilter t ref irr i n m with
  | case1 t i m hi other h0 ih => exact ih
  | case2 t i m hi other h0 t1 t2 ih =>
    rw [ih]
    show lfTuple (if irr then t1.markAddedLiteral other else t1) = _
    cases irr
    · unfold lfTuple anaSide; rfl
    · unfold lfTuple anaSide markAddedLiteral; rfl
  | case3 t i m hi => rfl

theorem large_lf (s : Solver) (R : Ref) (uip : Lit) : lfTuple (s.largeOnTheFlyStrengthen R uip) = lfTuple s := by
  rw [large_eq]
  simp only
  rw [lgTail_lf, lgS_lf, otfsFilter_lf]
  show lfTuple ((lgS1 s R uip).modifyWatches uip _) = _
  unfold lgS1 lfTuple anaSide modifyWatches; split <;> rfl

theorem markRemovedLiteral_lf (s : Solver) (l : Lit) :
    lfTuple (s.markRemovedLiteral l) = lfTuple s ∧ (s.markRemovedLiteral l).arena = s.arena ∧
    (s.markRemovedLiteral l).watches = s.watches ∧ actF (s.markRemovedLiteral l).flags = actF s.flags := by
  refine ⟨?_, ?_, ?_, actF_markRemovedLiteral s l⟩
  · unfold markRemovedLiteral lfTuple anaSide setVarFlag; dsimp only; split
    · rfl
    · split <;> rfl
  all_goals
  · unfold markRemovedLiteral setVarFlag; dsimp only; split
    · rfl
    · split <;> rfl

theorem lgTail_flags (t : Solver) (R : Ref) : (lgTail t R).flags = t.flags := by
  unfold lgTail; dsimp only; split
  · unfold modifyWatches watchBlocking modifyWatches; rfl
  · unfold watchBlocking modifyWatches; rfl

theorem lgS_flags (t : Solver) (R : Ref) (m n h : Nat) :
    ((((t.lgS4 R m).lgS5 R m).lgS6 R n).lgS7 R h).flags = t.flags := by
  have e4 : (t.lgS4 R m).flags = t.flags := by unfold lgS4; rfl
  have e5 : ∀ u : Solver, (u.lgS5 R m).flags = u.flags := by
    intro u; unfold lgS5 promoteClause; split
    · split
      · rfl
      · rfl
    · rfl
  have e6 : ∀ u : Solver, (u.lgS6 R n).flags = u.flags := by
    intro u; unfold lgS6; split
    · rfl
    · rfl
  have e7 : ∀ u : Solver, (u.lgS7 R h).flags = u.flags := by
    intro u; unfold lgS7; split
    · rfl
    · rfl
  rw [e7, e6, e5, e4]

theorem otfsFilter_actF (t : Solver) (R : Ref) (irr : Bool) (i n m : Nat) :
    actF (t.otfsFilter R irr i n m).1.flags = actF t.flags := by
  fun_induction otfsFilter t R irr i n m with
  | case1 t i m hi other h0 ih => exact ih
  | case2 t i m hi other h0 t1 t2 ih =>
    rw [ih]
    show actF (if irr then t1.markAddedLiteral other else t1).flags = _
    cases irr
    · show actF t1.flags = actF t.flags
      rfl
    · exact actF_markAddedLiteral t1 other
  | case3 t i m hi => rfl

theorem otfsFilter_fxS (t : Solver) (R : Ref) (irr : Bool) (i n m : Nat) :
    fxS (t.otfsFilter R irr i n m).1.flags = fxS t.flags := by
  fun_induction otfsFilter t R irr i n m with
  | case1 t i m hi other h0 ih => exact ih
  | case2 t i m hi other h0 t1 t2 ih =>
    rw [ih]
    show fxS (if irr then t1.markAddedLiteral other else t1).flags = _
    cases irr
    · show fxS t1.flags = fxS t.flags
      rfl
    · exact fxS_markAddedLiteral t1 other
  | case3 t i m hi => rfl

theorem large_fxS (s : Solver) (R : Ref) (uip : Lit) :
    fxS (s.largeOnTheFlyStrengthen R uip).flags = fxS s.flags := by
  rw [large_eq]; simp only
  rw [lgTail_flags, lgS_flags, otfsFilter_fxS]
  show fxS ((lgS1 s R uip).modifyWatches uip _).flags = _
  unfold lgS1 modifyWatches; split
  · rfl
  · rfl

theorem large_actF (s : Solver) (R : Ref) (uip : Lit) :
    actF (s.largeOnTheFlyStrengthen R uip).flags = actF s.flags := by
  rw [large_eq]; simp only
  rw [lgTail_flags, lgS_flags, otfsFilter_actF]
  show actF ((lgS1 s R uip).modifyWatches uip _).flags = _
  unfold lgS1 modifyWatches; split
  · rfl
  · rfl

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem validLit_lt31 {s : Solver} (hW : s.WatchStruct) {l : Lit} (h : s.ValidLit l) : l.toNat < 2 ^ 31 ∧ l.toNat < s.watches.size := by
  unfold ValidLit at h; rw [IDX_toNat] at h
  have := hW.varsBound; have := hW.watchesSize
  omega

/-- The watch lists after large strengthening. -/
theorem large_watches {s : Solver} {R : Ref} {uip w l1 : Lit} (hW : s.WatchStruct) (hR : s.LiveRef R)
    (hRb : R.toNat < 2 ^ 31) (huip : uip = s.lit0 R ∨ uip = s.lit1 R) (hw : w = s.lit0 R ∨ w = s.lit1 R)
    (hne : uip ≠ w ∧ uip ≠ l1 ∧ w ≠ l1)
    (h0 : (s.largeOnTheFlyStrengthen R uip).arena.lit R 0 = w) (h1 : (s.largeOnTheFlyStrengthen R uip).arena.lit R 1 = l1)
    (hvu : s.ValidLit uip) (hvw : s.ValidLit w) (hvl : s.ValidLit l1) :
    (∀ l, WordsOK ((s.largeOnTheFlyStrengthen R uip).watchesOf l).data.toList) ∧
    (s.largeOnTheFlyStrengthen R uip).watches.size = s.watches.size ∧
    ∀ l, (s.largeOnTheFlyStrengthen R uip).entries l =
      if l = uip then (s.entries l).filter (keepRef R)
      else if l = w then (s.entries l).map (setBlk R l1)
      else if l = l1 then s.entries l ++ [.large w R]
      else s.entries l := by
  obtain ⟨s7, e, ew, ea⟩ := large_tail s R uip
  have h0' : s7.arena.lit R 0 = w := by rw [ea]; exact h0
  have h1' : s7.arena.lit R 1 = l1 := by rw [ea]; exact h1
  obtain ⟨_, _, _, _, hc0, hc1, _⟩ := hW.live R hR
  have hcu : countRef R (s.entries uip) = 1 := by rcases huip with rfl | rfl <;> assumption
  have hcw : countRef R (s.entries w) = 1 := by rcases hw with rfl | rfl <;> assumption
  obtain ⟨u1, u2⟩ := unwatchBlocking_spec hW hvu hRb hcu
  have e7 : ∀ l, s7.entries l = (s.unwatchBlocking uip R).entries l := by
    intro l; unfold Solver.entries watchesOf; rw [ew]
  have e7w : ∀ l, s7.watchesOf l = (s.unwatchBlocking uip R).watchesOf l := by
    intro l; unfold watchesOf; rw [ew]
  have hsz7 : s7.watches.size = s.watches.size := by rw [ew, u2]
  obtain ⟨b1, b2, b3, _⟩ := lgTail_spec s7 R h0' h1' (fun l => by rw [e7w]; exact (u1 l).2)
    (by rw [e7, (u1 w).1, ite_eq_right (Ne.symm hne.1)]; exact hcw) hne.2.2
    (by rw [hsz7]; exact (validLit_lt31 hW hvw).2) (by rw [hsz7]; exact (validLit_lt31 hW hvl).2)
    (validLit_lt31 hW hvw).1 (validLit_lt31 hW hvl).1 hRb
  rw [e]
  refine ⟨b1, by rw [b2, hsz7], fun l => ?_⟩
  rw [b3 l]
  by_cases e1 : l = uip
  · subst e1
    rw [ite_eq_right hne.1, ite_eq_right hne.2.1, e7, (u1 _).1, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right e1]
    by_cases e2 : l = w
    · subst e2; rw [ite_eq_left rfl, ite_eq_left rfl, e7, (u1 _).1, ite_eq_right e1]
    · rw [ite_eq_right e2, ite_eq_right e2]
      by_cases e3 : l = l1
      · subst e3; rw [ite_eq_left rfl, ite_eq_left rfl, e7, (u1 _).1, ite_eq_right e1]
      · rw [ite_eq_right e3, ite_eq_right e3, e7, (u1 _).1, ite_eq_right e1]

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The relation between the states before and after large strengthening of the clause `R`
  (first literal `w`, new second literal `l1`, kept literals `w :: F`). -/
structure LgRel (s t : Solver) (R : Ref) (uip w l1 : Lit) (F : List Lit) : Prop where
  lf : lfTuple t = lfTuple s
  act : actF t.flags = actF s.flags
  fx : fxS t.flags = fxS s.flags
  layout : t.arena.Layout
  refs : t.refsL = s.refsL
  garb : ∀ x ∈ s.refsL, t.arena.garbage x = s.arena.garbage x
  red : ∀ x ∈ s.refsL, t.arena.redundant x = s.arena.redundant x
  rsn : ∀ x ∈ s.refsL, t.arena.reason x = s.arena.reason x
  cl : ∀ x ∈ s.refsL, x ≠ R → t.clauseL x = s.clauseL x
  sz : ∀ x ∈ s.refsL, x ≠ R → t.arena.size x = s.arena.size x ∧ t.arena.searched x = s.arena.searched x
  permR : (t.clauseL R).Perm (w :: F)
  lit0 : t.arena.lit R 0 = w
  lit1 : t.arena.lit R 1 = l1
  sizeR : (t.arena.size R).toNat = F.length + 1
  searchedR : t.arena.searched R = 2
  levR : ∀ k, 1 ≤ k → k < F.length + 1 → s.level' (t.arena.lit R k) ≤ s.level' l1
  words : ∀ l, WordsOK (t.watchesOf l).data.toList
  wsize : t.watches.size = s.watches.size
  entries : ∀ l, t.entries l =
    if l = uip then (s.entries l).filter (keepRef R)
    else if l = w then (s.entries l).map (setBlk R l1)
    else if l = l1 then s.entries l ++ [.large w R]
    else s.entries l

theorem lit_eq_of_mem_take2 {s : Solver} {R : Ref} {l : Lit} (h2 : 2 ≤ (s.arena.size R).toNat)
    (h : l ∈ (s.clauseL R).take 2) : l = s.lit0 R ∨ l = s.lit1 R := (mem_take2 h2).mp h

/-- Large strengthening of the live clause `R` watched by `uip`. -/
theorem large_rel {s : Solver} (hW : s.WatchStruct) (hl : s.arena.Layout) {R : Ref} (hR : s.LiveRef R)
    {uip : Lit} (hwatch : uip ∈ (s.clauseL R).take 2) {n : Nat} (hn : (s.arena.size R).toNat = n)
    {w : Lit} (hw : w = if s.arena.lit R 0 = uip then s.arena.lit R 1 else s.arena.lit R 0)
    {F : List Lit} (hF : F = ofl s R 2 n) (hF2 : 2 ≤ F.length) :
    LgRel s (s.largeOnTheFlyStrengthen R uip) R uip w ((s.largeOnTheFlyStrengthen R uip).arena.lit R 1) F ∧
    (w :: F).Nodup ∧ uip ∉ w :: F ∧
    (∀ x ∈ w :: F, x ∈ s.clauseL R) ∧ (∀ x ∈ s.clauseL R, x ≠ uip → s.level' x ≠ 0 → x ∈ w :: F) ∧
    (s.largeOnTheFlyStrengthen R uip).arena.lit R 1 ∈ F := by
  generalize ht : s.largeOnTheFlyStrengthen R uip = t
  obtain ⟨g1, g2, g3, _, _, _, g7⟩ := hW.live R hR
  rw [hn] at g1
  have hw01 : uip = s.arena.lit R 0 ∨ uip = s.arena.lit R 1 := lit_eq_of_mem_take2 (by omega) hwatch
  have hvalid : ∀ k, k < n → s.arena.lit R k ≠ INVALID_LIT := by
    intro k hk e
    have hv := g7 _ (lit_mem_litsL _ _ k (by omega))
    rw [e] at hv; unfold ValidLit at hv; rw [IDX_toNat] at hv
    have := hW.varsBound; simp [INVALID_LIT] at hv; omega
  obtain ⟨k1, k2, k3, k4, k5⟩ := large_lits g2 hn (by omega) hw01 hw
  rw [← hF] at k1 k2 k3 k4
  obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    large_arena (s := s) (uip := uip) hl hR.1 hn (by omega) hw01 hvalid hF hF2 hw
  rw [ht] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  have hRb : R.toNat < 2 ^ 31 := by
    have := hl.mem_bounds hR.1; have := hl.bound; have := wardsOfClause_pos (s.arena.ext R); omega
  -- the new second literal
  have hsz3 : 2 ≤ (t.arena.size R).toNat := by rw [a5]; omega
  have hl1mem : t.arena.lit R 1 ∈ w :: F := a11.subset (lit_mem_litsL _ _ _ (by omega))
  have hndt : (t.arena.litsL R).Nodup := a11.nodup_iff.mpr k1
  have hl1w : t.arena.lit R 1 ≠ w := by
    intro e
    rw [← a10] at e
    rw [List.Nodup, List.pairwise_iff_getElem] at hndt
    have := hndt 0 1 (by rw [length_litsL]; omega) (by rw [length_litsL]; omega) (by omega)
    simp only [getElem_litsL] at this
    exact this e.symm
  have hl1F : t.arena.lit R 1 ∈ F := by
    rcases List.mem_cons.mp hl1mem with e | e
    · exact absurd e hl1w
    · exact e
  have huw : uip ≠ w := fun e => k2 (by rw [e]; exact List.mem_cons_self ..)
  have hul1 : uip ≠ t.arena.lit R 1 := fun e => k2 (by rw [e]; exact hl1mem)
  have hvu : s.ValidLit uip := g7 _ (List.mem_of_mem_take hwatch)
  have hvw : s.ValidLit w := g7 _ (k3 w (List.mem_cons_self ..))
  have hvl : s.ValidLit (t.arena.lit R 1) := g7 _ (k3 _ hl1mem)
  obtain ⟨w1, w2, w3⟩ := large_watches hW hR hRb hw01 k5 ⟨huw, hul1, Ne.symm hl1w⟩ (by rw [ht]; exact a10)
    (by rw [ht]) hvu hvw hvl
  rw [ht] at w1 w2 w3
  have hlf := large_lf s R uip
  rw [ht] at hlf
  have hact := large_actF s R uip
  rw [ht] at hact
  have hfx := large_fxS s R uip
  rw [ht] at hfx
  refine ⟨⟨hlf, hact, hfx, a1, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hne => ?_,
    fun x hx hne => ?_, a11, a10, rfl, a5, a6, a12, w1, w2, w3⟩, k1, k2, k3, k4, hl1F⟩
  · unfold refsL; rw [a3]
  · by_cases e : x = R
    · subst e; exact a7
    · obtain ⟨b0, _⟩ := a4 x hx e; unfold garbage flag; rw [b0]
  · by_cases e : x = R
    · subst e; exact a8
    · obtain ⟨b0, _⟩ := a4 x hx e; unfold redundant flag; rw [b0]
  · by_cases e : x = R
    · subst e; exact a13
    · obtain ⟨b0, _⟩ := a4 x hx e; unfold Arena.reason Arena.flag; rw [b0]
  · obtain ⟨_, _, b2, _⟩ := a4 x hx hne; exact b2
  · obtain ⟨_, b1, _, b3, _⟩ := a4 x hx hne; exact ⟨b1, b3⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem mem_map_setBlk_bin {R : Ref} {l : Lit} {E : List WEntry} {x : Lit} :
    WEntry.bin x ∈ E.map (setBlk R l) ↔ WEntry.bin x ∈ E := by
  constructor
  · intro h
    obtain ⟨e, he, hee⟩ := List.mem_map.mp h
    cases e with
    | bin y => simp [setBlk] at hee; subst hee; exact he
    | large b r => by_cases e : r = R <;> simp [setBlk, e] at hee
  · intro h; exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem mem_map_setBlk_ne {R : Ref} {l : Lit} {E : List WEntry} {b : Lit} {r : Ref} (hr : r ≠ R) :
    WEntry.large b r ∈ E.map (setBlk R l) ↔ WEntry.large b r ∈ E := by
  constructor
  · intro h
    obtain ⟨e, he, hee⟩ := List.mem_map.mp h
    cases e with
    | bin y => simp [setBlk] at hee
    | large b' r' =>
      by_cases e : r' = R
      · simp [setBlk, e] at hee; exact absurd hee.2.symm hr
      · simp [setBlk, e] at hee; obtain ⟨rfl, rfl⟩ := hee; exact he
  · intro h; refine List.mem_map.mpr ⟨_, h, ?_⟩; simp [setBlk, hr]

theorem mem_map_setBlk_R {R : Ref} {l : Lit} {E : List WEntry} {b : Lit} :
    WEntry.large b R ∈ E.map (setBlk R l) ↔ b = l ∧ ∃ b', WEntry.large b' R ∈ E := by
  constructor
  · intro h
    obtain ⟨e, he, hee⟩ := List.mem_map.mp h
    cases e with
    | bin y => simp [setBlk] at hee
    | large b' r' =>
      by_cases e : r' = R
      · subst e; simp [setBlk] at hee; exact ⟨hee.symm, b', he⟩
      · simp [setBlk, e] at hee
  · rintro ⟨rfl, b', h⟩; exact List.mem_map.mpr ⟨_, h, by simp [setBlk]⟩

theorem countRef_map_setBlk (R x : Ref) (l : Lit) : ∀ (E : List WEntry), countRef x (E.map (setBlk R l)) = countRef x E
  | [] => rfl
  | .bin y :: E => by simp only [List.map_cons, setBlk, countRef]; exact countRef_map_setBlk R x l E
  | .large b r :: E => by
    simp only [List.map_cons, setBlk]
    split <;> (simp only [countRef]; rw [countRef_map_setBlk R x l E])

theorem count_bin_map_setBlk (R : Ref) (l y : Lit) : ∀ (E : List WEntry),
    (E.map (setBlk R l)).count (.bin y) = E.count (.bin y)
  | [] => rfl
  | .bin z :: E => by
    simp only [List.map_cons, setBlk, List.count_cons]; rw [count_bin_map_setBlk R l y E]
  | .large b r :: E => by
    simp only [List.map_cons, setBlk]
    split <;> simp [count_bin_map_setBlk R l y E]

theorem countRef_pos_mem {r : Ref} : ∀ {E : List WEntry}, 0 < countRef r E → ∃ b, WEntry.large b r ∈ E
  | [], h => by simp [countRef] at h
  | .bin y :: E, h => by
    simp only [countRef] at h
    obtain ⟨b, hb⟩ := countRef_pos_mem h; exact ⟨b, List.mem_cons_of_mem _ hb⟩
  | .large b r' :: E, h => by
    simp only [countRef] at h
    by_cases e : r' = r
    · subst e; exact ⟨b, List.mem_cons_self ..⟩
    · rw [ite_eq_right e, Nat.zero_add] at h
      obtain ⟨b', hb⟩ := countRef_pos_mem h; exact ⟨b', List.mem_cons_of_mem _ hb⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem lf_fields {s t : Solver} (h : lfTuple t = lfTuple s) :
    t.asg = s.asg ∧ anaSide t = anaSide s ∧ t.level = s.level ∧ t.frameTrail = s.frameTrail ∧
    t.propagate = s.propagate ∧ t.delayed = s.delayed ∧ t.marks = s.marks ∧ t.lastLearned = s.lastLearned ∧
    t.queue = s.queue ∧ t.scores = s.scores ∧ t.stable = s.stable ∧ t.vars = s.vars ∧ t.options = s.options ∧
    t.watching = s.watching ∧ t.clause = s.clause ∧ t.analyzed = s.analyzed := by
  unfold lfTuple at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _⟩ := h
  have ha := h2
  unfold anaSide at ha
  simp only [Prod.mk.injEq] at ha
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1, ha.1, ha.2.1⟩

theorem lit_eq_of_clauseL {s t : Solver} {r : Ref} (h : t.clauseL r = s.clauseL r) {k : Nat}
    (hk : k < (s.arena.size r).toNat) : t.arena.lit r k = s.arena.lit r k := by
  have hl : (t.clauseL r).length = (s.clauseL r).length := by rw [h]
  unfold clauseL at hl; simp at hl
  exact lit_eq_of_litsL_eq h (by omega)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- Large entries other than those of `R` are unchanged. -/
theorem LgRel.mem_ne {s t : Solver} {R : Ref} {uip w l1 : Lit} {F : List Lit} (h : LgRel s t R uip w l1 F)
    {l b : Lit} {r : Ref} (hr : r ≠ R) : WEntry.large b r ∈ t.entries l ↔ WEntry.large b r ∈ s.entries l := by
  rw [h.entries l]
  split
  · rw [mem_filter_keepRef]; exact ⟨fun h' => h'.1, fun h' => ⟨h', fun b' e => by cases e; exact hr rfl⟩⟩
  split
  · exact mem_map_setBlk_ne hr
  split
  · rw [List.mem_append]; simp [hr]
  · exact Iff.rfl

theorem LgRel.bin_iff {s t : Solver} {R : Ref} {uip w l1 : Lit} {F : List Lit} (h : LgRel s t R uip w l1 F)
    (a b : Lit) : t.BinWatched a b ↔ s.BinWatched a b := by
  unfold BinWatched
  rw [h.entries a]
  split
  · rw [mem_filter_keepRef]; exact ⟨fun h' => h'.1, fun h' => ⟨h', fun b' e => by cases e⟩⟩
  split
  · exact mem_map_setBlk_bin
  split
  · rw [List.mem_append]; simp
  · exact Iff.rfl

theorem LgRel.count_ne {s t : Solver} {R : Ref} {uip w l1 : Lit} {F : List Lit} (h : LgRel s t R uip w l1 F)
    {r : Ref} (hr : r ≠ R) (l : Lit) : countRef r (t.entries l) = countRef r (s.entries l) := by
  rw [h.entries l]
  split
  · exact countRef_filter_ne R r hr _
  split
  · exact countRef_map_setBlk R r l1 _
  split
  · rw [countRef_append]; simp [countRef, Ne.symm hr]
  · rfl

theorem LgRel.count_bin {s t : Solver} {R : Ref} {uip w l1 : Lit} {F : List Lit} (h : LgRel s t R uip w l1 F)
    (l y : Lit) : (t.entries l).count (.bin y) = (s.entries l).count (.bin y) := by
  rw [h.entries l]
  split
  · exact count_bin_filter_keepRef _ _ _
  split
  · exact count_bin_map_setBlk R l1 y _
  split
  · rw [List.count_append]; simp
  · rfl

/-- The watch structure after large strengthening. -/
theorem LgRel.ws {s t : Solver} {R : Ref} {uip w l1 : Lit} {F : List Lit} (h : LgRel s t R uip w l1 F)
    (hW : s.WatchStruct) (hR : s.LiveRef R) (huw : (uip = s.lit0 R ∧ w = s.lit1 R) ∨ (uip = s.lit1 R ∧ w = s.lit0 R))
    (hne : uip ≠ l1 ∧ w ≠ l1) (huw' : uip ≠ w) (hndF : (w :: F).Nodup)
    (hsub : ∀ x ∈ w :: F, x ∈ s.clauseL R) (hF2 : 2 ≤ F.length) : t.WatchStruct := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, _⟩ := lf_fields h.lf
  have _hfd := lf_frameDecision h.lf
  have hRr : R ∈ s.refsL := hR.1
  have hlive : ∀ x, t.LiveRef x ↔ s.LiveRef x := by
    intro x; unfold LiveRef
    rw [h.refs]
    exact ⟨fun ⟨a, b⟩ => ⟨a, by rw [← h.garb x a]; exact b⟩, fun ⟨a, b⟩ => ⟨a, by rw [h.garb x a]; exact b⟩⟩
  -- the entries of `R` in `s` are on the watch lists of `uip` and `w`
  have hRonly : ∀ l b, WEntry.large b R ∈ s.entries l → l = uip ∨ l = w := by
    intro l b hb
    obtain ⟨_, hh⟩ := hW.refOK l b R hb
    rcases (hh hR.2).1 with e | e <;> rcases huw with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp_all
  have hsz : (t.arena.size R).toNat = F.length + 1 := h.sizeR
  have hlit0 : t.lit0 R = w := h.lit0
  have hlit1 : t.lit1 R = l1 := h.lit1
  have hl1mem : l1 ∈ t.clauseL R := by rw [← hlit1]; exact lit_mem_litsL _ _ _ (by omega)
  have hwmem : w ∈ t.clauseL R := by rw [← hlit0]; exact lit_mem_litsL _ _ _ (by omega)
  have hlit0' : ∀ r, r ∈ s.refsL → r ≠ R → s.LiveRef r → t.lit0 r = s.lit0 r ∧ t.lit1 r = s.lit1 r := by
    intro r hr hne' hl
    have h3 := (hW.live r hl).1
    exact ⟨lit_eq_of_clauseL (h.cl r hr hne') (by omega), lit_eq_of_clauseL (h.cl r hr hne') (by omega)⟩
  refine ⟨h.words, fun l b r he => ?_, fun r hr => ?_, fun a b hab => ?_, by rw [f6]; exact hW.delayed,
    by rw [h.wsize, f12]; exact hW.watchesSize, by rw [f12]; exact hW.varsBound, binCnt_of_count h.count_bin hW.binCnt,
    fun l hl => by
      rw [f12] at hl
      have g := hW.live R hR
      have hv : ∀ x ∈ s.clauseL R, l ≠ x := fun x hx e => by
        subst e; have := validLit_lt (g.2.2.2.2.2.2 _ hx); omega
      have hm0 : s.lit0 R ∈ s.clauseL R := lit_mem_litsL _ _ _ (by have := g.1; omega)
      have hm1 : s.lit1 R ∈ s.clauseL R := lit_mem_litsL _ _ _ (by have := g.1; omega)
      have hu : l ≠ uip := by rcases huw with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rw [e1] <;> apply hv <;> assumption
      have hw' : l ≠ w := by rcases huw with ⟨_, e1⟩ | ⟨_, e1⟩ <;> rw [e1] <;> apply hv <;> assumption
      have hl1' : l ≠ l1 := hv l1 (hsub l1 (h.permR.mem_iff.mp hl1mem))
      rw [h.entries l, ite_eq_right hu, ite_eq_right hw', ite_eq_right hl1']; exact hW.high l hl⟩
  · -- entries point to clauses
    by_cases hr : r = R
    · subst hr
      refine ⟨by rw [h.refs]; exact hRr, fun _ => ?_⟩
      rw [h.entries l] at he
      split at he
      · rw [mem_filter_keepRef] at he; exact absurd rfl (he.2 b)
      rename_i e1
      split at he
      · rename_i e2; subst e2
        obtain ⟨hb, _⟩ := mem_map_setBlk_R.mp he
        exact ⟨Or.inl hlit0.symm, by rw [hb]; exact hl1mem⟩
      rename_i e2
      split at he
      · rename_i e3; subst e3
        rcases List.mem_append.mp he with he | he
        · rcases hRonly _ _ he with e | e
          · exact absurd e e1
          · exact absurd e e2
        · simp at he; rw [he]; exact ⟨Or.inr hlit1.symm, hwmem⟩
      · rcases hRonly _ _ he with e | e
        · exact absurd e e1
        · exact absurd e e2
    · obtain ⟨g1, g2⟩ := hW.refOK l b r ((h.mem_ne hr).mp he)
      refine ⟨by rw [h.refs]; exact g1, fun hg => ?_⟩
      have hg' : s.arena.garbage r = false := by rw [← h.garb r g1]; exact hg
      obtain ⟨g3, g4⟩ := g2 hg'
      obtain ⟨e0, e1⟩ := hlit0' r g1 hr ⟨g1, hg'⟩
      exact ⟨by rw [e0, e1]; exact g3, by rw [h.cl r g1 hr]; exact g4⟩
  · -- live clauses
    have hrs := (hlive r).mp hr
    by_cases e : r = R
    · subst e
      have hndt : (t.clauseL r).Nodup := h.permR.nodup_iff.mpr hndF
      refine ⟨by omega, hndt, by rw [h.searchedR]; decide, by rw [h.searchedR]; show 2 < (t.arena.size r).toNat; omega,
        ?_, ?_, fun x hx => ?_⟩
      · obtain ⟨_, _, _, _, c0, c1, _⟩ := hW.live r hrs
        rw [hlit0, h.entries w, ite_eq_right (Ne.symm huw'), ite_eq_left rfl, countRef_map_setBlk]
        rcases huw with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [b] <;> assumption
      · rw [hlit1, h.entries l1, ite_eq_right (Ne.symm hne.1), ite_eq_right (Ne.symm hne.2), ite_eq_left rfl,
          countRef_append]
        have h0 : countRef r (s.entries l1) = 0 := by
          apply Classical.byContradiction; intro hn
          obtain ⟨b, hb⟩ := countRef_pos_mem (Nat.pos_of_ne_zero hn)
          rcases hRonly _ _ hb with e' | e'
          · exact hne.1 e'.symm
          · exact hne.2 e'.symm
        rw [h0]; simp [countRef]
      · have hx' := hsub x (h.permR.subset hx)
        have := (hW.live r hrs).2.2.2.2.2.2 x hx'
        unfold ValidLit at *; rw [f12]; exact this
    · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hW.live r hrs
      obtain ⟨e1, e2⟩ := h.sz r hrs.1 e
      obtain ⟨e3, e4⟩ := hlit0' r hrs.1 e hrs
      refine ⟨by rw [e1]; exact g1, by rw [h.cl r hrs.1 e]; exact g2, by rw [e2]; exact g3, by rw [e2, e1]; exact g4,
        by rw [e3, h.count_ne e]; exact g5, by rw [e4, h.count_ne e]; exact g6, fun x hx => ?_⟩
      rw [h.cl r hrs.1 e] at hx
      have := g7 x hx; unfold ValidLit at *; rw [f12]; exact this
  · -- binary watches
    have hab' := (h.bin_iff a b).mp hab
    obtain ⟨g1, g2, g3, g4⟩ := hW.bin a b hab'
    exact ⟨(h.bin_iff b a).mpr g1, by unfold ValidLit at *; rw [f12]; exact g2, by unfold ValidLit at *; rw [f12]; exact g3, g4⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- Positions before the start of the last level were pushed on lower levels. -/
theorem pushLevel_lt_last {s : Solver} (hl : s.LevelOK) {L : Nat} (hlev : s.level.toNat = L) (hpos : 0 < L) {p : Nat}
    (hp : p < s.framesL[L - 1]!) : s.pushLevel p < L := by
  have hlen : s.framesL.length = L := by rw [hl.len, hlev]
  have hget : s.framesL[L - 1]! = s.framesL[L - 1]'(by omega) := getElem!_pos s.framesL (L - 1) (by omega)
  unfold pushLevel
  have hle := List.countP_le_length (p := (· ≤ p)) (l := s.framesL)
  rw [hlen] at hle
  apply Nat.lt_of_le_of_ne hle
  intro e
  rw [← hlen] at e
  have hall := List.countP_eq_length.mp e
  have := hall _ (List.getElem_mem (by omega : L - 1 < s.framesL.length))
  rw [hget] at hp
  simp at this; omega

/-- A false literal of the current level is not propagated before the start of the level. -/
theorem not_propFalse_last {s : Solver} (hl : s.LevelOK) (hc : s.Core) {L : Nat} (hlev : s.level.toNat = L)
    (hpos : 0 < L) {x : Lit} (hx : s.lvl x = L) (k : Nat) : ¬ s.PropFalseAt (s.framesL[L - 1]!) x k := by
  rintro ⟨_, ⟨q, hq, hqP, _⟩ | ⟨_, h0, _⟩⟩
  · have := hl.pushLe q _ hq
    have h2 := pushLevel_lt_last hl hlev hpos hqP
    rw [hc.lvlVar, hx] at this; omega
  · omega

/-- A literal propagated false before the start of the current level `L` has a push level below `L`. -/
theorem propFalse_last_lt {s : Solver} (hl : s.LevelOK) {L : Nat} (hlev : s.level.toNat = L) (hpos : 0 < L)
    {x : Lit} {k : Nat} (h : s.PropFalseAt (s.framesL[L - 1]!) x k) : k < L := by
  obtain ⟨_, ⟨q, _, hqP, hk⟩ | ⟨_, _, hk⟩⟩ := h
  · rw [hk]; exact pushLevel_lt_last hl hlev hpos hqP
  · omega

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The fields that strengthening keeps. -/
structure OFr (t s : Solver) : Prop where
  asg : t.asg = s.asg
  level : t.level = s.level
  frameTrail : t.frameTrail = s.frameTrail
  propagate : t.propagate = s.propagate
  delayed : t.delayed = s.delayed
  marks : t.marks = s.marks
  ll : t.lastLearned = s.lastLearned
  queue : t.queue = s.queue
  scores : t.scores = s.scores
  stable : t.stable = s.stable
  vars : t.vars = s.vars
  options : t.options = s.options
  watching : t.watching = s.watching
  clause : t.clause = s.clause
  analyzed : t.analyzed = s.analyzed
  inconsistent : t.inconsistent = s.inconsistent
  overflowed : t.overflowed = s.overflowed
  outOfResources : t.outOfResources = s.outOfResources
  probing : t.probing = s.probing
  importLit : t.importLit = s.importLit
  importBits : t.importBits = s.importBits
  notPorted : t.notPorted = s.notPorted
  removable : t.removable = s.removable
  poisoned : t.poisoned = s.poisoned
  shrinkable : t.shrinkable = s.shrinkable
  minimize : t.minimize = s.minimize
  levels : t.levels = s.levels
  frameUsed : t.frameUsed = s.frameUsed
  resolventSize : t.resolventSize = s.resolventSize
  exportMap : t.exportMap = s.exportMap
  units : t.units = s.units
  frameDecision : t.frameDecision = s.frameDecision
  extend : t.extend = s.extend
  extended : t.extended = s.extended
  eliminated : t.eliminated = s.eliminated
  etrail : t.etrail = s.etrail

theorem lfTuple_li {s t : Solver} (h : lfTuple t = lfTuple s) : LKey t = LKey s := by
  unfold lfTuple at h; simp only [Prod.mk.injEq] at h; exact anaSide_li h.2.1

theorem OFr.of_lf {s t : Solver} (h : lfTuple t = lfTuple s) : OFr t s := by
  unfold lfTuple anaSide at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, _, _, a16, a17, a18, a19, a20, a21, a22, a23,
    a24, _⟩, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, a18, a8, a11, a1, a2, a9, a10, a13, a12, a16, a17, a19, a3, a4,
    a5, a6, a7, h12, h13, a20, h14, h15, a21, a22, a23, a24⟩

theorem OFr.trans {a b c : Solver} (h1 : OFr a b) (h2 : OFr b c) : OFr a c :=
  ⟨h1.asg.trans h2.asg, h1.level.trans h2.level, h1.frameTrail.trans h2.frameTrail, h1.propagate.trans h2.propagate,
   h1.delayed.trans h2.delayed, h1.marks.trans h2.marks, h1.ll.trans h2.ll, h1.queue.trans h2.queue,
   h1.scores.trans h2.scores, h1.stable.trans h2.stable, h1.vars.trans h2.vars, h1.options.trans h2.options,
   h1.watching.trans h2.watching, h1.clause.trans h2.clause, h1.analyzed.trans h2.analyzed,
   h1.inconsistent.trans h2.inconsistent, h1.overflowed.trans h2.overflowed, h1.outOfResources.trans h2.outOfResources,
   h1.probing.trans h2.probing, h1.importLit.trans h2.importLit, h1.importBits.trans h2.importBits,
   h1.notPorted.trans h2.notPorted, h1.removable.trans h2.removable, h1.poisoned.trans h2.poisoned,
   h1.shrinkable.trans h2.shrinkable, h1.minimize.trans h2.minimize, h1.levels.trans h2.levels,
   h1.frameUsed.trans h2.frameUsed, h1.resolventSize.trans h2.resolventSize, h1.exportMap.trans h2.exportMap,
   h1.units.trans h2.units, h1.frameDecision.trans h2.frameDecision, h1.extend.trans h2.extend,
   h1.extended.trans h2.extended, h1.eliminated.trans h2.eliminated, h1.etrail.trans h2.etrail⟩

/-- The state after strengthening, as a precondition for the next analysis round. -/
structure ONext (Φ : (Nat → Bool) → Prop) (s t : Solver) (c : CRef) (L : Nat) : Prop where
  inv : SInvA Φ t
  stale : StaleOK t
  stp : StaleC t c
  conflict : ConflictOK t t c
  invP : ∀ d, t.InDB d → t.InvSAt (t.framesL[L - 1]!) d
  fr : OFr t s
  refs : t.refsL = s.refsL
  mono : IrrMono s t
  act : ActInv s → ActInv t
  x : XInv s → XInv t

/-- The invariants after large strengthening of the reason of `uip`. -/
theorem large_next {Φ : (Nat → Bool) → Prop} {s : Solver} {L P p : Nat} {uip : Lit}
    (hs : SInvA Φ s) (hst : StaleOK s) (hP : StaleP s P)
    (hinvP : ∀ d, s.InDB d → s.InvSAt (s.framesL[L - 1]!) d)
    (hlev : s.level.toNat = L) (hL2 : 2 ≤ L) (hp : s.trailL[p]? = some uip) (hpP : p < P)
    (hul : s.lvl uip = L) (hbin : s.binOf uip = false) (hlive : s.LiveRef (s.reasonOf uip))
    (hwatch : uip ∈ (s.clauseL (s.reasonOf uip)).take 2)
    (hante : ∀ x ∈ s.clauseL (s.reasonOf uip), x ≠ uip → s.Ante uip x)
    (himp : Implied Φ (antL s uip)) (hbig : 3 ≤ (antL s uip).length) (hhasL : ∃ y ∈ antL s uip, s.lvl y = L) :
    ONext Φ s (s.largeOnTheFlyStrengthen (s.reasonOf uip) uip) (.large (s.reasonOf uip)) L ∧
    (∀ x ∈ (s.largeOnTheFlyStrengthen (s.reasonOf uip) uip).clauseL (s.reasonOf uip),
      x ∈ antL s uip ∨ (s.IsFalse x ∧ s.lvl x = 0)) ∧
    (s.largeOnTheFlyStrengthen (s.reasonOf uip) uip).arena.redundant (s.reasonOf uip) =
      s.arena.redundant (s.reasonOf uip) ∧
    (∀ x ∈ s.refsL, x ≠ s.reasonOf uip → ((s.largeOnTheFlyStrengthen (s.reasonOf uip) uip).LiveRef x ↔ s.LiveRef x) ∧
      (s.largeOnTheFlyStrengthen (s.reasonOf uip) uip).clauseL x = s.clauseL x) := by
  generalize hR : s.reasonOf uip = R at hlive hwatch hante himp hbig hhasL ⊢
  have hantL : antL s uip = (s.clauseL R).filter (fun x => x != uip && s.lvl x != 0) := by
    unfold antL; rw [hR]
  have hb : DBase Φ s L := ⟨hs, hlev, by omega⟩
  have huT : s.IsTrue uip := hs.core.trailTrue _ (List.mem_of_getElem? hp)
  obtain ⟨g1, g2, _, _, _, _, g7⟩ := hs.ws.live R hlive
  have hw01 : uip = s.arena.lit R 0 ∨ uip = s.arena.lit R 1 := lit_eq_of_mem_take2 (by omega) hwatch
  generalize hn : (s.arena.size R).toNat = n at g1
  generalize hwd : (if s.arena.lit R 0 = uip then s.arena.lit R 1 else s.arena.lit R 0) = w
  generalize hFd : ofl s R 2 n = F
  -- the kept literals contain the antecedents
  have hlv' : ∀ x, s.level' x ≠ 0 ↔ s.lvl x ≠ 0 := by
    intro x; unfold lvl level'; constructor
    · intro h e; apply h; exact UInt32.toNat_inj.mp (by simpa using e)
    · intro h e; apply h; rw [e]; rfl
  obtain ⟨k1, k2, k3, k4, k5⟩ := large_lits g2 hn (by omega) hw01 hwd.symm
  rw [hFd] at k1 k2 k3 k4
  have hAsub : ∀ x ∈ antL s uip, x ∈ w :: F := by
    intro x hx; rw [hantL] at hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
    exact k4 x h1 h2.1 ((hlv' x).mpr h2.2)
  have hF2 : 2 ≤ F.length := by
    have := List.Nodup.length_le_of_subset (antL_nodup hs (by rw [hR]; exact hlive)) hAsub
    simp at this; omega
  obtain ⟨H, _, _, _, _, hl1F⟩ := large_rel hs.ws hs.layout hlive hwatch hn hwd.symm hFd.symm hF2
  generalize hl1d : (s.largeOnTheFlyStrengthen R uip).arena.lit R 1 = l1 at H hl1F
  generalize htd : s.largeOnTheFlyStrengthen R uip = t at H hl1d ⊢
  obtain ⟨f1, _, f3, f4, f5, _, _, _, f9, f10, f11, f12, _, _, _, _⟩ := lf_fields H.lf
  have _hfd := lf_frameDecision H.lf
  have _hfu := lf_frameUsed H.lf
  have _hlvs := lf_levels H.lf
  -- basic facts
  have huw : uip ≠ w := fun e => k2 (by rw [e]; exact List.mem_cons_self ..)
  have hul1 : uip ≠ l1 := fun e => k2 (by rw [e]; exact List.mem_cons_of_mem _ hl1F)
  have hwl1 : w ≠ l1 := fun e => (List.nodup_cons.mp k1).1 (by rw [e]; exact hl1F)
  have huw2 : (uip = s.lit0 R ∧ w = s.lit1 R) ∨ (uip = s.lit1 R ∧ w = s.lit0 R) := by
    rcases k5 with e | e <;> rcases hw01 with e' | e'
    · exact absurd (e'.trans e.symm) huw
    · exact Or.inr ⟨e', e⟩
    · exact Or.inl ⟨e', e⟩
    · exact absurd (e'.trans e.symm) huw
  have hWt : t.WatchStruct := H.ws hs.ws hlive huw2 ⟨hul1, hwl1⟩ huw k1 k3 hF2
  have hRr : R ∈ s.refsL := hlive.1
  have hlive' : ∀ x, t.LiveRef x ↔ s.LiveRef x := by
    intro x; unfold LiveRef
    rw [H.refs]
    exact ⟨fun ⟨a, b⟩ => ⟨a, by rw [← H.garb x a]; exact b⟩, fun ⟨a, b⟩ => ⟨a, by rw [H.garb x a]; exact b⟩⟩
  have hliveR : t.LiveRef R := (hlive' R).mpr hlive
  have hmemR : ∀ x, x ∈ t.clauseL R ↔ x ∈ w :: F := fun x => H.permR.mem_iff
  have hDsub : ∀ x ∈ t.clauseL R, x ∈ s.clauseL R ∧ x ≠ uip := by
    intro x hx
    have hx' := (hmemR x).mp hx
    exact ⟨k3 x hx', fun e => k2 (e ▸ hx')⟩
  have eT : t.IsTrue = s.IsTrue := by funext l; simp [IsTrue, f1]
  have eF : t.IsFalse = s.IsFalse := by funext l; simp [IsFalse, f1]
  have eL : t.lvl = s.lvl := by funext l; simp [lvl, f1]
  have eTr : t.trailL = s.trailL := by simp [trailL, f1]
  have eRo : t.reasonOf = s.reasonOf := by funext l; simp [reasonOf, reasonIdx, f1]
  have eB : t.binOf = s.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, f1]
  have eA : ∀ l x, t.Ante l x ↔ s.Ante l x := fun l x => ante_congr f1
  have eFr : t.framesL = s.framesL := by unfold framesL; rw [f4]
  have hInDB : ∀ d, t.InDB d → d = t.clauseL R ∨ s.InDB d := by
    intro d hd
    rcases (inDB_iff _ _).mp hd with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · by_cases e : r = R
      · subst e; exact Or.inl rfl
      · right; have hr' := (hlive' r).mp hr
        exact (inDB_iff _ _).mpr (Or.inl ⟨r, hr', H.cl r hr'.1 e⟩)
    · exact Or.inr ((inDB_iff _ _).mpr (Or.inr ⟨a, b, (H.bin_iff a b).mp hab, rfl⟩))
  have hInDB' : ∀ d, s.InDB d → d = s.clauseL R ∨ t.InDB d := by
    intro d hd
    rcases (inDB_iff _ _).mp hd with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · by_cases e : r = R
      · subst e; exact Or.inl rfl
      · right
        exact (inDB_iff _ _).mpr (Or.inl ⟨r, (hlive' r).mpr hr, (H.cl r hr.1 e).symm⟩)
    · exact Or.inr ((inDB_iff _ _).mpr (Or.inr ⟨a, b, (H.bin_iff a b).mpr hab, rfl⟩))
  have hDB : t.InDB (t.clauseL R) := (inDB_iff _ _).mpr (Or.inl ⟨R, hliveR, rfl⟩)
  have hl1memt : l1 ∈ t.clauseL R := (hmemR l1).mpr (List.mem_cons_of_mem _ hl1F)
  -- a strict reason other than the one of `uip` is not `R`
  have hneR : ∀ l, s.IsTrue l → l ≠ uip → (∀ x ∈ s.clauseL (s.reasonOf l), x ≠ l → s.Ante l x) →
      s.reasonOf l ≠ R := by
    intro l _ hne hA e
    rw [e] at hA
    have := (hA uip (List.mem_of_mem_take hwatch) (Ne.symm hne)).1
    exact (hs.core.valCons uip).2 ⟨huT, this⟩
  -- strict reasons transfer
  have hRA : ∀ l, s.IsTrue l → l ≠ uip → s.ReasonAt l → t.ReasonAt l := by
    intro l htl hne hr
    unfold ReasonAt at *
    rw [eRo, eB]
    rcases hr with e | ⟨b1, b3, b5⟩ | ⟨b1, b2, b3, b4, b6⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨b1, (eA _ _).mpr b3, by rw [eL]; exact b5.1, by rw [eL]; exact b5.2⟩)
    · have hne' := hneR l htl hne b4
      refine Or.inr (Or.inr ⟨b1, (hlive' _).mpr b2, by rw [H.cl _ b2.1 hne']; exact b3, fun x hx hxl => ?_,
        tight_of_lvl (congrFun eL) (fun x hx => by rw [H.cl _ b2.1 hne']; exact hx) b6⟩)
      rw [H.cl _ b2.1 hne'] at hx
      exact (eA _ _).mpr (b4 x hx hxl)
  -- the invariant
  have hinvA : SInvA Φ t := by
    refine ⟨core_congr f1 f12 hs.core, levelOK_congr f1 f3 f4 f5 hs.levelOK, hWt, H.layout, fun l htl hll => ?_,
      rootImplied_transfer f1 hs.roots, ?_, fun d hd => ?_, hs.binImp.congr f1⟩
    · rw [eT] at htl; rw [eL] at hll
      unfold ReasonAtA
      rw [eRo, eB]
      by_cases e : l = uip
      · subst e
        rw [hR]
        refine Or.inr (Or.inr ⟨hbin, by rw [H.refs]; exact hRr, ⟨t.clauseL R, hDB, fun x hx => Or.inr (Or.inl hx)⟩,
          fun x hx hne => (eA _ _).mpr (hante x (hDsub x hx).1 hne), ?_⟩)
        -- the strengthened reason keeps a literal of `uip`'s level
        obtain ⟨y, hy, hyl⟩ := hhasL
        have h2 := (List.mem_filter.mp (by rw [← hantL]; exact hy)).2
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
        exact ⟨y, (hmemR y).mpr (hAsub y hy), h2.1, by rw [eL, hyl, hul]⟩
      · rcases hs.reasons l htl hll with e1 | e1 | ⟨b1, b2, ⟨d, hd, hdp⟩, b4, b6⟩
        · exact Or.inl e1
        · exact Or.inr (Or.inl ⟨e1.1, (eA _ _).mpr e1.2.1, by rw [eL]; exact e1.2.2.1, by rw [eL]; exact e1.2.2.2⟩)
        · have hne' := hneR l htl e b4
          have hcl' := H.cl _ b2 hne'
          refine Or.inr (Or.inr ⟨b1, by rw [H.refs]; exact b2, ?_, fun x hx hxl => ?_,
            tight_of_lvl (congrFun eL) (fun x hx => by rw [hcl']; exact hx) b6⟩)
          · rcases hInDB' d hd with rfl | hd'
            · refine ⟨t.clauseL R, hDB, fun x hx => ?_⟩
              rcases hdp x (hDsub x hx).1 with h1 | h1 | h1
              · exact Or.inl h1
              · exact Or.inr (Or.inl (by rw [hcl']; exact h1))
              · exact Or.inr (Or.inr (by rw [eF, eL]; exact h1))
            · refine ⟨d, hd', fun x hx => ?_⟩
              rcases hdp x hx with h1 | h1 | h1
              · exact Or.inl h1
              · exact Or.inr (Or.inl (by rw [hcl']; exact h1))
              · exact Or.inr (Or.inr (by rw [eF, eL]; exact h1))
          · rw [hcl'] at hx; exact (eA _ _).mpr (b4 x hx hxl)
    · have := hs.rsizes; unfold ReasonSizes at *; rw [f1, f12, eTr]; exact this
    · rcases hInDB d hd with rfl | hd'
      · exact himp.perm (fun x hx => (hmemR x).mpr (hAsub x hx))
      · exact hs.db d hd'
  -- stale literals
  have hstale : StaleOK t := by
    intro l htl hll hn'
    rw [eT] at htl; rw [eL] at hll ⊢; rw [f3]
    by_cases e : l = uip
    · subst e; rw [hul, hlev]; exact ⟨rfl, hL2⟩
    · exact hst l htl hll (fun h' => hn' (hRA l htl e h'))
  have hstp : StaleC t (.large R) := by
    refine ⟨p, fun l htl hll hn' q hq => ?_, fun k hk hl0 hlL => ?_⟩
    · rw [eT] at htl; rw [eL] at hll; rw [eTr] at hq
      by_cases e : l = uip
      · subst e; have := nodup_pos_unique hb.trail_nodup hq hp; omega
      · have := hP l htl hll (fun h' => hn' (hRA l htl e h')) q hq; omega
    · have hk' : k < (t.arena.size R).toNat := hk
      have hx := lit_mem_litsL t.arena R k hk'
      have hxs := hDsub _ hx
      have hax := hante _ hxs.1 hxs.2
      rw [eL] at hl0
      obtain ⟨q, hq, hqx⟩ := hb.ante_before hp hax hl0
      exact ⟨q, hq, by rw [eTr]; exact hqx⟩
  have hconf : ConflictOK t t (.large R) := ⟨hliveR, fun x hx => by
    rw [eF]; exact (hante x (hDsub x hx).1 (hDsub x hx).2).1⟩
  -- the watch invariant at the start of the conflict level
  have hinvP' : ∀ d, t.InDB d → t.InvSAt (t.framesL[L - 1]!) d := by
    intro d hd
    have hlvt : t.level.toNat = L := by rw [f3, hlev]
    rcases hInDB d hd with rfl | hd'
    · have hc := core_congr f1 f12 hs.core
      have hlo := levelOK_congr f1 f3 f4 f5 hs.levelOK
      refine ⟨fun w0' w1' rest heq kk0 kk1 h0 h1 => ?_, fun w0' w1' rest hab k hp0 hl => ?_,
        fun w0' w1' z rest hab k hp0 hl => ?_⟩
      · exfalso
        obtain ⟨e0, e1⟩ := litsL_cons2 heq
        rw [H.lit0] at e0; rw [H.lit1] at e1
        subst e0; subst e1
        obtain ⟨y, hy, hyL⟩ := hhasL
        rcases List.mem_cons.mp (hAsub y hy) with e | e
        · subst e
          exact not_propFalse_last hlo hc hlvt (by omega) (by rw [eL]; exact hyL) kk0 h0
        · obtain ⟨j, hj, hjy⟩ := mem_litsL_iff.mp (H.permR.mem_iff.mpr (List.mem_cons_of_mem _ e))
          have hj1 : 1 ≤ j := by
            apply Nat.pos_of_ne_zero; intro hj0; subst hj0
            rw [H.lit0] at hjy; subst hjy; exact (List.nodup_cons.mp k1).1 e
          have hlev1 := H.levR j hj1 (by rw [← H.sizeR]; exact hj)
          rw [hjy] at hlev1
          have hf1 : s.IsFalse l1 := (hante _ (hDsub _ hl1memt).1 (hDsub _ hl1memt).2).1
          have hle1 := hb.lvl_le hf1
          have : s.lvl l1 = L := by
            have h1' : s.lvl y ≤ s.lvl l1 := by unfold lvl level' at *; exact UInt32.le_iff_toNat_le.mp hlev1
            omega
          exact not_propFalse_last hlo hc hlvt (by omega) (by rw [eL]; exact this) kk1 h1
      · -- the second watch is not a root literal: `antL` has a literal other than `w`
        exfalso
        obtain ⟨_, e1⟩ := litsL_cons2 hab
        rw [H.lit1] at e1; subst e1
        obtain ⟨y, hy, hyw⟩ : ∃ y ∈ antL s uip, y ≠ w := by
          refine Classical.byContradiction fun hno => ?_
          have hnd := antL_nodup hs (by rw [hR]; exact hlive)
          have hsub : antL s uip ⊆ [w] := fun y hy => by
            by_cases e : y = w
            · simp [e]
            · exact absurd ⟨y, hy, e⟩ hno
          have := List.Nodup.length_le_of_subset hnd hsub
          simp at this; omega
        have hyF : y ∈ F := (List.mem_cons.mp (hAsub y hy)).resolve_left hyw
        obtain ⟨j, hj, hjy⟩ := mem_litsL_iff.mp (H.permR.mem_iff.mpr (List.mem_cons_of_mem _ hyF))
        have hj1 : 1 ≤ j := by
          apply Nat.pos_of_ne_zero; intro hj0; subst hj0
          rw [H.lit0] at hjy; exact hyw hjy.symm
        have hlev1 := H.levR j hj1 (by rw [← H.sizeR]; exact hj)
        rw [hjy] at hlev1
        have hy0 : s.lvl y ≠ 0 := by
          have h2 := (List.mem_filter.mp (by rw [← hantL]; exact hy)).2
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2; exact h2.2
        have h1' : s.lvl y ≤ s.lvl l1 := by unfold lvl level' at *; exact UInt32.le_iff_toNat_le.mp hlev1
        rw [eL] at hl; omega
      · -- the first watch `w` is not a propagated root literal: in `s` it watches the reason of `uip`
        exfalso
        obtain ⟨e0, _⟩ := litsL_cons2 hab
        rw [H.lit0] at e0; subst e0
        have hk := propFalse_last_lt hlo hlvt (by omega) hp0
        have hRt : t.InvSAt (t.framesL[L - 1]!) (s.clauseL R) := by
          rw [eFr, invSAt_congr f1 f4]; exact hinvP _ ((inDB_iff _ _).mpr (Or.inl ⟨R, hlive, rfl⟩))
        obtain ⟨x0, x1, x2, rs, hv⟩ : ∃ x0 x1 x2 rs, s.clauseL R = x0 :: x1 :: x2 :: rs := by
          have hlen : 3 ≤ (s.clauseL R).length := by rw [clauseL_eq_litsL, length_litsL, hn]; exact g1
          rcases hv : s.clauseL R with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rs⟩⟩⟩
          · rw [hv] at hlen; simp at hlen
          · rw [hv] at hlen; simp at hlen
          · rw [hv] at hlen; simp at hlen
          · exact ⟨x0, x1, x2, rs, rfl⟩
        obtain ⟨e0', e1'⟩ := litsL_cons2 hv
        have hw : w = x0 ∨ w = x1 := by
          rw [← hwd]; split
          · right; exact e1'
          · left; exact e0'
        obtain ⟨t0, ht0, ht0T, ht0l⟩ := hRt.rootWatch hv hw hp0 hl
        by_cases e : t0 = uip
        · subst e; rw [eL, hul] at ht0l; omega
        · have hf := (hante t0 ht0 e).1
          rw [eT] at ht0T
          exact (hs.core.valCons t0).2 ⟨ht0T, hf⟩
    · rw [eFr, invSAt_congr f1 f4]; exact hinvP d hd'
  refine ⟨⟨hinvA, hstale, hstp, hconf, hinvP', OFr.of_lf H.lf, H.refs, ?_, fun ha => ?_, fun hx => ?_⟩, fun x hx => ?_,
    H.red R hRr,
    fun x hx hne => ⟨hlive' x, H.cl x hx hne⟩⟩
  · apply IrrMono.of_large
    · intro r hr hred
      by_cases e : r = R
      · subst e; exact ⟨hliveR, by rw [H.red _ hr.1]; exact hred, fun x hx => (hDsub x hx).1⟩
      · exact ⟨(hlive' r).mpr hr, by rw [H.red _ hr.1]; exact hred, fun x hx => by rw [H.cl r hr.1 e] at hx; exact hx⟩
    · intro a b hab; exact (H.bin_iff a b).mpr hab
    · intro l hl; unfold RootTrue IsTrue lvl at *; rw [f1]; exact hl
  · refine ha.of_mem H.act f1 f12 f9 f10 f11 H.fx (lfTuple_ukey H.lf) (fun c hc x hx => Or.inl ?_)
    rcases hInDB c hc with rfl | hc'
    · exact ⟨_, (inDB_iff _ _).mpr (Or.inl ⟨R, hlive, rfl⟩), (hDsub x hx).1⟩
    · exact ⟨c, hc', hx⟩
  · refine hx.of_new (lfTuple_li H.lf) (fun r hr => ⟨(hlive' r).mp hr, H.red _ ((hlive' r).mp hr).1⟩)
      (fun x hx => by rw [H.refs]; exact hx) (fun d hd => ?_) (fun r hr => H.rsn _ ((hlive' r).mp hr).1)
    · rcases hInDB d hd with rfl | hd'
      · exact Or.inr ((hx.taut R hlive).sub (fun y hy => (hDsub y hy).1))
      · exact Or.inl hd'
  · have hxs := hDsub x hx
    have hax := hante x hxs.1 hxs.2
    by_cases h0 : s.lvl x = 0
    · exact Or.inr ⟨hax.1, h0⟩
    · left; rw [hantL]; exact List.mem_filter.mpr ⟨hxs.1, by simp [hxs.2, h0]⟩

end Solver
end LeanKissat
