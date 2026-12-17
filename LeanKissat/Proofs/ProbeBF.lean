import LeanKissat.Proofs.ProbeRounds
import LeanKissat.Proofs.PropSpec
import LeanKissat.Proofs.SubstTrace
import LeanKissat.Proofs.Walk
import LeanKissat.Proofs.PropG
import LeanKissat.Proofs.SubstProp
import LeanKissat.Proofs.AssignSInv
import LeanKissat.Proofs.SubstRoundSpec
import LeanKissat.Proofs.ProbeTransitive

/-!
# Binary watches before large watches (`large_clauses_watched_after_binary_clauses`)
-/

namespace LeanKissat
namespace Solver

/-- Binary words before non-binary words. -/
def BFL (L : List UInt32) : Prop := L.Pairwise (fun a b => watchIsBinary a = false → watchIsBinary b = false)

theorem bfl_iff_map (L : List UInt32) :
    BFL L ↔ (L.map watchIsBinary).Pairwise (fun a b => a = false → b = false) := by
  unfold BFL; rw [List.pairwise_map]

theorem BFL.sublist {L M : List UInt32} (h : BFL M) (hs : L.Sublist M) : BFL L := List.Pairwise.sublist hs h

theorem bfl_nb : ∀ {M : List UInt32}, (∀ x ∈ M, watchIsBinary x = false) → BFL M
  | [], _ => List.Pairwise.nil
  | _ :: _, hM => List.Pairwise.cons (fun b hb _ => hM b (List.mem_cons_of_mem _ hb))
      (bfl_nb (fun y hy => hM y (List.mem_cons_of_mem _ hy)))

theorem BFL.append_nb {L M : List UInt32} (h : BFL L) (hM : ∀ x ∈ M, watchIsBinary x = false) : BFL (L ++ M) := by
  unfold BFL at *; rw [List.pairwise_append]
  exact ⟨h, bfl_nb hM, fun _ _ b hb _ => hM b hb⟩

theorem BFL.set_same {L : List UInt32} (h : BFL L) (q : Nat) (v : UInt32)
    (hq : ∀ hq : q < L.length, watchIsBinary v = watchIsBinary L[q]) : BFL (L.set q v) := by
  rw [bfl_iff_map] at *; rw [List.map_set]
  by_cases hq' : q < L.length
  · have e : (L.map watchIsBinary).set q (watchIsBinary v) = L.map watchIsBinary := by
      rw [hq hq']
      have : watchIsBinary L[q] = (L.map watchIsBinary)[q]'(by simpa using hq') := by simp
      rw [this, List.set_getElem_self]
    rw [e]; exact h
  · rw [List.set_eq_of_length_le (by simp; omega)]; exact h

theorem nb_mask (x : UInt32) : watchIsBinary (x &&& 0x7FFFFFFF) = false := by
  simp only [watchIsBinary, WATCH_BINARY_BIT, bne_eq_false_iff_eq]; bv_k

theorem nb_zero : watchIsBinary 0 = false := by decide

theorem blocking_mask (o : Lit) : watchIsBinary (blockingWatch o) = false := nb_mask o

theorem large_mask (r : Ref) : watchIsBinary (largeWatch r) = false := nb_mask r

/-! ### The watch loop of propagation -/

/-- The words kept so far and the words still to visit of the watch loop keep binaries first. -/
def PBF (ws : WVec) (p q : Nat) : Prop := q ≤ p ∧ BFL (ws.data.toList.take q ++ ws.data.toList.drop p)

theorem wl_getElem (ws : WVec) (p : Nat) (hp : p < ws.size) :
    ws[p] = ws.data.toList[p]'(by simpa [WVec.size] using hp) := by
  simp only [Array.getElem_toList]; rfl

theorem pbf_bin {ws : WVec} {p q : Nat} (h : PBF ws p q) (hp : p < ws.size) :
    PBF (ws.set! q ws[p]) (p + 1) (q + 1) := by
  obtain ⟨hqp, hb⟩ := h
  have hpl : p < ws.data.toList.length := by simpa [WVec.size] using hp
  refine ⟨by omega, ?_⟩
  rw [WVec.toList_set!, list_set_take_drop _ _ _ _ hqp (by omega), wl_getElem ws p hp]
  rw [List.drop_eq_getElem_cons hpl] at hb
  simpa using hb

theorem wget_lt (ws : WVec) (i : Nat) (h : i < ws.data.toList.length) : ws.get! i = ws.data.toList[i] := by
  simp only [WVec.get!, Array.getElem!_eq_getD, Array.getD]
  rw [dite_eq_left (by simpa using h)]
  simp

theorem wget_ge (ws : WVec) (i : Nat) (h : ¬ i < ws.data.toList.length) : ws.get! i = 0 := by
  simp only [WVec.get!, Array.getElem!_eq_getD, Array.getD]
  rw [dite_eq_right (by simpa using h)]; rfl

theorem pbf_keep {ws : WVec} {p q : Nat} (h : PBF ws p q) (hp : p < ws.size) :
    PBF ((ws.set! q ws[p]).set! (q + 1) (ws.get! (p + 1))) (p + 2) (q + 2) := by
  obtain ⟨hqp, hb⟩ := h
  have hpl : p < ws.data.toList.length := by simpa [WVec.size] using hp
  refine ⟨by omega, ?_⟩
  rw [WVec.toList_set!, WVec.toList_set!, wl_getElem ws p hp]
  by_cases hq1 : q + 1 < ws.data.toList.length
  · rw [list_set2_take _ _ _ _ hq1, List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
    by_cases hp1 : p + 1 < ws.data.toList.length
    · rw [wget_lt ws (p + 1) hp1]
      rw [List.drop_eq_getElem_cons hpl, List.drop_eq_getElem_cons hp1] at hb
      simpa using hb
    · rw [wget_ge ws (p + 1) hp1, List.drop_eq_nil_of_le (by omega), List.append_nil]
      have e : ws.data.toList.drop p = [ws.data.toList[p]] := by
        rw [List.drop_eq_getElem_cons hpl, List.drop_eq_nil_of_le (by omega)]
      rw [e] at hb
      have := hb.append_nb (M := [0]) (by simp [nb_zero])
      simpa using this
  · have hqe : q = p := by omega
    subst hqe
    rw [List.set_eq_of_length_le (by simp only [List.length_set]; omega), List.set_getElem_self,
      List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
    rw [← List.take_append_drop q ws.data.toList]; exact hb

theorem pbf_drop {ws : WVec} {p q : Nat} (h : PBF ws p q) (x y : UInt32) :
    PBF ((ws.set! q x).set! (q + 1) y) (p + 2) q := by
  obtain ⟨hqp, hb⟩ := h
  refine ⟨by omega, ?_⟩
  rw [WVec.toList_set!, WVec.toList_set!, List.take_set_of_le (by omega), List.take_set_of_le (by omega),
    List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
  exact hb.sublist (List.Sublist.append_left (List.drop_sublist_drop_left _ (by omega)) _)

theorem pbf_reblock {ws : WVec} {p q : Nat} (h : PBF ws p q) (hp : p < ws.size) (hb : watchIsBinary ws[p] = false)
    (o : Lit) :
    PBF (((ws.set! q ws[p]).set! (q + 1) (ws.get! (p + 1))).set! q (blockingWatch o)) (p + 2) (q + 2) := by
  obtain ⟨k1, k2⟩ := pbf_keep h hp
  refine ⟨k1, ?_⟩
  have hpl : p < ws.data.toList.length := by simpa [WVec.size] using hp
  have hqW : q < ((ws.set! q ws[p]).set! (q + 1) (ws.get! (p + 1))).data.toList.length := by
    rw [WVec.toList_set!, WVec.toList_set!]; simp only [List.length_set]; omega
  have hWq : ((ws.set! q ws[p]).set! (q + 1) (ws.get! (p + 1))).data.toList[q] = ws[p] := by
    simp only [WVec.toList_set!]
    rw [List.getElem_set_ne (by omega), List.getElem_set_self]
  generalize (ws.set! q ws[p]).set! (q + 1) (ws.get! (p + 1)) = W at k2 hqW hWq
  rw [WVec.toList_set!, List.take_set, List.drop_set_of_lt (by omega),
    ← List.set_append_left _ _ (by simp only [List.length_take]; omega)]
  refine k2.set_same q _ (fun hq => ?_)
  rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take, hWq, blocking_mask]
  exact hb.symm


theorem propLoop_bf (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32)
    (notLit : Lit) (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec)
    (s : Solver) (ticks : UInt64) (res : Option CRef) (h : PBF ws p q) :
    PBF (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).ws
      (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).p
      (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).q := by
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | exact h
    | (rename_i ih; apply ih; first
        | exact pbf_bin h ‹_›
        | exact pbf_keep h ‹_›
        | (simp +zetaDelta only [Nat.add_sub_cancel]; exact pbf_drop h _ _)
        | (simp +zetaDelta only [Nat.add_sub_cancel]; exact pbf_reblock h ‹_› (by simpa using ‹¬ watchIsBinary _ = true›) _))


/-- The watch lists of the first `n` literals keep binaries first. -/
def AllBF (n : Nat) (wss : Array WVec) : Prop := ∀ j : Nat, j < n → BFL (wss[j]! : WVec).data.toList

theorem bfl_nil : BFL [] := List.Pairwise.nil

theorem AllBF.set {n : Nat} {wss : Array WVec} (h : AllBF n wss) (i : Nat) {ws : WVec} (hb : BFL ws.data.toList) :
    AllBF n (wss.set! i ws) := by
  intro j hjn
  by_cases hj : j < wss.size
  · rw [getElem!_set!_arr _ _ _ _ hj]; split
    · exact hb
    · exact h j hjn
  · rw [getElem!_neg (wss.set! i ws) j (by simpa using hj)]; exact bfl_nil

theorem AllBF.set_out {n : Nat} {wss : Array WVec} (h : AllBF n wss) {i : Nat} (hi : n ≤ i) (ws : WVec) :
    AllBF n (wss.set! i ws) := by
  intro j hjn
  by_cases hj : j < wss.size
  · rw [getElem!_set!_arr _ _ _ _ hj, ite_eq_right (by omega)]; exact h j hjn
  · rw [getElem!_neg (wss.set! i ws) j (by simpa using hj)]; exact bfl_nil

theorem AllBF.modify {n : Nat} {wss : Array WVec} (h : AllBF n wss) (i : Nat) {f : WVec → WVec}
    (hf : ∀ ws, BFL ws.data.toList → BFL (f ws).data.toList) : AllBF n (wss.modify i f) := by
  intro j hjn
  rw [arr_modify_get!]; split
  · exact hf _ (h j hjn)
  · exact h j hjn

theorem bfl_push2 {ws : WVec} (hb : BFL ws.data.toList) (o : Lit) (r : Ref) :
    BFL ((ws.push (blockingWatch o)).push (largeWatch r)).data.toList := by
  show BFL ((ws.data.push _).push _).toList
  rw [Array.toList_push, Array.toList_push, List.append_assoc]
  exact hb.append_nb (fun x hx => by
    simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact blocking_mask _
    · exact large_mask _)

theorem watchLargeDelayedLoop_bf {n : Nat} (d : U32Vec) : ∀ (wss : Array WVec) (k : Nat), AllBF n wss →
    AllBF n (watchLargeDelayedLoop d wss k) := by
  intro wss k h
  fun_induction watchLargeDelayedLoop d wss k with
  | case1 wss k hk lit w ref wss' ih => exact ih (h.modify _ (fun ws hb => bfl_push2 hb _ _))
  | case2 => exact h

theorem copyRest_bf (ws : WVec) (p q : Nat) (h : PBF ws p q) :
    BFL ((copyRest ws p q).1.shrink (copyRest ws p q).2).data.toList := by
  show BFL ((copyRest ws p q).1.data.shrink (copyRest ws p q).2).toList
  rw [Array.toList_shrink, copyRest_spec ws p q h.1]
  exact h.2

/-- `PROPAGATE_LITERAL` keeps binaries first in every watch list. -/
theorem propagateLiteral_bf {n : Nat} (s : Solver) (ignore : Option Ref) (beyond : Bool) (lit : Lit)
    (h : AllBF n s.watches) : AllBF n (s.propagateLiteral ignore beyond lit).1.watches := by
  unfold propagateLiteral
  dsimp only
  by_cases hl : (NOT lit).toNat < n
  · have h0 : PBF s.watches[(NOT lit).toNat]! 0 0 := ⟨Nat.le_refl _, by simpa using h (NOT lit).toNat hl⟩
    have hL := propLoop_bf ignore beyond s.probing (s.options.jumpreasons != 0 && s.classification.bigbig)
      (s.asg.aLevel.get! (IDX lit).toNat) (NOT lit) s.watches[(NOT lit).toNat]! 0 0 s.asg s.arena s.delayed
      { s with asg := {}, arena := {}, delayed := .empty, watches := #[] }
      (1 + cacheLines (UInt64.ofNat s.watches[(NOT lit).toNat]!.size)) none h0
    generalize propLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R at hL ⊢
    obtain ⟨ws, p, q, a, arena, delayed, s', ticks, res⟩ := R
    dsimp only at hL ⊢
    apply watchLargeDelayedLoop_bf
    exact (h.set _ bfl_nil).set _ (copyRest_bf ws p q hL)
  · generalize propLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    obtain ⟨ws, p, q, a, arena, delayed, s', ticks, res⟩ := R
    exact watchLargeDelayedLoop_bf _ _ _ ((h.set _ bfl_nil).set_out (by omega) _)


theorem deactivateVariable_lcw (s : Solver) (idx : UInt32) :
    (s.deactivateVariable idx).largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses := by
  unfold deactivateVariable; dsimp only; split <;> rfl

theorem markFixedLiteral_lcw (s : Solver) (lit : Lit) :
    (s.markFixedLiteral lit).largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses :=
  deactivateVariable_lcw _ _

theorem learnedUnit_lcw (s : Solver) (x : Lit) :
    (s.learnedUnit x).watches = s.watches ∧
    (s.learnedUnit x).largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses := by
  show (s.assign s.probing 0 false x UNIT_REASON).watches = _ ∧
    (s.assign s.probing 0 false x UNIT_REASON).largeClausesWatchedAfterBinaryClauses = _
  rw [assign_eq]; split
  · exact ⟨(markFixedLiteral_same s x).watches, markFixedLiteral_lcw s x⟩
  · exact ⟨rfl, rfl⟩

theorem propLoop_lcw (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32)
    (notLit : Lit) (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec)
    (s : Solver) (ticks : UInt64) (res : Option CRef) :
    (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s.largeClausesWatchedAfterBinaryClauses =
      s.largeClausesWatchedAfterBinaryClauses ∧
    (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s.vars = s.vars := by
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (rename_i ih; rw [ih.1, ih.2]; exact ⟨rfl, rfl⟩)
    | (rename_i ih; rw [ih.1, ih.2]; simp +zetaDelta only; split <;>
        first | exact ⟨rfl, rfl⟩ | exact ⟨markFixedLiteral_lcw _ _, (markFixedLiteral_same _ _).vars⟩)

theorem propagateLiteral_lcw (s : Solver) (ignore : Option Ref) (beyond : Bool) (lit : Lit) :
    (s.propagateLiteral ignore beyond lit).1.largeClausesWatchedAfterBinaryClauses =
      s.largeClausesWatchedAfterBinaryClauses ∧ (s.propagateLiteral ignore beyond lit).1.vars = s.vars := by
  unfold propagateLiteral
  dsimp only
  have hL := propLoop_lcw ignore beyond s.probing (s.options.jumpreasons != 0 && s.classification.bigbig)
    (s.asg.aLevel.get! (IDX lit).toNat) (NOT lit) s.watches[(NOT lit).toNat]! 0 0 s.asg s.arena s.delayed
    { s with asg := {}, arena := {}, delayed := .empty, watches := #[] }
    (1 + cacheLines (UInt64.ofNat s.watches[(NOT lit).toNat]!.size)) none
  generalize propLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R at hL ⊢
  obtain ⟨ws, p, q, a, arena, delayed, s', ticks, res⟩ := R
  exact hL

/-- The flag and binaries first: `large_clauses_watched_after_binary_clauses` implies that binary
  watches come first in the watch list of every literal (`check_large_clauses_watched_after_binary_clauses`). -/
def LcwOK (s : Solver) : Prop := s.largeClausesWatchedAfterBinaryClauses = true → AllBF (2 * s.vars.toNat) s.watches

theorem propagateLiteral_lcwOK (s : Solver) (ignore : Option Ref) (beyond : Bool) (lit : Lit) (h : LcwOK s) :
    LcwOK (s.propagateLiteral ignore beyond lit).1 := fun e => by
  obtain ⟨e1, e2⟩ := propagateLiteral_lcw s ignore beyond lit
  rw [e2]; exact propagateLiteral_bf s ignore beyond lit (h (by rw [← e1]; exact e))

theorem propagateTrailLoopG_lcwOK (bound : Nat) (ignore : Option Ref) : ∀ (s : Solver) (i : Nat), LcwOK s →
    LcwOK (propagateTrailLoopG bound ignore s i).1 := by
  intro s i h
  fun_induction propagateTrailLoopG bound ignore s i with
  | case1 s i hg lit s' res hp hres =>
    have := propagateLiteral_lcwOK s ignore false lit h
    rw [hp] at this; exact this
  | case2 s i hg lit s' res hp hres ih =>
    apply ih
    have := propagateLiteral_lcwOK s ignore false lit h
    rw [hp] at this; exact this
  | case3 => exact h

theorem uct_lcw (s : Solver) (c : Option CRef) (flush cc : Bool) :
    (s.updateConflictsAndTrail c flush cc).watches = s.watches ∧
    (s.updateConflictsAndTrail c flush cc).largeClausesWatchedAfterBinaryClauses =
      s.largeClausesWatchedAfterBinaryClauses ∧ (s.updateConflictsAndTrail c flush cc).vars = s.vars := by
  unfold updateConflictsAndTrail
  split
  · dsimp only; split <;> split <;> exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

theorem probingPropagateG_lcwOK (s : Solver) (ignore : Option Ref) (flush : Bool) (h : LcwOK s) :
    LcwOK (s.probingPropagateG ignore flush).1 := by
  rw [pp_eq]
  have hL := propagateTrailLoopG_lcwOK s.vars.toNat ignore { s with ticks := 0 } s.propagate h
  generalize propagateTrailLoopG _ _ _ _ = R at hL ⊢
  obtain ⟨t, c, i⟩ := R
  unfold ppTail
  dsimp only
  obtain ⟨u1, u2, u3⟩ := uct_lcw (ADD! (ADD! { t with propagate := i } propagations (UInt64.ofNat (i - s.propagate)))
    probing_ticks ({ t with propagate := i } : Solver).ticks) c flush false
  intro e
  rw [u1, u3]; rw [u2] at e
  exact hL e


/-! ### Watching the large clauses after the binary ones (`substitute`) -/

theorem watchBlocking_bf {n : Nat} {s : Solver} (h : AllBF n s.watches) (l b : Lit) (r : Ref) :
    AllBF n (s.watchBlocking l b r).watches :=
  h.modify _ (fun _ hb => bfl_push2 hb _ _)

theorem wlStep_bf {n : Nat} (s : Solver) (r : Ref) (h : AllBF n s.watches) :
    AllBF n (wlStep s r).watches ∧ (wlStep s r).vars = s.vars := by
  unfold wlStep
  split
  · exact ⟨h, rfl⟩
  · simp only [rewatchClause, watchBlocking, modifyWatches]
    exact ⟨(h.modify _ (fun _ hb => bfl_push2 hb _ _)).modify _ (fun _ hb => bfl_push2 hb _ _), trivial⟩

theorem wlFold_bf {n : Nat} : ∀ (L : List Ref) (s : Solver), AllBF n s.watches →
    AllBF n (L.foldl wlStep s).watches ∧ (L.foldl wlStep s).vars = s.vars
  | [], _, h => ⟨h, rfl⟩
  | r :: L, s, h => by
    obtain ⟨h1, h2⟩ := wlStep_bf s r h
    obtain ⟨k1, k2⟩ := wlFold_bf L (wlStep s r) h1
    exact ⟨k1, k2.trans h2⟩

theorem watchLargeClauses_bf {n : Nat} (s : Solver) (hl : s.arena.Layout) (h : AllBF n s.watches) :
    AllBF n s.watchLargeClauses.watches ∧ s.watchLargeClauses.vars = s.vars := by
  rw [watchLargeClauses_eq s hl]; exact wlFold_bf _ s h

theorem bfl_bin : ∀ {L : List UInt32}, (∀ x ∈ L, watchIsBinary x = true) → BFL L
  | [], _ => List.Pairwise.nil
  | x :: L, hL => List.Pairwise.cons (fun _ _ hx => by rw [hL x (List.mem_cons_self ..)] at hx; exact absurd hx (by decide))
      (bfl_bin (fun y hy => hL y (List.mem_cons_of_mem _ hy)))

theorem allBin_bf {s : Solver} {n : Nat} (h : AllBin s n) : AllBF n s.watches :=
  fun j hj => bfl_bin (fun w hw => (h j hj w hw).1)


/-- Substitution ends with the large clauses watched after the binary ones
  (`substitute_rounds`, substitute.c): the flag implies binaries first. -/
theorem substituteG_lcw {Φ : (Nat → Bool) → Prop} {s0 t : Solver} {complete : Bool} (hn : t.outOfResources = false)
    (h : PGood Φ s0 t) :
    (substituteG complete t).inconsistent = false → LcwOK (substituteG complete t) := by
  intro hinc0
  unfold substituteG at hinc0 ⊢
  by_cases hinc' : t.inconsistent = true
  · rw [ite_eq_left hinc'] at hinc0; rw [hinc'] at hinc0; exact absurd hinc0 (by decide)
  rw [ite_eq_right hinc'] at hinc0 ⊢
  have hinc : t.inconsistent = false := by simpa using hinc'
  dsimp only at hinc0 ⊢
  split
  · intro e; exact absurd e Bool.false_ne_true
  split
  · intro e; exact absurd e Bool.false_ne_true
  rename_i h1 h2
  rw [ite_eq_right h1, ite_eq_right h2] at hinc0
  obtain ⟨hS, hC, hl, hp, -⟩ := h.2 hinc
  have hfr : SFr { t with largeClausesWatchedAfterBinaryClauses := false } t := by sf_rfl
  have hnu : ({ t with largeClausesWatchedAfterBinaryClauses := false } : Solver).outOfResources = false := hn
  generalize { t with largeClausesWatchedAfterBinaryClauses := false } = u at hfr hnu hinc0 ⊢
  have hSu := hfr.searchInv hS
  have hlu : u.level = 0 := by rw [hfr.same.level]; exact hl
  have hpu : u.propagate = u.trailL.length := by rw [hfr.same.propagate, hp]; unfold trailL; rw [hfr.same.asg]
  have LO := roundsTop complete hSu hlu hpu hnu hSu.imp.2.2.2.2.substituterounds
  unfold substituteRoundsG at hinc0 ⊢
  dsimp only at hinc0 ⊢
  generalize substituteRoundsLoopG complete 1 u.options.substituterounds u = L at LO hinc0 ⊢
  rcases LO with ⟨h1, -, -⟩ | ⟨h1, -, h3, -, -⟩
  · rw [ite_eq_left (by simp [h1])] at hinc0; rw [h1] at hinc0; exact absurd hinc0 (by decide)
  rw [ite_eq_right (by simp [h1])]
  apply probingPropagateG_lcwOK
  intro _
  obtain ⟨b1, b2⟩ := watchLargeClauses_bf L h3.lay (allBin_bf h3.allBin)
  show AllBF (2 * L.watchLargeClauses.vars.toNat) L.watchLargeClauses.watches
  rw [b2]; exact b1


/-! ### Transitive reduction -/

theorem bw_bin (b : Lit) : watchIsBinary (binaryWatch b) = true := by
  simp only [watchIsBinary, binaryWatch, WATCH_BINARY_BIT, bne_iff_ne, ne_eq]; bv_k

/-- The first `n` words are binary. -/
def PreBin (L : List UInt32) (n : Nat) : Prop := ∀ w ∈ L.take n, watchIsBinary w = true

theorem preBin_erase : ∀ (L : List UInt32) (x : UInt32) (n : Nat), PreBin L (n + 1) → PreBin (L.erase x) n
  | [], _, _, _ => by intro w hw; simp at hw
  | a :: L, x, 0, _ => by intro w hw; simp at hw
  | a :: L, x, n + 1, h => by
    intro w hw
    rw [List.erase_cons] at hw
    split at hw
    · exact h w (by rw [List.take_succ_cons]; exact List.mem_cons_of_mem _ hw)
    · rw [List.take_succ_cons] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h w (by simp)
      · exact preBin_erase L x n (fun v hv => h v (by rw [List.take_succ_cons]; exact List.mem_cons_of_mem _ hv)) w hw

theorem preBin_set {L : List UInt32} {n : Nat} (h : PreBin L n) {v : UInt32} (hv : watchIsBinary v = true) :
    PreBin (L.set n v) (n + 1) := by
  intro w hw
  rw [List.take_set] at hw
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hw
  rw [List.getElem_set]
  split
  · exact hv
  · rename_i hne
    have hq' : q < (L.take (n + 1)).length := by simpa using hq
    have hqn : q < n := by simp at hq'; omega
    rw [List.getElem_take]
    exact h _ (List.mem_iff_getElem.mpr ⟨q, by simp at hq' ⊢; omega, by rw [List.getElem_take]⟩)

theorem preBin_mono {L : List UInt32} {n m : Nat} (h : PreBin L n) (hm : m ≤ n) : PreBin L m :=
  fun w hw => h w (List.take_sublist_take_left hm |>.subset hw)

theorem bfl_set_pre {L : List UInt32} {n : Nat} (h : BFL L) (hp : PreBin L n) {v : UInt32}
    (hv : watchIsBinary v = true) : BFL (L.set n v) := by
  unfold BFL at *
  rw [List.pairwise_iff_getElem] at *
  intro i j hi hj hij
  simp only [List.length_set] at hi hj
  rw [List.getElem_set, List.getElem_set]
  split
  · rename_i e; intro hb; rw [hv] at hb; exact absurd hb (by decide)
  split
  · rename_i _ e
    have hin : i < n := by omega
    intro hb
    have := hp L[i] (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by rw [List.getElem_take]⟩)
    rw [this] at hb; exact absurd hb (by decide)
  · exact h i j hi hj hij

theorem AllBF.modify_at {n : Nat} {wss : Array WVec} (h : AllBF n wss) (i : Nat) {f : WVec → WVec}
    (hf : i < n → BFL (wss[i]! : WVec).data.toList → BFL (f wss[i]!).data.toList) : AllBF n (wss.modify i f) := by
  intro j hjn
  rw [arr_modify_get!]; split
  · rename_i e; obtain ⟨rfl, -⟩ := e; exact hf hjn (h _ hjn)
  · exact h j hjn

theorem AllBF.erase {n : Nat} {wss : Array WVec} (h : AllBF n wss) (i : Nat) (x : UInt32) :
    AllBF n (wss.modify i (removeFromVector · x)) :=
  h.modify _ (fun ws hb => by rw [removeFromVector_spec]; exact hb.sublist (List.erase_sublist ..))

/-- The invariant of the loop of `transitive_reduce` over the watches of `src`. -/
def TBF (n : Nat) (src : Lit) (pi : Nat) (x : Solver) : Prop :=
  AllBF n x.watches ∧ PreBin (x.watchesOf src).data.toList pi

theorem wget_bin {ws : WVec} {pi : Nat} (h : watchIsBinary (ws.get! pi) = true) :
    ∃ hp : pi < ws.data.toList.length, ws.get! pi = ws.data.toList[pi] := by
  by_cases hp : pi < ws.data.toList.length
  · exact ⟨hp, wget_lt ws pi hp⟩
  · rw [wget_ge ws pi hp, nb_zero] at h; exact absurd h (by decide)

theorem preBin_succ {L : List UInt32} {pi : Nat} (h : PreBin L pi) (hp : pi < L.length)
    (hb : watchIsBinary L[pi] = true) : PreBin L (pi + 1) := by
  intro w hw
  rw [List.take_add_one, List.getElem?_eq_getElem hp] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact h w hw
  · simp at hw; rw [hw]; exact hb

theorem transitiveRemove_tbf {n : Nat} {src : Lit} (dst : Lit) {pi : Nat} {x : Solver} (h : TBF n src pi x)
    (hb : watchIsBinary ((x.watchesOf src).get! pi) = true) :
    TBF n src (pi + 1) (transitiveRemove src dst pi x) := by
  obtain ⟨hp, he⟩ := wget_bin hb
  rw [he] at hb
  have hpre := preBin_succ h.2 hp hb
  unfold transitiveRemove
  dsimp only
  -- after the removal of the watch of `dst`
  have h1 : TBF n src pi (x.modifyWatches dst (removeFromVector · (binaryWatch src))) := by
    refine ⟨h.1.erase _ _, ?_⟩
    rw [watchesOf_modify]; split
    · rename_i e; obtain ⟨rfl, -⟩ := e
      rw [removeFromVector_spec]; exact preBin_erase _ _ _ hpre
    · exact h.2
  generalize x.modifyWatches dst (removeFromVector · (binaryWatch src)) = y at h1
  have hd := deleteBinary_wframe y src dst
  have h2 : TBF n src pi (y.deleteBinary src dst) := by
    unfold TBF watchesOf; rw [hd.1]; exact h1
  generalize y.deleteBinary src dst = z at h2
  refine ⟨h2.1.modify_at _ (fun _ hb' => ?_), ?_⟩
  · show BFL (((z.watches[src.toNat]! : WVec).data.set! pi _)).toList
    rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
    exact bfl_set_pre hb' h2.2 (bw_bin _)
  · rw [watchesOf_modify]; split
    · show PreBin ((z.watchesOf src).data.set! pi _).toList (pi + 1)
      rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
      exact preBin_set h2.2 (bw_bin _)
    · rename_i hn
      have hsz : ¬ src.toNat < z.watches.size := fun e => hn ⟨rfl, e⟩
      intro w hw
      have : z.watchesOf src = default := by
        unfold watchesOf; exact getElem!_neg z.watches src.toNat hsz
      rw [this, show (default : WVec).data.toList = [] from rfl] at hw; simp at hw


theorem watchesOf_eq_of {x y : Solver} (hw : y.watches = x.watches) (l : Lit) : y.watchesOf l = x.watchesOf l := by
  unfold watchesOf; rw [hw]

theorem transitiveRemove_vars (src dst : Lit) (pi : Nat) (x : Solver) :
    (transitiveRemove src dst pi x).vars = x.vars := by
  unfold transitiveRemove; dsimp only
  exact (deleteBinary_wframe _ src dst).2.1

theorem tsl_bf {n : Nat} (src : Lit) (limit : UInt64) (m : Nat) (pi reduced : Nat) (x : Solver) (h : TBinOK src x)
    (hx : TBF n src pi x) : AllBF n (transitiveSrcLoop src limit m pi reduced x h).s.watches ∧
      (transitiveSrcLoop src limit m pi reduced x h).s.vars = x.vars := by
  rw [transitiveSrcLoop]
  split
  · rename_i hpi
    dsimp only
    split
    · exact ⟨hx.1, rfl⟩
    rename_i hbw
    have hb : watchIsBinary ((x.watchesOf src).get! pi) = true := by simpa using hbw
    obtain ⟨hp, he⟩ := wget_bin hb
    have hx1 : TBF n src (pi + 1) x := ⟨hx.1, preBin_succ hx.2 hp (by rw [← he]; exact hb)⟩
    split
    · exact tsl_bf src limit m (pi + 1) reduced x h hx1
    split
    · exact tsl_bf src limit m (pi + 1) reduced x h hx1
    have hf := transitiveProbe_frame src (watchLit ((x.watchesOf src).get! pi)) pi x h
    have hy : TBF n src pi (transitiveProbe src (watchLit ((x.watchesOf src).get! pi)) pi x h).1 := by
      unfold TBF; rw [watchesOf_eq_of hf.1, hf.1]; exact hx
    have hby : watchIsBinary (((transitiveProbe src (watchLit ((x.watchesOf src).get! pi)) pi x h).1.watchesOf src).get! pi) = true := by
      rw [watchesOf_eq_of hf.1]; exact hb
    have hF : TBF n src (pi + 1) (transitiveProbe src (watchLit ((x.watchesOf src).get! pi)) pi x h).1 ∧
        (transitiveProbe src (watchLit ((x.watchesOf src).get! pi)) pi x h).1.vars = x.vars :=
      ⟨⟨hy.1, by rw [watchesOf_eq_of hf.1]; exact hx1.2⟩, hf.2.1⟩
    have hT : TBF n src (pi + 1) (transitiveRemove src (watchLit ((x.watchesOf src).get! pi)) pi
          (transitiveProbe src (watchLit ((x.watchesOf src).get! pi)) pi x h).1) ∧
        (transitiveRemove src (watchLit ((x.watchesOf src).get! pi)) pi
          (transitiveProbe src (watchLit ((x.watchesOf src).get! pi)) pi x h).1).vars = x.vars :=
      ⟨transitiveRemove_tbf _ hy hby, (transitiveRemove_vars _ _ _ _).trans hf.2.1⟩
    have IH := tsl_bf (n := n) src limit m (pi + 1)
    split
    all_goals (split <;> try split)
    all_goals first
      | exact ⟨hT.1.1, hT.2⟩
      | exact ⟨hF.1.1, hF.2⟩
      | exact ⟨(IH _ _ _ hT.1).1, (IH _ _ _ hT.1).2.trans hT.2⟩
      | exact ⟨(IH _ _ _ hF.1).1, (IH _ _ _ hF.1).2.trans hF.2⟩
  · exact ⟨hx.1, rfl⟩
termination_by m - pi


theorem dropLoop_bf (ws : WVec) (p : Nat) (out : Array UInt32) (h : BFL (out.toList ++ ws.data.toList.drop p)) :
    BFL (dropLoop ws p out).toList := by
  fun_induction dropLoop ws p out with
  | case1 p out hp w hw ih =>
    apply ih
    have hpl : p < ws.data.toList.length := by simpa [WVec.size] using hp
    rw [List.drop_eq_getElem_cons hpl] at h
    rw [Array.toList_push, Array.toList_push]
    have ew : w = ws.data.toList[p] := wget_lt ws p hpl
    by_cases hp1 : p + 1 < ws.data.toList.length
    · rw [List.drop_eq_getElem_cons hp1] at h
      rw [wget_lt ws (p + 1) hp1, ew]; simpa using h
    · rw [wget_ge ws (p + 1) hp1, List.drop_eq_nil_of_le (by omega), List.append_nil, List.append_assoc]
      rw [List.drop_eq_nil_of_le (by omega)] at h
      rw [ew]
      have := h.append_nb (M := [0]) (by simp [nb_zero])
      simpa using this
  | case2 p out hp w hw ih =>
    apply ih
    have hpl : p < ws.data.toList.length := by simpa [WVec.size] using hp
    rw [List.drop_eq_getElem_cons hpl] at h
    have ew : w = ws.data.toList[p] := wget_lt ws p hpl
    split
    · rw [Array.toList_push, ew]; simpa using h
    · exact h.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
  | case3 p out hp =>
    rw [List.drop_eq_nil_of_le (by simpa [WVec.size] using hp), List.append_nil] at h
    exact h

theorem dropIllegal_bf (ws : WVec) (h : BFL ws.data.toList) : BFL (dropIllegalWatches ws).data.toList :=
  dropLoop_bf ws 0 #[] (by simpa using h)

theorem propagateTrailLoopG_bfv {n : Nat} (bound : Nat) (ignore : Option Ref) : ∀ (s : Solver) (i : Nat),
    AllBF n s.watches → AllBF n (propagateTrailLoopG bound ignore s i).1.watches ∧
      (propagateTrailLoopG bound ignore s i).1.vars = s.vars ∧
      (propagateTrailLoopG bound ignore s i).1.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses := by
  intro s i h
  fun_induction propagateTrailLoopG bound ignore s i with
  | case1 s i hg lit s' res hp hres =>
    have h1 := propagateLiteral_bf s ignore false lit h
    obtain ⟨e1, e2⟩ := propagateLiteral_lcw s ignore false lit
    rw [hp] at h1 e1 e2; exact ⟨h1, e2, e1⟩
  | case2 s i hg lit s' res hp hres ih =>
    have h1 := propagateLiteral_bf s ignore false lit h
    obtain ⟨e1, e2⟩ := propagateLiteral_lcw s ignore false lit
    rw [hp] at h1 e1 e2
    obtain ⟨k1, k2, k3⟩ := ih h1
    exact ⟨k1, k2.trans e2, k3.trans e1⟩
  | case3 => exact ⟨h, rfl, rfl⟩

theorem probingPropagateG_bfv {n : Nat} (s : Solver) (ignore : Option Ref) (flush : Bool) (h : AllBF n s.watches) :
    AllBF n (s.probingPropagateG ignore flush).1.watches ∧ (s.probingPropagateG ignore flush).1.vars = s.vars ∧
      (s.probingPropagateG ignore flush).1.largeClausesWatchedAfterBinaryClauses =
        s.largeClausesWatchedAfterBinaryClauses := by
  rw [pp_eq]
  have hL := propagateTrailLoopG_bfv s.vars.toNat ignore { s with ticks := 0 } s.propagate h
  generalize propagateTrailLoopG _ _ _ _ = R at hL ⊢
  obtain ⟨t, c, i⟩ := R
  unfold ppTail
  dsimp only
  obtain ⟨u1, u2, u3⟩ := uct_lcw (ADD! (ADD! { t with propagate := i } propagations (UInt64.ofNat (i - s.propagate)))
    probing_ticks ({ t with propagate := i } : Solver).ticks) c flush false
  rw [u1, u2, u3]
  exact hL

theorem transitiveReduceG_bf {n : Nat} (s : Solver) (src : Lit) (limit : UInt64) (hb : BinOK s)
    (h : AllBF n s.watches) :
    AllBF n (s.transitiveReduceG src limit hb).1.watches ∧ (s.transitiveReduceG src limit hb).1.vars = s.vars := by
  unfold transitiveReduceG
  simp only
  have h0 : TBF n src 0 (transitiveReduceTicks s src) := ⟨h, fun w hw => by simp at hw⟩
  have hk := tsl_bf src limit ((transitiveReduceTicks s src).watchesOf src).size 0 0 (transitiveReduceTicks s src)
    ((BinOK.of_frame (t := transitiveReduceTicks s src) hb ⟨rfl, rfl, rfl⟩).tbin src) h0
  generalize transitiveSrcLoop src limit ((transitiveReduceTicks s src).watchesOf src).size 0 0 (transitiveReduceTicks s src)
    ((BinOK.of_frame (t := transitiveReduceTicks s src) hb ⟨rfl, rfl, rfl⟩).tbin src) = r at hk ⊢
  obtain ⟨k1, k2⟩ := hk
  have hd : AllBF n (if r.reduced != 0 then r.s.modifyWatches src dropIllegalWatches else r.s).watches ∧
      (if r.reduced != 0 then r.s.modifyWatches src dropIllegalWatches else r.s).vars = s.vars := by
    split
    · exact ⟨k1.modify _ (fun ws hw => dropIllegal_bf ws hw), k2⟩
    · exact ⟨k1, k2⟩
  generalize (if r.reduced != 0 then r.s.modifyWatches src dropIllegalWatches else r.s) = f at hd ⊢
  split
  · obtain ⟨l1, l2⟩ := learnedUnit_lcw f src
    have lv := (learnedUnit_frame (s := f) src).2.1
    obtain ⟨p1, p2, -⟩ := probingPropagateG_bfv (f.learnedUnit src) none true (by rw [l1]; exact hd.1)
    exact ⟨p1, p2.trans (lv.trans hd.2)⟩
  · exact hd


theorem transitiveSign_bf {n : Nat} {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS)
    (limit : UInt64) (idx : UInt32) (sign : Nat) (s : Solver) (h : KS idx s) (hs : AllBF n s.watches) :
    AllBF n (transitiveProbeLoopG.transitiveSign hT limit idx sign s h).1.watches ∧
      (transitiveProbeLoopG.transitiveSign hT limit idx sign s h).1.vars = s.vars := by
  rw [transitiveProbeLoopG.transitiveSign]
  split
  · dsimp only
    split
    · exact transitiveSign_bf hT limit idx (sign + 1) s h hs
    · obtain ⟨k1, k2⟩ := transitiveReduceG_bf s (2 * idx + UInt32.ofNat sign) limit (hT.bin idx s h) hs
      split
      · exact ⟨k1, k2⟩
      · obtain ⟨l1, l2⟩ := transitiveSign_bf hT limit idx (sign + 1) _ _ k1
        exact ⟨l1, l2.trans k2⟩
  · exact ⟨hs, rfl⟩
termination_by 2 - sign

theorem transitiveProbeLoop_bf {n : Nat} {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS)
    (limit : UInt64) (probes : Array UInt32) (s : Solver) (h : K s) (hs : AllBF n s.watches) :
    AllBF n (transitiveProbeLoopG hT limit probes s h).1.watches ∧ (transitiveProbeLoopG hT limit probes s h).1.vars = s.vars := by
  rw [transitiveProbeLoopG]
  split
  · exact ⟨hs, rfl⟩
  dsimp only
  split
  · exact transitiveProbeLoop_bf hT limit _ _ _ hs
  · obtain ⟨k1, k2⟩ := transitiveSign_bf hT limit probes.back! 0 (s.setVarFlag probes.back! VarFlags.transitive false) _ hs
    split
    · exact ⟨k1, k2⟩
    · obtain ⟨l1, l2⟩ := transitiveProbeLoop_bf hT limit _ _ _ k1
      exact ⟨l1, l2.trans k2⟩
termination_by probes.size
decreasing_by all_goals (simp [Array.size_pop]; omega)

theorem bfl_bin_nb {A B : List UInt32} (hA : ∀ x ∈ A, watchIsBinary x = true) (hB : ∀ x ∈ B, watchIsBinary x = false) :
    BFL (A ++ B) := (bfl_bin hA).append_nb hB

theorem prioritizeWatches_bf (ws : WVec) (hw : WordsOK ws.data.toList) : BFL (prioritizeWatches ws).data.toList := by
  rw [prio_spec ws hw]
  apply bfl_bin_nb
  · intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    have := (List.mem_filter.mp he).2
    cases e with
    | bin b => simp only [WEntry.words, List.mem_singleton] at hx; rw [hx]; exact bw_bin b
    | large b r => simp [isBinE] at this
  · intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    have := (List.mem_filter.mp he).2
    cases e with
    | bin b => simp [isBinE] at this
    | large b r =>
      simp only [WEntry.words, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact blocking_mask b
      · exact large_mask r

theorem prioritize_bf (s : Solver) (hw : ∀ l, WordsOK (s.watchesOf l).data.toList) (hvb : s.vars.toNat < 2 ^ 30) :
    AllBF (2 * s.vars.toNat) s.prioritizeBinaries.watches ∧ s.prioritizeBinaries.vars = s.vars := by
  obtain ⟨e1, e2, e3⟩ := prioBin_watches s
  refine ⟨fun j hj => ?_, by rw [e1]⟩
  by_cases hjs : j < s.watches.size
  · rw [e3 j hjs, ite_eq_left hj]
    have := hw (UInt32.ofNat j)
    unfold watchesOf at this
    have hj32 : (UInt32.ofNat j).toNat = j := by
      rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
    rw [hj32] at this
    exact prioritizeWatches_bf _ this
  · rw [getElem!_neg _ j (by rw [e2]; exact hjs)]; exact bfl_nil


theorem transitiveReductionG_lcw {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS)
    {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (hc : t.inconsistent = false → K t.prioritizeBinaries)
    (h : PGood Φ s0 t) (hl : LcwOK t) : LcwOK (transitiveReductionG hT t hc) := by
  unfold transitiveReductionG
  split
  · exact hl
  split
  · exact hl
  split
  · exact hl
  rename_i hinc _ _
  have hinc' : t.inconsistent = false := by simpa using hinc
  have hS := (h.2 hinc').1
  obtain ⟨p1, p2⟩ := prioritize_bf t hS.inv.ws.words hS.inv.ws.varsBound
  dsimp only
  generalize t.prioritizeBinaries.effortLimit t.prioritizeBinaries.stats.transitive_ticks
    t.prioritizeBinaries.options.transitiveeffort = limit
  obtain ⟨q1, q2⟩ := transitiveProbeLoop_bf hT limit t.prioritizeBinaries.scheduleTransitive t.prioritizeBinaries
    (hc hinc') p1
  generalize transitiveProbeLoopG hT limit t.prioritizeBinaries.scheduleTransitive t.prioritizeBinaries _ = P at q1 q2 ⊢
  obtain ⟨t3, probes⟩ := P
  dsimp only at q1 q2 ⊢
  have hv : 2 * t3.vars.toNat = 2 * t.vars.toNat := by rw [q2, p2]
  split
  · intro _; rw [hv]; exact q1
  · simp only [Id.run]
    rw [← Array.forIn_toList]
    have key : ∀ (L : List UInt32) (u : Solver),
        (forIn (m := Id) L u (fun idx r => pure (ForInStep.yield (r.setVarFlag idx VarFlags.transitive false)))).watches =
          u.watches ∧
        (forIn (m := Id) L u (fun idx r => pure (ForInStep.yield (r.setVarFlag idx VarFlags.transitive false)))).vars =
          u.vars := by
      intro L
      induction L with
      | nil => intro u; exact ⟨rfl, rfl⟩
      | cons i L ih => intro u; rw [List.forIn_cons]; exact ih _
    intro _
    simp only [bind_pure]
    rw [(key _ _).1, (key _ _).2, hv]; exact q1

/-- Transitive reduction keeps the flag condition (and establishes binaries first when it runs). -/
theorem trStepG_lcw {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS)
    {Φ : (Nat → Bool) → Prop} {s0 t : Solver}
    (hc : t.outOfResources = false → t.inconsistent = false → K t.prioritizeBinaries)
    (h : PRes Φ s0 t) (hl : LcwOK t) : LcwOK (trStepG hT t hc) := by
  unfold trStepG
  split
  · exact hl
  · rename_i hn
    rcases h with h | h
    · exact absurd h hn
    · exact transitiveReductionG_lcw hT _ h hl

end Solver
end LeanKissat
