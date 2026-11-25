import LeanKissat.Proofs.OtfsArena

/-!
# The watch lists after large on-the-fly strengthening

The watch of the first literal is found by `otfsFindWatch` and its blocking literal replaced.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- Replace the blocking literal of the entries of `R`. -/
def setBlk (R : Ref) (l : Lit) : WEntry → WEntry
  | .large b r => if r = R then .large l r else .large b r
  | e => e

theorem setBlk_of_count0 (R : Ref) (l : Lit) : ∀ (E : List WEntry), countRef R E = 0 → E.map (setBlk R l) = E
  | [], _ => rfl
  | .bin x :: E, h => by
    simp only [countRef] at h
    simp only [List.map_cons, setBlk]; rw [setBlk_of_count0 R l E h]
  | .large b r :: E, h => by
    simp only [countRef] at h
    have hr : r ≠ R := by intro e; rw [ite_eq_left e] at h; omega
    have h' : countRef R E = 0 := by rw [ite_eq_right hr] at h; omega
    simp only [List.map_cons, setBlk, ite_eq_right hr]; rw [setBlk_of_count0 R l E h']

/-- A list with exactly one entry of `R` splits at it. -/
theorem split_count1 (R : Ref) : ∀ (E : List WEntry), countRef R E = 1 →
    ∃ E1 b E2, E = E1 ++ [.large b R] ++ E2 ∧ countRef R E1 = 0 ∧ countRef R E2 = 0
  | [], h => by simp [countRef] at h
  | .bin x :: E, h => by
    simp only [countRef] at h
    obtain ⟨E1, b, E2, e, h1, h2⟩ := split_count1 R E h
    exact ⟨.bin x :: E1, b, E2, by rw [e]; rfl, by simp only [countRef]; exact h1, h2⟩
  | .large b r :: E, h => by
    simp only [countRef] at h
    by_cases hr : r = R
    · subst hr
      rw [ite_eq_left rfl] at h
      exact ⟨[], b, E, rfl, rfl, by omega⟩
    · rw [ite_eq_right hr] at h
      obtain ⟨E1, b', E2, e, h1, h2⟩ := split_count1 R E (by omega)
      exact ⟨.large b r :: E1, b', E2, by rw [e]; rfl, by simp only [countRef, ite_eq_right hr, Nat.zero_add]; exact h1, h2⟩

theorem wvec_size_toList (ws : WVec) : ws.size = ws.data.toList.length := by simp [WVec.size]

theorem wvec_get!_toList (ws : WVec) (p : Nat) (hp : p < ws.data.toList.length) : ws.get! p = ws.data.toList[p] := by
  show ws.data[p]! = _
  rw [getElem!_pos ws.data p (by simpa using hp)]; simp

/-- The scan finds the first large watch of `R`. -/
theorem findWatch_spec (ws : WVec) (R : Ref) (hR : R.toNat < 2 ^ 31) :
    ∀ (E1 : List WEntry) (p fuel : Nat) (b : Lit) (rest : List UInt32),
    (∀ e ∈ E1, e.WF) → b.toNat < 2 ^ 31 → countRef R E1 = 0 →
    ws.data.toList.drop p = encodeWatches E1 ++ [blockingWatch b, largeWatch R] ++ rest →
    (encodeWatches E1).length < fuel →
    otfsFindWatch ws R p fuel = p + (encodeWatches E1).length := by
  intro E1
  induction E1 with
  | nil =>
    intro p fuel b rest _ hb _ hd hf
    obtain ⟨hp1, e1, hd1⟩ := drop_cons_getElem _ _ _ _ (by simpa [encodeWatches] using hd)
    obtain ⟨hp2, e2, _⟩ := drop_cons_getElem _ _ _ _ hd1
    cases fuel with
    | zero => simp [encodeWatches] at hf
    | succ f =>
      unfold otfsFindWatch
      rw [wvec_size_toList, ite_eq_right (by omega), wvec_get!_toList _ _ hp1, e1, blocking_not_binary b hb,
        wvec_get!_toList _ _ hp2, e2, largeWatch_eq R hR]
      simp [encodeWatches]
  | cons e E1 ih =>
    intro p fuel b rest hwf hb hc hd hf
    cases fuel with
    | zero => omega
    | succ f =>
      cases e with
      | bin x =>
        have hx : x.toNat < 2 ^ 31 := hwf (.bin x) (List.mem_cons_self ..)
        have hd' : ws.data.toList.drop p = binaryWatch x :: (encodeWatches E1 ++ [blockingWatch b, largeWatch R] ++ rest) := by
          rw [hd]; simp [encodeWatches, WEntry.words]
        obtain ⟨hp1, e1, hd1⟩ := drop_cons_getElem _ _ _ _ hd'
        unfold otfsFindWatch
        rw [wvec_size_toList, ite_eq_right (by omega), wvec_get!_toList _ _ hp1, e1, binary_is_binary x hx, ite_eq_left rfl]
        have hlen : (encodeWatches (.bin x :: E1)).length = (encodeWatches E1).length + 1 := by
          simp [encodeWatches, WEntry.words]
        rw [hlen] at hf ⊢
        rw [ih (p + 1) f b rest (fun e he => hwf e (List.mem_cons_of_mem _ he)) hb (by simpa [countRef] using hc) hd1 (by omega)]
        omega
      | large b' r' =>
        obtain ⟨hb', hr'⟩ : b'.toNat < 2 ^ 31 ∧ r'.toNat < 2 ^ 31 := hwf (.large b' r') (List.mem_cons_self ..)
        have hne : r' ≠ R := by intro e; simp [countRef, e] at hc
        have hc' : countRef R E1 = 0 := by simp only [countRef, ite_eq_right hne] at hc; omega
        have hd' : ws.data.toList.drop p = blockingWatch b' :: largeWatch r' ::
            (encodeWatches E1 ++ [blockingWatch b, largeWatch R] ++ rest) := by
          rw [hd]; simp [encodeWatches, WEntry.words]
        obtain ⟨hp1, e1, hd1⟩ := drop_cons_getElem _ _ _ _ hd'
        obtain ⟨hp2, e2, hd2⟩ := drop_cons_getElem _ _ _ _ hd1
        unfold otfsFindWatch
        have hneq : (largeWatch r' == R) = false := by
          rw [largeWatch_eq r' hr']; simpa using hne
        rw [wvec_size_toList, ite_eq_right (by omega), wvec_get!_toList _ _ hp1, e1, blocking_not_binary b' hb',
          wvec_get!_toList _ _ hp2, e2, hneq]
        simp only [Bool.false_eq_true, ite_false]
        have hlen : (encodeWatches (.large b' r' :: E1)).length = (encodeWatches E1).length + 2 := by
          simp [encodeWatches, WEntry.words]
        rw [hlen] at hf ⊢
        rw [ih (p + 1 + 1) f b rest (fun e he => hwf e (List.mem_cons_of_mem _ he)) hb hc' hd2 (by omega)]
        omega

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- Finding the watch of `R` and replacing its blocking literal. -/
theorem findSet_spec (ws : WVec) (R : Ref) (l : Lit) (hR : R.toNat < 2 ^ 31) (hl : l.toNat < 2 ^ 31)
    (hW : WordsOK ws.data.toList) (hc : countRef R (parseWatches ws.data.toList) = 1) :
    otfsFindWatch ws R 0 ws.size < ws.size ∧
    parseWatches (ws.set! (otfsFindWatch ws R 0 ws.size) (blockingWatch l)).data.toList =
      (parseWatches ws.data.toList).map (setBlk R l) ∧
    WordsOK (ws.set! (otfsFindWatch ws R 0 ws.size) (blockingWatch l)).data.toList := by
  have hEnc := encode_parse _ hW
  have hwf := parse_wf ws.data.toList
  generalize hE : parseWatches ws.data.toList = E at hc hEnc hwf ⊢
  obtain ⟨E1, b, E2, hsplit, h1, h2⟩ := split_count1 R E hc
  subst hsplit
  have hb : b.toNat < 2 ^ 31 := (hwf (.large b R) (by simp)).1
  have hW' : ws.data.toList = encodeWatches E1 ++ [blockingWatch b, largeWatch R] ++ encodeWatches E2 := by
    rw [← hEnc, encode_append, encode_append]; simp [encodeWatches, WEntry.words]
  have hlenW : ws.data.toList.length = (encodeWatches E1).length + 2 + (encodeWatches E2).length := by
    rw [hW']; simp; omega
  have hpos := findWatch_spec ws R hR E1 0 ws.size b (encodeWatches E2)
    (fun e he => hwf e (by simp [he])) hb h1 (by rw [List.drop_zero]; exact hW') (by rw [wvec_size_toList]; omega)
  rw [Nat.zero_add] at hpos
  rw [hpos]
  have hset : (ws.set! (encodeWatches E1).length (blockingWatch l)).data.toList =
      encodeWatches (E1 ++ [.large l R] ++ E2) := by
    rw [WVec.toList_set!, hW', encode_append, encode_append]
    simp [encodeWatches, WEntry.words, List.set_append_right]
  have hwf' : ∀ e ∈ E1 ++ [.large l R] ++ E2, e.WF := by
    intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | rfl) | he
    · exact hwf e (by simp [he])
    · exact ⟨hl, hR⟩
    · exact hwf e (by simp [he])
  obtain ⟨p1, p2⟩ := parse_encode _ hwf'
  refine ⟨by rw [wvec_size_toList]; omega, ?_, by rw [hset]; exact p2⟩
  rw [hset, p1, List.map_append, List.map_append, setBlk_of_count0 R l E1 h1, setBlk_of_count0 R l E2 h2]
  simp [setBlk]

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem mem_ofl {s : Solver} {R : Ref} {i n : Nat} {x : Lit} :
    x ∈ ofl s R i n ↔ ∃ k, i ≤ k ∧ k < n ∧ s.arena.lit R k = x ∧ s.level' x ≠ 0 := by
  unfold ofl
  simp only [List.mem_filter, List.mem_map, List.mem_range', bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨k, ⟨_, hk1, hk2⟩, rfl⟩, h⟩; exact ⟨k, by omega, by omega, rfl, h⟩
  · rintro ⟨k, hk1, hk2, rfl, h⟩; exact ⟨⟨k, ⟨k - i, by omega, by omega⟩, rfl⟩, h⟩

theorem clauseL_lit_inj {s : Solver} {R : Ref} (hnd : (s.clauseL R).Nodup) {a b : Nat}
    (ha : a < (s.arena.size R).toNat) (hb : b < (s.arena.size R).toNat) (e : s.arena.lit R a = s.arena.lit R b) :
    a = b := by
  rw [List.Nodup, List.pairwise_iff_getElem] at hnd
  apply Classical.byContradiction; intro hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hnd a b (by unfold clauseL; simp; omega) (by unfold clauseL; simp; omega) h (by unfold clauseL; simpa using e)
  · exact hnd b a (by unfold clauseL; simp; omega) (by unfold clauseL; simp; omega) h (by unfold clauseL; simpa using e.symm)

theorem ofl_nodup {s : Solver} {R : Ref} {i n : Nat} (hnd : (s.clauseL R).Nodup) (hn : n ≤ (s.arena.size R).toNat) :
    (ofl s R i n).Nodup := by
  unfold ofl
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  apply (List.nodup_range' (s := i) (n := n - i)).imp_of_mem
  intro a b ha hb hne e
  simp at ha hb
  exact hne (clauseL_lit_inj hnd (by omega) (by omega) e)

/-- The literals kept by large strengthening. -/
theorem large_lits {s : Solver} {R : Ref} {uip : Lit} (hnd : (s.clauseL R).Nodup) {n : Nat}
    (hn : (s.arena.size R).toNat = n) (hn3 : 3 ≤ n) (hw01 : uip = s.arena.lit R 0 ∨ uip = s.arena.lit R 1)
    {w : Lit} (hw : w = if s.arena.lit R 0 = uip then s.arena.lit R 1 else s.arena.lit R 0) :
    (w :: ofl s R 2 n).Nodup ∧ uip ∉ w :: ofl s R 2 n ∧ (∀ x ∈ w :: ofl s R 2 n, x ∈ s.clauseL R) ∧
    (∀ x ∈ s.clauseL R, x ≠ uip → s.level' x ≠ 0 → x ∈ w :: ofl s R 2 n) ∧
    (w = s.arena.lit R 0 ∨ w = s.arena.lit R 1) := by
  have h01 : s.arena.lit R 0 ≠ s.arena.lit R 1 := fun e => by have := clauseL_lit_inj hnd (by omega) (by omega) e; omega
  have hwpos : (w = s.arena.lit R 0 ∧ uip = s.arena.lit R 1) ∨ (w = s.arena.lit R 1 ∧ uip = s.arena.lit R 0) := by
    by_cases e : s.arena.lit R 0 = uip
    · right; rw [hw, ite_eq_left e]; exact ⟨rfl, e.symm⟩
    · left; rw [hw, ite_eq_right e]; refine ⟨rfl, ?_⟩
      rcases hw01 with h | h
      · exact absurd h.symm e
      · exact h
  have hmemlit : ∀ k, k < n → s.arena.lit R k ∈ s.clauseL R := fun k hk => by
    unfold clauseL; simp; exact ⟨k, by omega, rfl⟩
  have hFpos : ∀ x ∈ ofl s R 2 n, ∃ k, 2 ≤ k ∧ k < n ∧ s.arena.lit R k = x := by
    intro x hx; obtain ⟨k, h1, h2, h3, _⟩ := mem_ofl.mp hx; exact ⟨k, h1, h2, h3⟩
  refine ⟨List.nodup_cons.mpr ⟨fun hx => ?_, ofl_nodup hnd (by omega)⟩, fun hx => ?_, fun x hx => ?_, fun x hx hne hl => ?_,
    by rcases hwpos with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]⟩
  · obtain ⟨k, hk1, hk2, hk3⟩ := hFpos w hx
    rcases hwpos with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hk3 <;>
      have := clauseL_lit_inj hnd (by omega) (by omega) hk3 <;> omega
  · rcases List.mem_cons.mp hx with e | hx
    · rcases hwpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at e
      · exact h01 e.symm
      · exact h01 e
    · obtain ⟨k, hk1, hk2, hk3⟩ := hFpos uip hx
      rcases hwpos with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hk3 <;>
        have := clauseL_lit_inj hnd (by omega) (by omega) hk3 <;> omega
  · rcases List.mem_cons.mp hx with e | hx
    · rcases hwpos with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [e, h] <;> exact hmemlit _ (by omega)
    · obtain ⟨k, _, hk2, rfl⟩ := hFpos x hx; exact hmemlit k hk2
  · unfold clauseL at hx; simp at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [hn] at hk
    by_cases hk2 : 2 ≤ k
    · exact List.mem_cons_of_mem _ (mem_ofl.mpr ⟨k, hk2, hk, rfl, hl⟩)
    · apply List.mem_cons.mpr; left
      rcases hwpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact h1.symm ▸ rfl
        · exact absurd h2.symm hne
      · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact absurd h2.symm hne
        · exact h1.symm ▸ rfl

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem modifyWatches_watchesOf (s : Solver) (lit : Lit) (f : WVec → WVec) (hlt : lit.toNat < s.watches.size) (l : Lit) :
    (s.modifyWatches lit f).watchesOf l = if l = lit then f (s.watchesOf lit) else s.watchesOf l := by
  show (s.watches.modify lit.toNat f)[l.toNat]! = _
  by_cases hl : l.toNat < s.watches.size
  · rw [getElem!_pos (s.watches.modify lit.toNat f) l.toNat (by simpa using hl), Array.getElem_modify]
    by_cases e : l = lit
    · subst e; simp [watchesOf, getElem!_pos s.watches l.toNat hl]
    · have : lit.toNat ≠ l.toNat := fun h => e (UInt32.toNat_inj.mp h).symm
      simp [this, e, watchesOf, getElem!_pos s.watches l.toNat hl]
  · have e : l ≠ lit := by intro h; subst h; exact hl hlt
    simp only [watchesOf, e, ite_false]
    rw [getElem!_neg _ l.toNat (by simpa using hl), getElem!_neg s.watches l.toNat hl]

theorem modifyWatches_size' (s : Solver) (lit : Lit) (f : WVec → WVec) :
    (s.modifyWatches lit f).watches.size = s.watches.size := by simp [modifyWatches]

theorem otfsFilter_watches (t : Solver) (ref : Ref) (irr : Bool) (i n m : Nat) :
    (t.otfsFilter ref irr i n m).1.watches = t.watches ∧ (t.otfsFilter ref irr i n m).1.asg = t.asg := by
  fun_induction otfsFilter t ref irr i n m with
  | case1 t i m hi other h0 ih => exact ih
  | case2 t i m hi other h0 t1 t2 ih =>
    rw [ih.1, ih.2]
    show (if irr then t1.markAddedLiteral other else t1).watches = _ ∧ (if irr then t1.markAddedLiteral other else t1).asg = _
    cases irr
    · exact ⟨rfl, rfl⟩
    · exact ⟨markAddedLiteral_watches _ _, markAddedLiteral_asg _ _⟩
  | case3 t i m hi => exact ⟨rfl, rfl⟩

theorem lgS_watches (s1 : Solver) (R : Ref) (m n h : Nat) :
    ((((s1.lgS4 R m).lgS5 R m).lgS6 R n).lgS7 R h).watches = s1.watches := by
  have e4 : (s1.lgS4 R m).watches = s1.watches := by unfold lgS4; rfl
  have e5 : ∀ t : Solver, (t.lgS5 R m).watches = t.watches := by
    intro t; unfold lgS5 promoteClause; split
    · split <;> rfl
    · rfl
  have e6 : ∀ t : Solver, (t.lgS6 R n).watches = t.watches := by intro t; unfold lgS6; split <;> rfl
  have e7 : ∀ t : Solver, (t.lgS7 R h).watches = t.watches := by intro t; unfold lgS7; split <;> rfl
  rw [e7, e6, e5, e4]

theorem lgS1_watches (s : Solver) (R : Ref) (uip : Lit) : (lgS1 s R uip).watches = s.watches := by
  unfold lgS1; split <;> rfl

/-- The strengthened solver is the tail of a solver with the unwatched watch lists. -/
theorem large_tail (s : Solver) (R : Ref) (uip : Lit) :
    ∃ s7, s.largeOnTheFlyStrengthen R uip = lgTail s7 R ∧ s7.watches = (s.unwatchBlocking uip R).watches ∧
      s7.arena = (s.largeOnTheFlyStrengthen R uip).arena := by
  refine ⟨_, large_eq s R uip, ?_, by rw [large_eq, lgTail_arena]⟩
  rw [lgS_watches, (otfsFilter_watches _ _ _ _ _ _).1]
  show (((lgS1 s R uip).watches.modify uip.toNat (removeBlockingWatch · R))) = (s.watches.modify uip.toNat (removeBlockingWatch · R))
  rw [lgS1_watches]

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The tail of large strengthening: watch the new second literal and update the blocking
  literal of the watch of the first one. -/
theorem lgTail_spec (t : Solver) (R : Ref) {w l1 : Lit} (h0 : t.arena.lit R 0 = w) (h1 : t.arena.lit R 1 = l1)
    (hW : ∀ l, WordsOK (t.watchesOf l).data.toList) (hc : countRef R (t.entries w) = 1) (hwl : w ≠ l1)
    (hvw : w.toNat < t.watches.size) (hvl : l1.toNat < t.watches.size)
    (hbw : w.toNat < 2 ^ 31) (hbl : l1.toNat < 2 ^ 31) (hRb : R.toNat < 2 ^ 31) :
    (∀ l, WordsOK ((lgTail t R).watchesOf l).data.toList) ∧ (lgTail t R).watches.size = t.watches.size ∧
    (∀ l, (lgTail t R).entries l = if l = w then (t.entries w).map (setBlk R l1)
      else if l = l1 then t.entries l ++ [.large w R] else t.entries l) ∧
    (lgTail t R) = { t with watches := (lgTail t R).watches } := by
  have hA := (watchBlocking_adds t l1 w R hvl).entries hW (show WEntry.WF (.large w R) from ⟨hbw, hRb⟩)
  unfold lgTail
  simp only
  rw [show (t.watchBlocking (t.arena.lit R 1) (t.arena.lit R 0) R).arena = t.arena from rfl, h0, h1]
  generalize hs8 : t.watchBlocking l1 w R = s8 at hA ⊢
  have hs8w : s8.watches.size = t.watches.size := by rw [← hs8]; simp [watchBlocking, modifyWatches]
  have hs8f : s8 = { t with watches := s8.watches } := by rw [← hs8]; rfl
  have hw8 : s8.watchesOf w = t.watchesOf w := by
    rw [← hs8, show t.watchBlocking l1 w R = t.modifyWatches l1 _ from rfl,
      modifyWatches_watchesOf _ _ _ hvl, ite_eq_right hwl]
  have hfs := findSet_spec (s8.watchesOf w) R l1 hRb hbl (by rw [hw8]; exact hW w)
    (by rw [hw8]; exact hc)
  obtain ⟨f1, f2, f3⟩ := hfs
  rw [ite_eq_left f1]
  refine ⟨fun l => ?_, by rw [modifyWatches_size', hs8w], fun l => ?_, ?_⟩
  · rw [modifyWatches_watchesOf _ _ _ (by rw [hs8w]; exact hvw)]
    split
    · exact f3
    · exact (hA l).2
  · unfold Solver.entries
    rw [modifyWatches_watchesOf _ _ _ (by rw [hs8w]; exact hvw)]
    split
    · rename_i e; subst e
      rw [f2, hw8]
    · rename_i e
      rw [show parseWatches (s8.watchesOf l).data.toList = s8.entries l from rfl, (hA l).1]
      rfl
  · rw [hs8f]; rfl

end Solver
end LeanKissat
