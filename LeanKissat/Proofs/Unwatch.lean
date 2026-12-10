import LeanKissat.Proofs.LearnRef

/-!
# Removing a large watch (`kissat_unwatch_blocking`)
-/

namespace LeanKissat
namespace Solver
open Arena

/-- Entries kept by `removeBlockingWatch ref`. -/
def keepRef (ref : Ref) : WEntry → Bool
  | .bin _ => true
  | .large _ r => r != ref

theorem drop_cons_getElem {α : Type} (L : List α) (p : Nat) (w : α) (rest : List α) (h : L.drop p = w :: rest) :
    ∃ hp : p < L.length, L[p] = w ∧ L.drop (p + 1) = rest := by
  have hp : p < L.length := by
    apply Classical.byContradiction; intro hn
    rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  rw [List.drop_eq_getElem_cons hp] at h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  exact ⟨hp, h1, h2⟩

theorem wvec_getElem_eq (ws : WVec) (p : Nat) (hp : p < ws.size) : ws[p] = ws.data.toList[p]'(by simpa [WVec.size] using hp) := by
  rfl

theorem wvec_get!_eq (ws : WVec) (p : Nat) (hp : p < ws.data.toList.length) : ws.get! p = ws.data.toList[p] := by
  show ws.data[p]! = _
  rw [getElem!_pos ws.data p (by simpa using hp)]; simp

theorem take_set_one {α : Type} (L : List α) (q : Nat) (v : α) (hq : q < L.length) :
    (L.set q v).take (q + 1) = L.take q ++ [v] := by
  have hq' : q < (L.set q v).length := by simpa using hq
  rw [List.take_succ_eq_append_getElem hq', List.take_set_of_le (Nat.le_refl q), List.getElem_set_self]

theorem take_set_two {α : Type} (L : List α) (q : Nat) (v u : α) (hq : q + 1 < L.length) :
    ((L.set q v).set (q + 1) u).take (q + 2) = L.take q ++ [v, u] := by
  have h1 : q + 1 < (L.set q v).length := by simpa using hq
  rw [show q + 2 = (q + 1) + 1 by omega, take_set_one _ _ _ h1, take_set_one _ _ _ (by omega)]
  simp

theorem blocking_not_binary (b : Lit) (hb : b.toNat < 2 ^ 31) : watchIsBinary (blockingWatch b) = false := by
  have := lt31 hb
  simp only [watchIsBinary, blockingWatch, WATCH_BINARY_BIT, bne_eq_false_iff_eq]; bv_k

theorem binary_is_binary (b : Lit) (hb : b.toNat < 2 ^ 31) : watchIsBinary (binaryWatch b) = true := by
  have := lt31 hb
  simp only [watchIsBinary, binaryWatch, WATCH_BINARY_BIT, bne_iff_ne, ne_eq]; bv_k

theorem largeWatch_eq (r : Ref) (hr : r.toNat < 2 ^ 31) : largeWatch r = r := by
  have := lt31 hr
  simp only [largeWatch]; bv_k

theorem removeBlockingLoop_size (ref : Ref) : ∀ (ws : WVec) (p q : Nat), q ≤ p →
    (removeBlockingLoop ws ref p q).size = ws.size := by
  intro ws p q
  fun_induction removeBlockingLoop ws ref p q with
  | case1 ws p q hp w ws' hb ih => intro h; rw [ih (by omega)]; simp [ws', WVec.size, WVec.set!]
  | case2 ws p q hp w ws' hb t ws'' ht ih => intro h; rw [ih (by omega)]; simp [ws'', ws', WVec.size, WVec.set!]
  | case3 ws p q hp w ws' hb t ws'' ht ih => intro h; rw [ih (by omega)]; simp [ws'', ws', WVec.size, WVec.set!]
  | case4 => intro _; rfl

theorem removeBlockingLoop_spec (ref : Ref) (_href : ref.toNat < 2 ^ 31) :
    ∀ (ws : WVec) (p q : Nat) (R : List WEntry), q ≤ p → ws.data.toList.drop p = encodeWatches R →
    (∀ e ∈ R, e.WF) →
    (removeBlockingLoop ws ref p q).data.toList.take (q + (encodeWatches (R.filter (keepRef ref))).length) =
      ws.data.toList.take q ++ encodeWatches (R.filter (keepRef ref)) := by
  intro ws p q
  fun_induction removeBlockingLoop ws ref p q with
  | case1 ws p q hp w ws' hb ih =>
    intro R hqp hd hwf
    cases R with
    | nil =>
      exfalso
      have h0 : ws.data.toList.drop p = [] := by simpa [encodeWatches] using hd
      rw [List.drop_eq_nil_iff] at h0; simp [WVec.size] at hp h0; omega
    | cons e R =>
    have hL : p < ws.data.toList.length := by simpa [WVec.size] using hp
    have hw : w = ws.data.toList[p] := wvec_getElem_eq ws p hp
    cases e with
    | large b r =>
      exfalso
      have hd' : ws.data.toList.drop p = blockingWatch b :: (largeWatch r :: encodeWatches R) := by
        rw [hd]; simp [encodeWatches, WEntry.words]
      obtain ⟨_, h1, _⟩ := drop_cons_getElem _ _ _ _ hd'
      rw [← hw] at h1
      have := blocking_not_binary b (hwf _ (List.mem_cons_self ..)).1
      rw [← h1] at this; rw [this] at hb; simp at hb
    | bin b =>
      have hd' : ws.data.toList.drop p = binaryWatch b :: encodeWatches R := by
        rw [hd]; simp [encodeWatches, WEntry.words]
      obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
      rw [← hw] at h1
      have hws' : ws'.data.toList = ws.data.toList.set q w := WVec.toList_set! _ _ _
      have ih' := ih R (by omega) (by rw [hws', List.drop_set_of_lt (by omega)]; exact h2)
        (fun e he => hwf e (List.mem_cons_of_mem _ he))
      have hf : (WEntry.bin b :: R).filter (keepRef ref) = WEntry.bin b :: R.filter (keepRef ref) := by
        simp [List.filter, keepRef]
      rw [hf]
      have he : encodeWatches (WEntry.bin b :: R.filter (keepRef ref)) =
          binaryWatch b :: encodeWatches (R.filter (keepRef ref)) := by simp [encodeWatches, WEntry.words]
      rw [he, List.length_cons, show q + ((encodeWatches (R.filter (keepRef ref))).length + 1) =
        q + 1 + (encodeWatches (R.filter (keepRef ref))).length by omega, ih', hws', take_set_one _ _ _ (by omega), h1]
      simp
  | case2 ws p q hp w ws' hb t ws'' ht ih =>
    intro R hqp hd hwf
    have hL : p < ws.data.toList.length := by simpa [WVec.size] using hp
    have hw : w = ws.data.toList[p] := wvec_getElem_eq ws p hp
    cases R with
    | nil =>
      exfalso
      have h0 : ws.data.toList.drop p = [] := by simpa [encodeWatches] using hd
      rw [List.drop_eq_nil_iff] at h0; simp [WVec.size] at hp h0; omega
    | cons e R =>
    cases e with
    | bin b =>
      exfalso
      have hd' : ws.data.toList.drop p = binaryWatch b :: encodeWatches R := by
        rw [hd]; simp [encodeWatches, WEntry.words]
      obtain ⟨_, h1, _⟩ := drop_cons_getElem _ _ _ _ hd'
      rw [← hw] at h1
      have := binary_is_binary b (hwf _ (List.mem_cons_self ..))
      rw [← h1] at this; rw [this] at hb; simp at hb
    | large b r =>
      have hwf0 := hwf _ (List.mem_cons_self ..)
      have hd' : ws.data.toList.drop p = blockingWatch b :: (largeWatch r :: encodeWatches R) := by
        rw [hd]; simp [encodeWatches, WEntry.words]
      obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
      obtain ⟨hp1, h3, h4⟩ := drop_cons_getElem _ _ _ _ h2
      rw [← hw] at h1
      have hws' : ws'.data.toList = ws.data.toList.set q w := WVec.toList_set! _ _ _
      have ht' : t = largeWatch r := by
        show ws'.get! (p + 1) = _
        rw [wvec_get!_eq _ _ (by rw [hws']; simpa using hp1), ]
        simp only [hws']
        rw [List.getElem_set_ne (by omega)]; exact h3
      have hws'' : ws''.data.toList = (ws.data.toList.set q w).set (q + 1) t := by
        rw [show ws''.data.toList = ws'.data.toList.set (q + 1) t from WVec.toList_set! _ _ _, hws']
      have hdrop : ws''.data.toList.drop (p + 2) = encodeWatches R := by
        rw [hws'', List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega),
          show p + 2 = (p + 1) + 1 by omega]; exact h4
      have hr : largeWatch r = r := largeWatch_eq r hwf0.2
      have hne : r ≠ ref := by intro e; apply bne_iff_ne.mp ht; rw [ht', hr, e]
      have ih' := ih R (by omega) hdrop (fun e he => hwf e (List.mem_cons_of_mem _ he))
      have hf : (WEntry.large b r :: R).filter (keepRef ref) = WEntry.large b r :: R.filter (keepRef ref) := by
        have : (r != ref) = true := bne_iff_ne.mpr hne
        simp [List.filter, keepRef, this]
      rw [hf]
      have he : encodeWatches (WEntry.large b r :: R.filter (keepRef ref)) =
          blockingWatch b :: largeWatch r :: encodeWatches (R.filter (keepRef ref)) := by
        simp [encodeWatches, WEntry.words]
      rw [he, List.length_cons, List.length_cons, show q + ((encodeWatches (R.filter (keepRef ref))).length + 1 + 1) =
        q + 2 + (encodeWatches (R.filter (keepRef ref))).length by omega, ih', hws'',
        take_set_two _ _ _ _ (by omega), h1, ht']
      simp
  | case3 ws p q hp w ws' hb t ws'' ht ih =>
    intro R hqp hd hwf
    have hL : p < ws.data.toList.length := by simpa [WVec.size] using hp
    have hw : w = ws.data.toList[p] := wvec_getElem_eq ws p hp
    cases R with
    | nil =>
      exfalso
      have h0 : ws.data.toList.drop p = [] := by simpa [encodeWatches] using hd
      rw [List.drop_eq_nil_iff] at h0; simp [WVec.size] at hp h0; omega
    | cons e R =>
    cases e with
    | bin b =>
      exfalso
      have hd' : ws.data.toList.drop p = binaryWatch b :: encodeWatches R := by
        rw [hd]; simp [encodeWatches, WEntry.words]
      obtain ⟨_, h1, _⟩ := drop_cons_getElem _ _ _ _ hd'
      rw [← hw] at h1
      have := binary_is_binary b (hwf _ (List.mem_cons_self ..))
      rw [← h1] at this; rw [this] at hb; simp at hb
    | large b r =>
      have hwf0 := hwf _ (List.mem_cons_self ..)
      have hd' : ws.data.toList.drop p = blockingWatch b :: (largeWatch r :: encodeWatches R) := by
        rw [hd]; simp [encodeWatches, WEntry.words]
      obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
      obtain ⟨hp1, h3, h4⟩ := drop_cons_getElem _ _ _ _ h2
      rw [← hw] at h1
      have hws' : ws'.data.toList = ws.data.toList.set q w := WVec.toList_set! _ _ _
      have ht' : t = largeWatch r := by
        show ws'.get! (p + 1) = _
        rw [wvec_get!_eq _ _ (by rw [hws']; simpa using hp1), ]
        simp only [hws']
        rw [List.getElem_set_ne (by omega)]; exact h3
      have hws'' : ws''.data.toList = (ws.data.toList.set q w).set (q + 1) t := by
        rw [show ws''.data.toList = ws'.data.toList.set (q + 1) t from WVec.toList_set! _ _ _, hws']
      have hdrop : ws''.data.toList.drop (p + 2) = encodeWatches R := by
        rw [hws'', List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega),
          show p + 2 = (p + 1) + 1 by omega]; exact h4
      have hr : largeWatch r = r := largeWatch_eq r hwf0.2
      have heq : r = ref := by
        have : t = ref := by simpa using ht
        rw [ht', hr] at this; exact this
      have ih' := ih R (by omega) hdrop (fun e he => hwf e (List.mem_cons_of_mem _ he))
      have hf : (WEntry.large b r :: R).filter (keepRef ref) = R.filter (keepRef ref) := by
        simp [List.filter, keepRef, heq]
      rw [hf, ih', hws'', List.take_set_of_le (by omega), List.take_set_of_le (by omega)]
  | case4 ws p q hp =>
    intro R _ hd _
    have : R = [] := by
      have h0 : ws.data.toList.drop p = [] := List.drop_eq_nil_of_le (by simp [WVec.size] at hp; simpa using hp)
      rw [h0] at hd
      cases R with
      | nil => rfl
      | cons e R => cases e <;> simp [encodeWatches, WEntry.words] at hd
    subst this; simp [encodeWatches]

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem encode_filter_length (ref : Ref) : ∀ (E : List WEntry), countRef ref E = 1 →
    (encodeWatches (E.filter (keepRef ref))).length + 2 = (encodeWatches E).length := by
  intro E
  induction E with
  | nil => intro h; simp [countRef] at h
  | cons e E ih =>
    intro h
    cases e with
    | bin b =>
      simp only [countRef] at h
      have := ih h
      simp [List.filter, keepRef, encodeWatches, WEntry.words] at this ⊢; omega
    | large b r =>
      simp only [countRef] at h
      by_cases e : r = ref
      · subst e
        simp at h
        have h0 : ∀ L : List WEntry, countRef r L = 0 → L.filter (keepRef r) = L := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons x L ih' =>
            intro hx
            cases x with
            | bin b' => simp only [countRef] at hx; simp [List.filter, keepRef, ih' hx]
            | large b' r' =>
              simp only [countRef] at hx
              have hr' : r' ≠ r := by intro e; subst e; simp at hx
              have : (r' != r) = true := bne_iff_ne.mpr hr'
              simp [hr'] at hx
              simp [List.filter, keepRef, this, ih' hx]
        simp [List.filter, keepRef, h0 E h, encodeWatches, WEntry.words]
      · simp [e] at h
        have := ih h
        have hb : (r != ref) = true := bne_iff_ne.mpr e
        simp [List.filter, keepRef, hb, encodeWatches, WEntry.words] at this ⊢; omega

theorem removeBlockingWatch_spec (ws : WVec) (ref : Ref) (href : ref.toNat < 2 ^ 31)
    (hW : WordsOK ws.data.toList) (hc : countRef ref (parseWatches ws.data.toList) = 1) :
    (removeBlockingWatch ws ref).data.toList = encodeWatches ((parseWatches ws.data.toList).filter (keepRef ref)) := by
  have he := encode_parse _ hW
  have hwf := parse_wf ws.data.toList
  have hlen := encode_filter_length ref _ hc
  rw [he] at hlen
  have h := removeBlockingLoop_spec ref href ws 0 0 (parseWatches ws.data.toList) (Nat.le_refl _)
    (by rw [List.drop_zero, he]) hwf
  simp only [Nat.zero_add, List.take_zero, List.nil_append] at h
  unfold removeBlockingWatch
  show ((removeBlockingLoop ws ref 0 0).data.shrink (ws.size - 2)).toList = _
  rw [Array.toList_shrink]
  have hsz : ws.size = ws.data.toList.length := by simp [WVec.size]
  rw [hsz, ← hlen, Nat.add_sub_cancel]
  exact h

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem highestLoop_spec (s : Solver) (c : CRef) (size : Nat) (cl : UInt32) (i0 : Nat) :
    ∀ (j hp : Nat) (hl : Lit) (hlev : UInt32), i0 ≤ j → hl = s.crefLit c hp → i0 ≤ hp → hp < size →
      (s.highestLoop c size cl j hp hl hlev).2 = s.crefLit c (s.highestLoop c size cl j hp hl hlev).1 ∧
      i0 ≤ (s.highestLoop c size cl j hp hl hlev).1 ∧ (s.highestLoop c size cl j hp hl hlev).1 < size := by
  intro j hp hl hlev
  fun_induction highestLoop s c size cl j hp hl hlev with
  | case1 j hp hl hlev hj other level hge ih =>
    intro h0 h1 h2 h3
    exact ih (by omega) h1 h2 h3
  | case2 j hp hl hlev hj other level hge heq =>
    intro h0 _ _ _
    exact ⟨rfl, h0, hj⟩
  | case3 j hp hl hlev hj other level hge heq ih =>
    intro h0 _ _ _
    exact ih (by omega) rfl h0 hj
  | case4 j hp hl hlev hj =>
    intro _ h1 h2 h3
    exact ⟨h1, h2, h3⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Arena

theorem lit_setLit_ne (a : Arena) (x : Ref) (i k : Nat) (v : Lit) (h : k ≠ i) :
    (a.setLit x i v).lit x k = a.lit x k := by
  unfold Arena.lit Arena.setLit
  exact U32Vec.get!_set!_ne _ _ _ _ (fun e => h (by unfold litPos at e; omega))

/-- Swapping the literals at positions `i` and `j` of the chain clause `r`. -/
theorem swap_writeOK {a : Arena} (h : a.Layout) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards) {i j : Nat}
    (hi : i < (a.size r).toNat) (hj : j < (a.size r).toNat) (hij : i ≠ j) :
    WriteOK a ((a.setLit r j (a.lit r i)).setLit r i (a.lit r j)) r ∧
    ((a.setLit r j (a.lit r i)).setLit r i (a.lit r j)).litsL r = ((a.litsL r).set j (a.lit r i)).set i (a.lit r j) ∧
    (((a.setLit r j (a.lit r i)).setLit r i (a.lit r j)).litsL r).Perm (a.litsL r) ∧
    ((a.setLit r j (a.lit r i)).setLit r i (a.lit r j)).searched r = a.searched r ∧
    ∀ k, k < (a.size r).toNat → ((a.setLit r j (a.lit r i)).setLit r i (a.lit r j)).lit r k =
      if k = i then a.lit r j else if k = j then a.lit r i else a.lit r k := by
  obtain ⟨w1, l1, s1⟩ := setLit_writeOK h hr hj (a.lit r i)
  have hr1 : r ∈ (a.setLit r j (a.lit r i)).chain 0 (a.setLit r j (a.lit r i)).sizeWards := by rw [w1.chain]; exact hr
  have hsz1 := w1.size r hr
  obtain ⟨w2, l2, s2⟩ := setLit_writeOK w1.layout hr1 (by rw [hsz1]; exact hi) (a.lit r j)
  have hsz2 := w2.size r hr1
  have hlen : (a.litsL r).length = (a.size r).toNat := length_litsL _ _
  have hL : ((a.setLit r j (a.lit r i)).setLit r i (a.lit r j)).litsL r = ((a.litsL r).set j (a.lit r i)).set i (a.lit r j) := by
    rw [l2, l1]
  have gi : (a.litsL r)[i]'(by omega) = a.lit r i := getElem_litsL _ _ _ _
  have gj : (a.litsL r)[j]'(by omega) = a.lit r j := getElem_litsL _ _ _ _
  refine ⟨w1.trans w2, hL, ?_, by rw [s2, s1], fun k hk => ?_⟩
  · rw [hL, ← gi, ← gj]
    exact List.set_set_perm (by omega) (by omega)
  · have hk' : k < (((a.setLit r j (a.lit r i)).setLit r i (a.lit r j)).litsL r).length := by
      rw [length_litsL, hsz2, hsz1]; exact hk
    rw [← getElem_litsL _ _ _ hk']
    simp only [hL, List.getElem_set]
    by_cases e1 : k = i
    · subst e1; simp
    · rw [ite_eq_right (Ne.symm e1)]
      by_cases e2 : k = j
      · subst e2; simp [e1]
      · rw [ite_eq_right (Ne.symm e2), ite_eq_right e1, ite_eq_right e2]; exact getElem_litsL _ _ _ _

end Arena
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem unwatchBlocking_spec {s : Solver} (hW : s.WatchStruct) {lit : Lit} (hl : s.ValidLit lit) {r : Ref}
    (hr : r.toNat < 2 ^ 31) (hc : countRef r (s.entries lit) = 1) :
    (∀ l, (s.unwatchBlocking lit r).entries l = (if l = lit then (s.entries l).filter (keepRef r) else s.entries l) ∧
      WordsOK ((s.unwatchBlocking lit r).watchesOf l).data.toList) ∧
    (s.unwatchBlocking lit r).watches.size = s.watches.size := by
  obtain ⟨_, _, hlw⟩ := validLit_toNat hW hl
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
        have h1 := removeBlockingWatch_spec (s.watchesOf l) r hr (hW.words l) hc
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
  · exact ⟨rfl, hW.words l⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem countRef_zero (r : Ref) : ∀ (L : List WEntry), (∀ b, WEntry.large b r ∉ L) → countRef r L = 0 := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons e L ih =>
    intro h
    cases e with
    | bin b => exact ih (fun b' hb => h b' (List.mem_cons_of_mem _ hb))
    | large b x =>
      simp only [countRef]
      have : x ≠ r := by intro e; subst e; exact h b (List.mem_cons_self ..)
      rw [ite_eq_right this, ih (fun b' hb => h b' (List.mem_cons_of_mem _ hb))]

theorem countRef_filter_self (r : Ref) (L : List WEntry) : countRef r (L.filter (keepRef r)) = 0 := by
  apply countRef_zero; intro b hb
  have := (List.mem_filter.mp hb).2; simp [keepRef] at this

theorem countRef_filter_ne (r x : Ref) (hx : x ≠ r) : ∀ (L : List WEntry),
    countRef x (L.filter (keepRef r)) = countRef x L := by
  intro L
  induction L with
  | nil => rfl
  | cons e L ih =>
    cases e with
    | bin b => simp [List.filter, keepRef, countRef, ih]
    | large b y =>
      by_cases e : y = r
      · subst e
        have : (y != y) = false := by simp
        simp only [List.filter, keepRef, this, countRef, ih, ite_eq_right (Ne.symm hx)]
        simp
      · have : (y != r) = true := bne_iff_ne.mpr e
        simp only [List.filter, keepRef, this, countRef, ih]

theorem count_bin_filter_keepRef (L : List WEntry) (y : Lit) (r : Ref) :
    (L.filter (keepRef r)).count (.bin y) = L.count (.bin y) :=
  List.count_filter (by simp [keepRef])

theorem mem_filter_keepRef {r : Ref} {L : List WEntry} {e : WEntry} :
    e ∈ L.filter (keepRef r) ↔ e ∈ L ∧ ∀ b, e ≠ WEntry.large b r := by
  rw [List.mem_filter]
  cases e with
  | bin b => simp [keepRef]
  | large b x => simp [keepRef]

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem mw_frame (s : Solver) (lit hl' other : Lit) (r : Ref) (A : Arena) :
    (({ s.unwatchBlocking lit r with arena := A } : Solver).watchBlocking hl' other r).vars = s.vars ∧
    (({ s.unwatchBlocking lit r with arena := A } : Solver).watchBlocking hl' other r).delayed = s.delayed ∧
    (({ s.unwatchBlocking lit r with arena := A } : Solver).watchBlocking hl' other r).asg = s.asg ∧
    anaSide (({ s.unwatchBlocking lit r with arena := A } : Solver).watchBlocking hl' other r) = anaSide s ∧
    (({ s.unwatchBlocking lit r with arena := A } : Solver).watchBlocking hl' other r).level = s.level ∧
    (({ s.unwatchBlocking lit r with arena := A } : Solver).watchBlocking hl' other r).propagate = s.propagate ∧
    (({ s.unwatchBlocking lit r with arena := A } : Solver).watchBlocking hl' other r).frameTrail = s.frameTrail ∧
    (({ s.unwatchBlocking lit r with arena := A } : Solver).watchBlocking hl' other r).arena = A ∧
    (({ s.unwatchBlocking lit r with arena := A } : Solver).watchBlocking hl' other r).frameDecision = s.frameDecision ∧
    (({ s.unwatchBlocking lit r with arena := A } : Solver).watchBlocking hl' other r).frameUsed = s.frameUsed :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Moving the watch of position `i ∈ {0,1}` of the live clause `r` to position `j ≥ 2`. -/
theorem moveWatch_ws {s : Solver} (hW : s.WatchStruct) (hl : s.arena.Layout) {r : Ref} (hr : s.LiveRef r)
    {i j : Nat} (hi : i ≤ 1) (hj2 : 2 ≤ j) (hj : j < (s.arena.size r).toNat)
    {t : Solver}
    (ht : t = ({ s.unwatchBlocking (s.arena.lit r i) r with
        arena := (s.arena.setLit r j (s.arena.lit r i)).setLit r i (s.arena.lit r j) } : Solver).watchBlocking
        (s.arena.lit r j) (s.arena.lit r (1 - i)) r) :
    t.WatchStruct ∧ t.arena.Layout ∧ WriteOK s.arena t.arena r ∧ (t.clauseL r).Perm (s.clauseL r) ∧
    (∀ a b, t.BinWatched a b ↔ s.BinWatched a b) ∧ t.arena.lit r i = s.arena.lit r j ∧
    t.asg = s.asg ∧ t.vars = s.vars ∧ anaSide t = anaSide s ∧ t.level = s.level ∧ t.propagate = s.propagate ∧
    t.frameTrail = s.frameTrail ∧ t.frameDecision = s.frameDecision ∧ t.delayed = s.delayed ∧
    t.frameUsed = s.frameUsed := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hW.live r hr
  have hsz3 : 3 ≤ (s.arena.size r).toNat := g1
  generalize hlit : s.arena.lit r i = lit at ht
  generalize hhl : s.arena.lit r j = hl' at ht
  generalize hoth : s.arena.lit r (1 - i) = other at ht
  have hrr : r.toNat < 2 ^ 31 := by
    have := hl.mem_bounds hr.1; have := hl.bound; have := wardsOfClause_pos (s.arena.ext r); omega
  -- distinctness from the clause being duplicate free
  have hnd := g2
  have hget : ∀ k (hk : k < (s.arena.size r).toNat), (s.clauseL r)[k]'(by unfold clauseL; simp; omega) = s.arena.lit r k := by
    intro k hk; unfold clauseL; simp
  have hdist : ∀ a b, a < (s.arena.size r).toNat → b < (s.arena.size r).toNat → a ≠ b → s.arena.lit r a ≠ s.arena.lit r b := by
    intro a b ha hb hab e
    rw [List.Nodup, List.pairwise_iff_getElem] at hnd
    rcases Nat.lt_or_gt_of_ne hab with h' | h'
    · exact hnd a b (by unfold clauseL; simp; omega) (by unfold clauseL; simp; omega) h' (by rw [hget a ha, hget b hb]; exact e)
    · exact hnd b a (by unfold clauseL; simp; omega) (by unfold clauseL; simp; omega) h' (by rw [hget a ha, hget b hb]; exact e.symm)
  have hne1 : hl' ≠ lit := by rw [← hhl, ← hlit]; exact hdist j i hj (by omega) (by omega)
  have hne2 : hl' ≠ other := by rw [← hhl, ← hoth]; exact hdist j (1 - i) hj (by omega) (by omega)
  have hne3 : lit ≠ other := by rw [← hlit, ← hoth]; exact hdist i (1 - i) (by omega) (by omega) (by omega)
  have hwatch : (lit = s.lit0 r ∧ other = s.lit1 r) ∨ (lit = s.lit1 r ∧ other = s.lit0 r) := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · left; exact ⟨hlit.symm, hoth.symm⟩
    · right; exact ⟨hlit.symm, hoth.symm⟩
  have hclit : countRef r (s.entries lit) = 1 := by rcases hwatch with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
  have hcoth : countRef r (s.entries other) = 1 := by rcases hwatch with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] <;> assumption
  have hmem : ∀ k, k < (s.arena.size r).toNat → s.arena.lit r k ∈ s.clauseL r := fun k hk => lit_mem_litsL _ _ _ hk
  have hvlit : s.ValidLit lit := by rw [← hlit]; exact g7 _ (hmem i (by omega))
  have hvhl : s.ValidLit hl' := by rw [← hhl]; exact g7 _ (hmem j hj)
  have hvoth : s.ValidLit other := by rw [← hoth]; exact g7 _ (hmem (1 - i) (by omega))
  obtain ⟨eV, eD, eAsg, eAna, eLev, eProp, eFr, eA, eFd, eFu⟩ := mw_frame s lit hl' other r
    ((s.arena.setLit r j lit).setLit r i hl')
  rw [← ht] at eV eD eAsg eAna eLev eProp eFr eA eFd eFu
  -- step 1: unwatch
  obtain ⟨u1, u2⟩ := unwatchBlocking_spec hW hvlit hrr hclit
  -- step 2: the arena swap
  obtain ⟨sw1, sw2, sw3, sw4, sw5⟩ := swap_writeOK hl hr.1 (i := i) (j := j) (by omega) hj (by omega)
  rw [hlit, hhl] at sw1 sw2 sw3 sw4 sw5
  generalize hs3 : ({ s.unwatchBlocking lit r with arena := (s.arena.setLit r j lit).setLit r i hl' } : Solver) = s3 at ht
  have e3a : s3.arena = (s.arena.setLit r j lit).setLit r i hl' := by rw [← hs3]
  have e3w : s3.watches = (s.unwatchBlocking lit r).watches := by rw [← hs3]
  have e3E : s3.entries = (s.unwatchBlocking lit r).entries := by funext l; simp [entries, watchesOf, e3w]
  -- step 3: the new watch
  have hsz3w : s3.watches.size = s.watches.size := by rw [e3w, u2]
  have ad := watchBlocking_adds s3 hl' other r (by rw [hsz3w]; exact (validLit_toNat hW hvhl).2.2)
  have adE := ad.entries (fun l => by simp only [watchesOf, e3w]; exact (u1 l).2)
    (show WEntry.WF (.large other r) from ⟨(validLit_toNat hW hvoth).2.1, hrr⟩)
  rw [← ht] at adE
  have hent : ∀ l, t.entries l = (if l = hl' then
      ((if l = lit then (s.entries l).filter (keepRef r) else s.entries l) ++ [WEntry.large other r])
      else (if l = lit then (s.entries l).filter (keepRef r) else s.entries l)) := by
    intro l; rw [(adE l).1, e3E, (u1 l).1]
  have hch : t.arena.chain 0 t.arena.sizeWards = s.arena.chain 0 s.arena.sizeWards := by rw [eA]; exact sw1.chain
  have hgar : ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, t.arena.garbage x = s.arena.garbage x := by
    intro x hx; unfold garbage flag; rw [eA, sw1.word0 x hx]
  have hLive : ∀ x, t.LiveRef x ↔ s.LiveRef x := by
    intro x; unfold LiveRef refsL; rw [hch]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hgar x h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hgar x h1]; exact h2⟩
  have hclr : t.clauseL r = ((s.clauseL r).set j lit).set i hl' := by
    rw [clauseL_eq_litsL, eA, sw2]; rfl
  have hperm : (t.clauseL r).Perm (s.clauseL r) := by rw [clauseL_eq_litsL, eA]; exact sw3
  have hcl_other : ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, x ≠ r → t.clauseL x = s.clauseL x := by
    intro x hx hxr; rw [clauseL_eq_litsL, clauseL_eq_litsL, eA]; exact (sw1.others x hx hxr).1
  have hsize_r : (t.arena.size r).toNat = (s.arena.size r).toNat := by rw [eA, sw1.size r hr.1]
  have hlit_t : ∀ k, k < (s.arena.size r).toNat → t.arena.lit r k =
      if k = i then hl' else if k = j then lit else s.arena.lit r k := by
    intro k hk; rw [eA]; exact sw5 k hk
  have hti : t.arena.lit r i = hl' := by rw [hlit_t i (by omega)]; simp
  have hto : t.arena.lit r (1 - i) = other := by
    rw [hlit_t (1 - i) (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hoth]
  have hlit_other : ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, x ≠ r → ∀ k, k < (s.arena.size x).toNat →
      t.arena.lit x k = s.arena.lit x k := by
    intro x hx hxr k hk
    have := (sw1.others x hx hxr).1
    rw [← eA] at this
    have hk' : k < (t.arena.litsL x).length := by rw [length_litsL, eA, sw1.size x hx]; exact hk
    rw [← getElem_litsL _ _ _ hk', ← getElem_litsL _ _ _ (by rw [length_litsL]; exact hk)]
    simp only [this]
  -- counts
  have hcnt_hl : countRef r (s.entries hl') = 0 := by
    apply countRef_zero; intro b hb
    have := (hW.refOK hl' b r hb).2 hr.2
    rcases this.1 with e | e
    · rcases hwatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne1 (e.trans h1.symm)
      · exact hne2 (e.trans h2.symm)
    · rcases hwatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne2 (e.trans h2.symm)
      · exact hne1 (e.trans h1.symm)
  have hcount_ne : ∀ l x, x ≠ r → countRef x (t.entries l) = countRef x (s.entries l) := by
    intro l x hx
    rw [hent]
    by_cases e1 : l = hl' <;> by_cases e2 : l = lit
    · subst e1; exact absurd e2 hne1
    · rw [ite_eq_left e1, ite_eq_right e2, countRef_append]; simp [countRef, Ne.symm hx]
    · rw [ite_eq_right e1, ite_eq_left e2]; exact countRef_filter_ne r x hx _
    · rw [ite_eq_right e1, ite_eq_right e2]
  have hBin : ∀ a b, t.BinWatched a b ↔ s.BinWatched a b := by
    intro a b; unfold BinWatched; rw [hent]
    by_cases e1 : a = hl' <;> by_cases e2 : a = lit
    · subst e1; exact absurd e2 hne1
    · rw [ite_eq_left e1, ite_eq_right e2]; simp
    · rw [ite_eq_right e1, ite_eq_left e2, mem_filter_keepRef]; simp
    · rw [ite_eq_right e1, ite_eq_right e2]
  have hbc : ∀ l y, (t.entries l).count (.bin y) = (s.entries l).count (.bin y) := by
    intro l y; rw [hent]
    by_cases e1 : l = hl' <;> by_cases e2 : l = lit <;>
      simp [e1, e2, hne1, Ne.symm hne1, List.count_append, count_bin_filter_keepRef]
  refine ⟨⟨fun l => (adE l).2, ?_, ?_, ?_, by rw [eD]; exact hW.delayed, ?_,
    by rw [eV]; exact hW.varsBound, binCnt_of_count hbc hW.binCnt, fun l hl => by
      rw [eV] at hl
      have h1 : l ≠ hl' := by intro e; subst e; have := validLit_lt hvhl; omega
      have h2 : l ≠ lit := by intro e; subst e; have := validLit_lt hvlit; omega
      rw [hent, ite_eq_right h1, ite_eq_right h2]; exact hW.high l hl⟩, by rw [eA]; exact sw1.layout, by rw [eA]; exact sw1, hperm, hBin, hti, eAsg, eV, eAna,
    eLev, eProp, eFr, eFd, eD, eFu⟩
  · -- refOK
    intro l b x hm
    rw [hent] at hm
    unfold refsL; rw [hch]
    have old : ∀ (hm' : WEntry.large b x ∈ s.entries l), (x = r → l ≠ lit) →
        x ∈ s.arena.chain 0 s.arena.sizeWards ∧ (t.arena.garbage x = false →
          (l = t.lit0 x ∨ l = t.lit1 x) ∧ b ∈ t.clauseL x) := by
      intro hm' hxl
      obtain ⟨k1, k2⟩ := hW.refOK l b x hm'
      refine ⟨k1, fun hg => ?_⟩
      rw [hgar x k1] at hg
      obtain ⟨k3, k4⟩ := k2 hg
      by_cases hxr : x = r
      · subst hxr
        have hl0 : l = other := by
          rcases k3 with e | e <;> rcases hwatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (e.trans h1.symm) (hxl rfl)
          · exact e.trans h2.symm
          · exact e.trans h2.symm
          · exact absurd (e.trans h1.symm) (hxl rfl)
        refine ⟨?_, hperm.mem_iff.mpr k4⟩
        rw [hl0]
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · right; unfold lit1; exact hto.symm
        · left; unfold lit0; exact hto.symm
      · have hlv := (hW.live x ⟨k1, hg⟩).1
        refine ⟨?_, by rw [hcl_other x k1 hxr]; exact k4⟩
        rcases k3 with e | e
        · left; unfold lit0 at *; rw [hlit_other x k1 hxr 0 (by omega)]; exact e
        · right; unfold lit1 at *; rw [hlit_other x k1 hxr 1 (by omega)]; exact e
    by_cases e1 : l = hl'
    · rw [ite_eq_left e1] at hm
      rcases List.mem_append.mp hm with hm | hm
      · rw [ite_eq_right (by rw [e1]; exact hne1)] at hm
        exact old hm (fun _ => by rw [e1]; exact hne1)
      · simp at hm; obtain ⟨rfl, rfl⟩ := hm
        refine ⟨hr.1, fun _ => ⟨?_, by rw [hperm.mem_iff]; rw [← hoth]; exact hmem _ (by omega)⟩⟩
        rw [e1]
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · left; unfold lit0; exact hti.symm
        · right; unfold lit1; exact hti.symm
    · rw [ite_eq_right e1] at hm
      by_cases e2 : l = lit
      · rw [ite_eq_left e2] at hm
        obtain ⟨hm1, hm2⟩ := mem_filter_keepRef.mp hm
        exact old hm1 (fun hx => absurd (by rw [hx]) (hm2 b))
      · rw [ite_eq_right e2] at hm
        exact old hm (fun _ => e2)
  · -- live
    intro x hx
    have hx' := (hLive x).mp hx
    by_cases hxr : x = r
    · subst hxr
      refine ⟨by rw [hsize_r]; exact g1, by rw [hperm.nodup_iff]; exact g2, by rw [eA, sw4]; exact g3,
        by rw [eA, sw4, ← eA, hsize_r]; exact g4, ?_, ?_, fun y hy => by
          unfold ValidLit; rw [eV]; exact g7 y (hperm.mem_iff.mp hy)⟩
      · rcases (by omega : i = 0 ∨ i = 1) with h0 | h0
        · subst h0
          rw [show t.lit0 x = hl' from hti, hent, ite_eq_left rfl, ite_eq_right hne1, countRef_append, hcnt_hl]; simp [countRef]
        · subst h0
          rw [show t.lit0 x = other from hto, hent, ite_eq_right (Ne.symm hne2), ite_eq_right (Ne.symm hne3)]; exact hcoth
      · rcases (by omega : i = 0 ∨ i = 1) with h0 | h0
        · subst h0
          rw [show t.lit1 x = other from hto, hent, ite_eq_right (Ne.symm hne2), ite_eq_right (Ne.symm hne3)]; exact hcoth
        · subst h0
          rw [show t.lit1 x = hl' from hti, hent, ite_eq_left rfl, ite_eq_right hne1, countRef_append, hcnt_hl]; simp [countRef]
    · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hW.live x hx'
      have hlv : 3 ≤ (s.arena.size x).toNat := k1
      have esz : t.arena.size x = s.arena.size x := by rw [eA]; exact sw1.size x hx'.1
      have esr : t.arena.searched x = s.arena.searched x := by rw [eA]; exact (sw1.others x hx'.1 hxr).2
      refine ⟨by rw [esz]; exact k1, by rw [hcl_other x hx'.1 hxr]; exact k2, by rw [esr]; exact k3,
        by rw [esr, esz]; exact k4, ?_, ?_, fun y hy => by
          rw [hcl_other x hx'.1 hxr] at hy; unfold ValidLit; rw [eV]; exact k7 y hy⟩
      · rw [show t.lit0 x = s.lit0 x by unfold lit0; exact hlit_other x hx'.1 hxr 0 (by omega), hcount_ne _ _ hxr]
        exact k5
      · rw [show t.lit1 x = s.lit1 x by unfold lit1; exact hlit_other x hx'.1 hxr 1 (by omega), hcount_ne _ _ hxr]
        exact k6
  · -- bin
    intro a b hab
    rw [hBin] at hab
    obtain ⟨k1, k2, k3, k4⟩ := hW.bin a b hab
    exact ⟨(hBin b a).mpr k1, by unfold ValidLit; rw [eV]; exact k2, by unfold ValidLit; rw [eV]; exact k3, k4⟩
  · -- watches size
    show 2 * t.vars.toNat ≤ t.watches.size
    have : t.watches.size = s.watches.size := by
      rw [ht]; simp [watchBlocking, modifyWatches]; rw [hsz3w]
    rw [this, eV]; exact hW.watchesSize

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The relation between the solver before and after re-ordering the literals of the live
  clause `r` (watches follow). -/
structure MoveRel (s t : Solver) (r : Ref) : Prop where
  ws : t.WatchStruct
  layout : t.arena.Layout
  write : WriteOK s.arena t.arena r
  perm : (t.clauseL r).Perm (s.clauseL r)
  bin : ∀ a b, t.BinWatched a b ↔ s.BinWatched a b
  asg : t.asg = s.asg
  vars : t.vars = s.vars
  ana : anaSide t = anaSide s
  level : t.level = s.level
  propagate : t.propagate = s.propagate
  frameTrail : t.frameTrail = s.frameTrail
  frameDecision : t.frameDecision = s.frameDecision
  delayed : t.delayed = s.delayed
  frameUsed : t.frameUsed = s.frameUsed

theorem MoveRel.refl {s : Solver} (hW : s.WatchStruct) (hl : s.arena.Layout) (r : Ref) : MoveRel s s r :=
  ⟨hW, hl, WriteOK.refl _ _ hl, List.Perm.refl _, fun _ _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem MoveRel.trans {s t u : Solver} {r : Ref} (h1 : MoveRel s t r) (h2 : MoveRel t u r) : MoveRel s u r :=
  ⟨h2.ws, h2.layout, h1.write.trans h2.write, h2.perm.trans h1.perm, fun a b => (h2.bin a b).trans (h1.bin a b),
   h2.asg.trans h1.asg, h2.vars.trans h1.vars, h2.ana.trans h1.ana, h2.level.trans h1.level,
   h2.propagate.trans h1.propagate, h2.frameTrail.trans h1.frameTrail, h2.frameDecision.trans h1.frameDecision,
   h2.delayed.trans h1.delayed, h2.frameUsed.trans h1.frameUsed⟩

theorem MoveRel.live {s t : Solver} {r : Ref} (h : MoveRel s t r) : ∀ x, t.LiveRef x ↔ s.LiveRef x := by
  intro x; unfold LiveRef refsL; rw [h.write.chain]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by unfold garbage flag at *; rw [← h.write.word0 x h1]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by unfold garbage flag at *; rw [h.write.word0 x h1]; exact h2⟩

theorem MoveRel.clauseL {s t : Solver} {r : Ref} (h : MoveRel s t r) :
    ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, x ≠ r → t.clauseL x = s.clauseL x := by
  intro x hx hxr; rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (h.write.others x hx hxr).1

theorem XInv.of_moveRel {s t : Solver} {r : Ref} (h : MoveRel s t r) (hx : XInv s) : XInv t := by
  have hL : LiveSub s t := fun x hx' => ⟨(h.live x).mp hx', redundant_of_word0 (h.write.word0 x ((h.live x).mp hx').1)⟩
  refine ⟨hx.li.mono (LKey.li (anaSide_li h.ana)) hL,
    hx.fr.mono (LKey.fr (anaSide_li h.ana)) hL (fun x hx => by unfold refsL at *; rw [h.write.chain]; exact hx),
    fun x hx' => ?_,
    fun a b hab => hx.btaut a b ((h.bin a b).mp hab)⟩
  · have h1 := (h.live x).mp hx'
    by_cases hxr : x = r
    · subst hxr
      exact fun y hy hn => hx.taut x h1 y (h.perm.subset hy) (h.perm.subset hn)
    · rw [h.clauseL x h1.1 hxr]; exact hx.taut x h1

theorem MoveRel.irrMono {s t : Solver} {r : Ref} (h : MoveRel s t r) : IrrMono s t := by
  apply IrrMono.of_large
  · intro x h1 h2
    refine ⟨(h.live x).mpr h1, ?_, fun y hy => ?_⟩
    · rw [redundant_of_word0 (h.write.word0 x h1.1)]; exact h2
    · by_cases hxr : x = r
      · subst hxr; exact h.perm.mem_iff.mp hy
      · rw [h.clauseL x h1.1 hxr] at hy; exact hy
  · intro a b hab; exact (h.bin a b).mpr hab
  · intro l hl; unfold RootTrue IsTrue lvl at *; rw [h.asg]; exact hl

theorem anaSide_arena (s : Solver) (A : Arena) : anaSide ({ s with arena := A } : Solver) = anaSide s := rfl

/-- Swapping the two watched literals of a live clause. -/
theorem swap01_rel {s : Solver} (hW : s.WatchStruct) (hl : s.arena.Layout) {r : Ref} (hr : s.LiveRef r) :
    MoveRel s ({ s with arena := (s.arena.setLit r 1 (s.arena.lit r 0)).setLit r 0 (s.arena.lit r 1) } : Solver) r := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hW.live r hr
  obtain ⟨sw1, sw2, sw3, sw4, sw5⟩ := swap_writeOK hl hr.1 (i := 0) (j := 1) (by omega) (by omega) (by omega)
  generalize ht : ({ s with arena := (s.arena.setLit r 1 (s.arena.lit r 0)).setLit r 0 (s.arena.lit r 1) } : Solver) = t
  have eA : t.arena = (s.arena.setLit r 1 (s.arena.lit r 0)).setLit r 0 (s.arena.lit r 1) := by rw [← ht]
  have eW : t.watches = s.watches := by rw [← ht]
  have eE : t.entries = s.entries := by funext l; simp [entries, watchesOf, eW]
  have eV : t.vars = s.vars := by rw [← ht]
  have hch : t.arena.chain 0 t.arena.sizeWards = s.arena.chain 0 s.arena.sizeWards := by rw [eA]; exact sw1.chain
  have hgar : ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, t.arena.garbage x = s.arena.garbage x := by
    intro x hx; unfold garbage flag; rw [eA, sw1.word0 x hx]
  have hperm : (t.clauseL r).Perm (s.clauseL r) := by rw [clauseL_eq_litsL, eA]; exact sw3
  have hl0 : t.lit0 r = s.lit1 r := by unfold lit0 lit1; rw [eA, sw5 0 (by omega)]; simp
  have hl1 : t.lit1 r = s.lit0 r := by unfold lit0 lit1; rw [eA, sw5 1 (by omega)]; simp
  have hlit_other : ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, x ≠ r → ∀ k, k < (s.arena.size x).toNat →
      t.arena.lit x k = s.arena.lit x k := by
    intro x hx hxr k hk
    have := (sw1.others x hx hxr).1
    rw [← eA] at this
    have hk' : k < (t.arena.litsL x).length := by rw [length_litsL, eA, sw1.size x hx]; exact hk
    rw [← getElem_litsL _ _ _ hk', ← getElem_litsL _ _ _ (by rw [length_litsL]; exact hk)]
    simp only [this]
  have hcl_other : ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, x ≠ r → t.clauseL x = s.clauseL x := by
    intro x hx hxr; rw [clauseL_eq_litsL, clauseL_eq_litsL, eA]; exact (sw1.others x hx hxr).1
  have hLive : ∀ x, t.LiveRef x ↔ s.LiveRef x := by
    intro x; unfold LiveRef refsL; rw [hch]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hgar x h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hgar x h1]; exact h2⟩
  refine ⟨⟨fun l => by simp only [watchesOf, eW]; exact hW.words l, ?_, ?_, ?_, by rw [← ht]; exact hW.delayed,
    by rw [eW, eV]; exact hW.watchesSize, by rw [eV]; exact hW.varsBound, by rw [eE]; exact hW.binCnt,
    fun l hl => by rw [eE]; rw [eV] at hl; exact hW.high l hl⟩,
    by rw [eA]; exact sw1.layout,
    by rw [eA]; exact sw1, hperm, fun a b => by unfold BinWatched; rw [eE], by rw [← ht], eV, by rw [← ht]; exact anaSide_arena _ _,
    by rw [← ht], by rw [← ht], by rw [← ht], by rw [← ht], by rw [← ht], by rw [← ht]⟩
  · intro l b x hm
    rw [eE] at hm
    obtain ⟨k1, k2⟩ := hW.refOK l b x hm
    unfold refsL; rw [hch]
    refine ⟨k1, fun hg => ?_⟩
    rw [hgar x k1] at hg
    obtain ⟨k3, k4⟩ := k2 hg
    by_cases hxr : x = r
    · subst hxr
      exact ⟨by rw [hl0, hl1]; exact k3.symm, hperm.mem_iff.mpr k4⟩
    · have hlv := (hW.live x ⟨k1, hg⟩).1
      refine ⟨?_, by rw [hcl_other x k1 hxr]; exact k4⟩
      rcases k3 with e | e
      · left; unfold lit0 at *; rw [hlit_other x k1 hxr 0 (by omega)]; exact e
      · right; unfold lit1 at *; rw [hlit_other x k1 hxr 1 (by omega)]; exact e
  · intro x hx
    have hx' := (hLive x).mp hx
    by_cases hxr : x = r
    · subst hxr
      have esz : t.arena.size x = s.arena.size x := by rw [eA]; exact sw1.size x hx'.1
      refine ⟨by rw [esz]; exact g1, by rw [hperm.nodup_iff]; exact g2, by rw [eA, sw4]; exact g3,
        by rw [eA, sw4, ← eA, esz]; exact g4, by rw [hl0, eE]; exact g6, by rw [hl1, eE]; exact g5,
        fun y hy => by unfold ValidLit; rw [eV]; exact g7 y (hperm.mem_iff.mp hy)⟩
    · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hW.live x hx'
      have hlv : 3 ≤ (s.arena.size x).toNat := k1
      have esz : t.arena.size x = s.arena.size x := by rw [eA]; exact sw1.size x hx'.1
      have esr : t.arena.searched x = s.arena.searched x := by rw [eA]; exact (sw1.others x hx'.1 hxr).2
      refine ⟨by rw [esz]; exact k1, by rw [hcl_other x hx'.1 hxr]; exact k2, by rw [esr]; exact k3,
        by rw [esr, esz]; exact k4, ?_, ?_, fun y hy => by
          rw [hcl_other x hx'.1 hxr] at hy; unfold ValidLit; rw [eV]; exact k7 y hy⟩
      · rw [show t.lit0 x = s.lit0 x by unfold lit0; exact hlit_other x hx'.1 hxr 0 (by omega), eE]; exact k5
      · rw [show t.lit1 x = s.lit1 x by unfold lit1; exact hlit_other x hx'.1 hxr 1 (by omega), eE]; exact k6
  · intro a b hab
    have hab' : s.BinWatched a b := by unfold BinWatched at *; rw [eE] at hab; exact hab
    obtain ⟨k1, k2, k3, k4⟩ := hW.bin a b hab'
    exact ⟨by unfold BinWatched at *; rw [eE]; exact k1, by unfold ValidLit; rw [eV]; exact k2,
      by unfold ValidLit; rw [eV]; exact k3, k4⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem moveHighest_rel {s : Solver} (hW : s.WatchStruct) (hl : s.arena.Layout) {r : Ref} (hr : s.LiveRef r)
    (cl : UInt32) {i : Nat} (hi : i ≤ 1) :
    MoveRel s (s.moveHighest (.large r) (s.arena.size r).toNat cl i) r := by
  have hsz3 := (hW.live r hr).1
  unfold moveHighest
  dsimp only
  obtain ⟨h1, h2, h3⟩ := highestLoop_spec s (.large r) (s.arena.size r).toNat cl i (i + 1) i (s.crefLit (.large r) i)
    (s.level' (s.crefLit (.large r) i)) (by omega) rfl (Nat.le_refl _) (by omega)
  generalize s.highestLoop (.large r) (s.arena.size r).toNat cl (i + 1) i (s.crefLit (.large r) i)
    (s.level' (s.crefLit (.large r) i)) = H at h1 h2 h3 ⊢
  obtain ⟨hp, hlit⟩ := H
  dsimp only at h1 h2 h3 ⊢
  split
  · exact MoveRel.refl hW hl r
  rename_i hne
  have hne' : hp ≠ i := by simpa using hne
  have hcl : ∀ (t : Solver) k, t.crefLit (.large r) k = t.arena.lit r k := fun _ _ => rfl
  rw [hcl] at h1
  by_cases hgt : hp > 1
  · simp only [hgt, ite_true]
    obtain ⟨sw1, sw2, sw3, sw4, sw5⟩ := swap_writeOK hl hr.1 (i := i) (j := hp) (by omega) h3 (by omega)
    have hread : ∀ k, k < (s.arena.size r).toNat →
        ((s.arena.setLit r hp (s.arena.lit r i)).setLit r i (s.arena.lit r hp)).lit r k =
          if k = i then s.arena.lit r hp else if k = hp then s.arena.lit r i else s.arena.lit r k := sw5
    have e1 : ((s.arena.setLit r hp (s.arena.lit r i)).setLit r i (s.arena.lit r hp)).lit r i = s.arena.lit r hp := by
      rw [hread i (by omega)]; simp
    have e2 : ((s.arena.setLit r hp (s.arena.lit r i)).setLit r i (s.arena.lit r hp)).lit r (1 - i) =
        s.arena.lit r (1 - i) := by
      rw [hread (1 - i) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have key : ∀ t, t = ({ s.unwatchBlocking (s.arena.lit r i) r with arena := (s.arena.setLit r hp (s.arena.lit r i)).setLit r i (s.arena.lit r hp) } : Solver).watchBlocking (s.arena.lit r hp) (s.arena.lit r (1 - i)) r → MoveRel s t r := by
      intro t ht
      obtain ⟨m1, m2, m3, m4, m5, _, m7, m8, m9, m10, m11, m12, m12', m13, m14⟩ := moveWatch_ws hW hl hr hi hgt h3 ht
      exact ⟨m1, m2, m3, m4, m5, m7, m8, m9, m10, m11, m12, m12', m13, m14⟩
    apply key
    rw [h1]
    have f1 : ({ s.unwatchBlocking (s.arena.lit r i) r with arena := (s.arena.setLit r hp (s.arena.lit r i)).setLit r i (s.arena.lit r hp) } : Solver).crefLit (.large r) i = s.arena.lit r hp := e1
    have f2 : ({ s.unwatchBlocking (s.arena.lit r i) r with arena := (s.arena.setLit r hp (s.arena.lit r i)).setLit r i (s.arena.lit r hp) } : Solver).crefLit (.large r) (1 - i) = s.arena.lit r (1 - i) := e2
    show (({ s.unwatchBlocking (s.arena.lit r i) r with arena := (s.arena.setLit r hp (s.arena.lit r i)).setLit r i (s.arena.lit r hp) } : Solver).watchBlocking (({ s.unwatchBlocking (s.arena.lit r i) r with arena := (s.arena.setLit r hp (s.arena.lit r i)).setLit r i (s.arena.lit r hp) } : Solver).crefLit (.large r) i) (({ s.unwatchBlocking (s.arena.lit r i) r with arena := (s.arena.setLit r hp (s.arena.lit r i)).setLit r i (s.arena.lit r hp) } : Solver).crefLit (.large r) (1 - i)) r) = _
    rw [f1, f2]

  · have hp1 : hp = 1 := by omega
    have hi0 : i = 0 := by omega
    subst hp1; subst hi0
    simp only [hgt, ite_false]
    rw [h1]
    exact swap01_rel hW hl hr

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The literal found by `highestLoop` is on the conflict level `cl` when no literal is above `cl`
  and some literal (or the current one) is on it. -/
theorem highestLoop_level (s : Solver) (c : CRef) (size : Nat) (cl : UInt32) :
    ∀ (j hp : Nat) (hl : Lit) (hlev : UInt32), hlev = s.level' hl → hlev.toNat ≤ cl.toNat →
      (∀ k, j ≤ k → k < size → (s.level' (s.crefLit c k)).toNat ≤ cl.toNat) →
      (hlev = cl ∨ ∃ k, j ≤ k ∧ k < size ∧ s.level' (s.crefLit c k) = cl) →
      s.level' (s.highestLoop c size cl j hp hl hlev).2 = cl := by
  intro j hp hl hlev
  fun_induction highestLoop s c size cl j hp hl hlev with
  | case1 j hp hl hlev hj other level hge ih =>
    intro e hle hall hw
    refine ih e hle (fun k hk1 hk2 => hall k (by omega) hk2) ?_
    rcases hw with hw | ⟨k, hk1, hk2, hk3⟩
    · exact Or.inl hw
    · by_cases hkj : k = j
      · subst hkj
        left
        have h1 : level.toNat ≤ hlev.toNat := UInt32.le_iff_toNat_le.mp hge
        have h2 : level = cl := hk3
        rw [h2] at h1
        exact UInt32.toNat_inj.mp (by omega)
      · exact Or.inr ⟨k, by omega, hk2, hk3⟩
  | case2 j hp hl hlev hj other level hge heq =>
    intro _ _ _ _
    exact beq_iff_eq.mp heq
  | case3 j hp hl hlev hj other level hge heq ih =>
    intro e hle hall hw
    have hlj := hall j (Nat.le_refl _) hj
    refine ih rfl hlj (fun k hk1 hk2 => hall k (by omega) hk2) ?_
    have hgt : hlev.toNat < level.toNat := UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp hge)
    rcases hw with hw | ⟨k, hk1, hk2, hk3⟩
    · exfalso; rw [hw] at hgt
      have e : level.toNat = (s.level' (s.crefLit c j)).toNat := rfl
      omega
    · by_cases hkj : k = j
      · subst hkj; exfalso; exact heq (beq_iff_eq.mpr hk3)
      · exact Or.inr ⟨k, by omega, hk2, hk3⟩
  | case4 j hp hl hlev hj =>
    intro e _ _ hw
    rcases hw with hw | ⟨k, hk1, hk2, _⟩
    · rw [← e]; exact hw
    · omega

/-- The arena after `moveHighest`: the literal at `i` is swapped with the one found. -/
theorem moveHighest_arena (s : Solver) (r : Ref) (n : Nat) (cl : UInt32) (i : Nat) :
    (s.moveHighest (.large r) n cl i).arena =
      if (s.highestLoop (.large r) n cl (i + 1) i (s.crefLit (.large r) i) (s.level' (s.crefLit (.large r) i))).1 == i
      then s.arena
      else (s.arena.setLit r (s.highestLoop (.large r) n cl (i + 1) i (s.crefLit (.large r) i)
          (s.level' (s.crefLit (.large r) i))).1 (s.arena.lit r i)).setLit r i
        (s.highestLoop (.large r) n cl (i + 1) i (s.crefLit (.large r) i) (s.level' (s.crefLit (.large r) i))).2 := by
  unfold moveHighest
  dsimp only
  generalize s.highestLoop (.large r) n cl (i + 1) i (s.crefLit (.large r) i) (s.level' (s.crefLit (.large r) i)) = H
  obtain ⟨hp, hlit⟩ := H
  dsimp only
  split
  · rfl
  · by_cases hg : hp > 1
    · simp only [hg, ite_true]; rfl
    · simp only [hg, ite_false]; rfl

/-- After `moveHighest` at `0` and at `1` on a large conflict with no literal above `cl` and some on
  `cl`, the first literal is on `cl` (C relies on this without asserting it). -/
theorem moveHighest01_level {s : Solver} (hl : s.arena.Layout) {r : Ref} (hr : r ∈ s.arena.chain 0 s.arena.sizeWards)
    (cl : UInt32) (hsz : 3 ≤ (s.arena.size r).toNat)
    (hmax : ∀ k, k < (s.arena.size r).toNat → (s.level' (s.arena.lit r k)).toNat ≤ cl.toNat)
    (hex : ∃ k, k < (s.arena.size r).toNat ∧ s.level' (s.arena.lit r k) = cl)
    (hasg : ((s.moveHighest (.large r) (s.arena.size r).toNat cl 0).moveHighest (.large r)
      (s.arena.size r).toNat cl 1).asg = s.asg) :
    ((s.moveHighest (.large r) (s.arena.size r).toNat cl 0).moveHighest (.large r) (s.arena.size r).toNat cl 1).level'
      (((s.moveHighest (.large r) (s.arena.size r).toNat cl 0).moveHighest (.large r)
        (s.arena.size r).toNat cl 1).arena.lit r 0) = cl := by
  -- the first move puts a literal on `cl` at position `0`
  have hH := highestLoop_spec s (.large r) (s.arena.size r).toNat cl 0 1 0 (s.crefLit (.large r) 0)
    (s.level' (s.crefLit (.large r) 0)) (by omega) rfl (Nat.le_refl _) (by omega)
  have hL := highestLoop_level s (.large r) (s.arena.size r).toNat cl 1 0 (s.crefLit (.large r) 0)
    (s.level' (s.crefLit (.large r) 0)) rfl (hmax 0 (by omega)) (fun k _ hk => hmax k hk) (by
      obtain ⟨k, hk, hkc⟩ := hex
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl hkc
      · exact Or.inr ⟨k, by omega, hk, hkc⟩)
  have e1 := moveHighest_arena s r (s.arena.size r).toNat cl 0
  generalize s.highestLoop (.large r) (s.arena.size r).toNat cl (0 + 1) 0 (s.crefLit (.large r) 0)
    (s.level' (s.crefLit (.large r) 0)) = H at hH hL e1
  obtain ⟨hp, hlit⟩ := H
  dsimp only at hH hL e1
  have h1 := hH.1
  have h3 := hH.2.2
  have hlit0 : (s.moveHighest (.large r) (s.arena.size r).toNat cl 0).arena.lit r 0 = hlit := by
    rw [e1]
    split
    · rename_i he; rw [h1, show hp = 0 from by simpa using he]; rfl
    · rename_i he
      have hne : hp ≠ 0 := by simpa using he
      obtain ⟨-, -, -, -, sw⟩ := Arena.swap_writeOK hl hr (i := 0) (j := hp) (by omega) h3 (Ne.symm hne)
      have h1' : hlit = s.arena.lit r hp := h1
      rw [h1', sw 0 (by omega), ite_eq_left rfl]
  -- the second move keeps position `0`
  have m1 := moveHighest_arena (s.moveHighest (.large r) (s.arena.size r).toNat cl 0) r (s.arena.size r).toNat cl 1
  have g2 := (highestLoop_spec (s.moveHighest (.large r) (s.arena.size r).toNat cl 0) (.large r)
    (s.arena.size r).toNat cl 1 2 1 ((s.moveHighest (.large r) (s.arena.size r).toNat cl 0).crefLit (.large r) 1)
    ((s.moveHighest (.large r) (s.arena.size r).toNat cl 0).level'
      ((s.moveHighest (.large r) (s.arena.size r).toNat cl 0).crefLit (.large r) 1)) (by omega) rfl (Nat.le_refl _)
    (by omega)).2.1
  have hlit1 : ((s.moveHighest (.large r) (s.arena.size r).toNat cl 0).moveHighest (.large r)
      (s.arena.size r).toNat cl 1).arena.lit r 0 = (s.moveHighest (.large r) (s.arena.size r).toNat cl 0).arena.lit r 0 := by
    rw [m1]
    generalize (s.moveHighest (.large r) (s.arena.size r).toNat cl 0).highestLoop (.large r) (s.arena.size r).toNat cl
      (1 + 1) 1 ((s.moveHighest (.large r) (s.arena.size r).toNat cl 0).crefLit (.large r) 1)
      ((s.moveHighest (.large r) (s.arena.size r).toNat cl 0).level'
        ((s.moveHighest (.large r) (s.arena.size r).toNat cl 0).crefLit (.large r) 1)) = G at g2 ⊢
    split
    · rfl
    · rw [Arena.lit_setLit_ne _ _ _ _ _ (by omega), Arena.lit_setLit_ne _ _ _ _ _ (by omega)]
  rw [hlit1, hlit0]; unfold level' at hL ⊢; rw [hasg]; exact hL

/-- `highestLoop` finds a literal of maximal level among `hl` and `conflict[j..size)` when all are at most
  `cl`. -/
theorem highestLoop_max (s : Solver) (c : CRef) (size : Nat) (cl : UInt32) :
    ∀ (j hp : Nat) (hl : Lit) (hlev : UInt32), hlev = s.level' hl → hlev.toNat ≤ cl.toNat →
      (∀ k, j ≤ k → k < size → (s.level' (s.crefLit c k)).toNat ≤ cl.toNat) →
      hlev.toNat ≤ (s.level' (s.highestLoop c size cl j hp hl hlev).2).toNat ∧
      ∀ k, j ≤ k → k < size →
        (s.level' (s.crefLit c k)).toNat ≤ (s.level' (s.highestLoop c size cl j hp hl hlev).2).toNat := by
  intro j hp hl hlev
  fun_induction highestLoop s c size cl j hp hl hlev with
  | case1 j hp hl hlev hj other level hge ih =>
    intro e hle hall
    obtain ⟨a, b⟩ := ih e hle (fun k hk1 hk2 => hall k (by omega) hk2)
    refine ⟨a, fun k hk1 hk2 => ?_⟩
    by_cases hkj : k = j
    · subst hkj
      have h1 : level.toNat ≤ hlev.toNat := UInt32.le_iff_toNat_le.mp hge
      have e' : level.toNat = (s.level' (s.crefLit c k)).toNat := rfl
      omega
    · exact b k (by omega) hk2
  | case2 j hp hl hlev hj other level hge heq =>
    intro _ hle hall
    have h2 : (s.level' other).toNat = cl.toNat := congrArg UInt32.toNat (beq_iff_eq.mp heq)
    refine ⟨?_, fun k hk1 hk2 => ?_⟩
    · show hlev.toNat ≤ (s.level' other).toNat; omega
    · show _ ≤ (s.level' other).toNat; have := hall k hk1 hk2; omega
  | case3 j hp hl hlev hj other level hge heq ih =>
    intro e hle hall
    have hlj := hall j (Nat.le_refl _) hj
    obtain ⟨a, b⟩ := ih rfl hlj (fun k hk1 hk2 => hall k (by omega) hk2)
    have hgt : hlev.toNat < level.toNat := UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp hge)
    refine ⟨by omega, fun k hk1 hk2 => ?_⟩
    by_cases hkj : k = j
    · subst hkj; exact a
    · exact b k (by omega) hk2
  | case4 j hp hl hlev hj =>
    intro e _ _
    exact ⟨by subst e; exact Nat.le_refl _, fun k hk1 hk2 => by omega⟩

/-- The literals after one `moveHighest` on a large clause: the literal at `i` is swapped with the one
  found by `highestLoop`. -/
theorem moveHighest_lit {s : Solver} (hl : s.arena.Layout) {r : Ref} (hr : r ∈ s.arena.chain 0 s.arena.sizeWards)
    (cl : UInt32) {n i : Nat} (hn : (s.arena.size r).toNat = n) (hi : i < n) :
    WriteOK s.arena (s.moveHighest (.large r) n cl i).arena r ∧
    ∀ k, k < n → (s.moveHighest (.large r) n cl i).arena.lit r k =
      if k = i then (s.highestLoop (.large r) n cl (i + 1) i (s.crefLit (.large r) i)
          (s.level' (s.crefLit (.large r) i))).2
      else if k = (s.highestLoop (.large r) n cl (i + 1) i (s.crefLit (.large r) i)
          (s.level' (s.crefLit (.large r) i))).1 then s.arena.lit r i else s.arena.lit r k := by
  have e1 := moveHighest_arena s r n cl i
  have hH := highestLoop_spec s (.large r) n cl i (i + 1) i (s.crefLit (.large r) i)
    (s.level' (s.crefLit (.large r) i)) (by omega) rfl (Nat.le_refl _) hi
  rw [e1]
  generalize s.highestLoop (.large r) n cl (i + 1) i (s.crefLit (.large r) i)
    (s.level' (s.crefLit (.large r) i)) = H at hH ⊢
  obtain ⟨hp, hlit⟩ := H
  obtain ⟨h1, _, h3⟩ := hH
  dsimp only at h1 h3 ⊢
  have h1' : hlit = s.arena.lit r hp := h1
  by_cases he : (hp == i) = true
  · rw [ite_eq_left he]
    have hpi : hp = i := beq_iff_eq.mp he
    subst hpi
    refine ⟨WriteOK.refl _ _ hl, fun k _ => ?_⟩
    by_cases e : k = hp
    · subst e; simp [h1']
    · simp [e]
  · rw [ite_eq_right he]
    have hne : hp ≠ i := fun e => he (beq_iff_eq.mpr e)
    obtain ⟨w, -, -, -, sw⟩ := Arena.swap_writeOK hl hr (i := i) (j := hp) (by omega) (by omega) (Ne.symm hne)
    rw [h1']
    exact ⟨w, fun k hk => sw k (by omega)⟩

/-- After `moveHighest` at `0` and at `1` on a large conflict with no literal above `cl`, the second
  literal has the highest level of the literals at positions `≥ 1`. -/
theorem moveHighest01_second {s : Solver} (hl : s.arena.Layout) {r : Ref} (hr : r ∈ s.arena.chain 0 s.arena.sizeWards)
    (cl : UInt32) (hsz : 3 ≤ (s.arena.size r).toNat)
    (hmax : ∀ k, k < (s.arena.size r).toNat → (s.level' (s.arena.lit r k)).toNat ≤ cl.toNat)
    (hasg : (s.moveHighest (.large r) (s.arena.size r).toNat cl 0).asg = s.asg) :
    ∀ k, 1 ≤ k → k < (s.arena.size r).toNat →
      (s.level' (((s.moveHighest (.large r) (s.arena.size r).toNat cl 0).moveHighest (.large r)
        (s.arena.size r).toNat cl 1).arena.lit r k)).toNat ≤
      (s.level' (((s.moveHighest (.large r) (s.arena.size r).toNat cl 0).moveHighest (.large r)
        (s.arena.size r).toNat cl 1).arena.lit r 1)).toNat := by
  obtain ⟨w1, l1⟩ := moveHighest_lit hl hr cl (i := 0) rfl (by omega)
  have hH := highestLoop_spec s (.large r) (s.arena.size r).toNat cl 0 (0 + 1) 0 (s.crefLit (.large r) 0)
    (s.level' (s.crefLit (.large r) 0)) (by omega) rfl (Nat.le_refl _) (by omega)
  generalize s.moveHighest (.large r) (s.arena.size r).toNat cl 0 = m at w1 l1 hasg ⊢
  have eL : ∀ x, m.level' x = s.level' x := by intro x; unfold level'; rw [hasg]
  -- the literals of `m` are literals of `s`
  have hm : ∀ k, k < (s.arena.size r).toNat → (m.level' (m.crefLit (.large r) k)).toNat ≤ cl.toNat := by
    intro k hk
    show (m.level' (m.arena.lit r k)).toNat ≤ cl.toNat
    rw [eL, l1 k hk]
    split
    · rw [hH.1]; exact hmax _ hH.2.2
    · split
      · exact hmax 0 (by omega)
      · exact hmax k hk
  have hr1 : r ∈ m.arena.chain 0 m.arena.sizeWards := by rw [w1.chain]; exact hr
  obtain ⟨_, l2⟩ := moveHighest_lit w1.layout hr1 cl (i := 1) (n := (s.arena.size r).toNat) (by rw [w1.size r hr]) (by omega)
  obtain ⟨a, b⟩ := highestLoop_max m (.large r) (s.arena.size r).toNat cl (1 + 1) 1 (m.crefLit (.large r) 1)
    (m.level' (m.crefLit (.large r) 1)) rfl (hm 1 (by omega)) (fun k _ hk => hm k hk)
  intro k hk1 hk2
  rw [l2 1 (by omega), ite_eq_left rfl, l2 k hk2, ← eL, ← eL]
  split
  · exact Nat.le_refl _
  · split
    · exact a
    · exact b k (by omega) hk2

theorem clStep {s : Solver} {c : CRef} {i : Nat} {jl cl : UInt32} {on : Nat} {fl : Lit}
    {jl' cl' : UInt32} {on' : Nat} {fl' : Lit} (hL : s.level < INVALID_LEVEL)
    (hall : ∀ k, k ≤ i → s.level' (s.crefLit c k) ≤ s.level)
    (hinv : (i = 0 ∧ cl = INVALID_LEVEL) ∨ (1 ≤ i ∧ (∃ k, k < i ∧ fl = s.crefLit c k ∧ s.level' fl = cl) ∧
        ∀ k, k < i → s.level' (s.crefLit c k) ≤ cl))
    (hstep : (if (cl == INVALID_LEVEL || Decidable.decide (cl < s.level' (s.crefLit c i))) = true then
        (cl, s.level' (s.crefLit c i), 1, s.crefLit c i)
      else ((if (jl == INVALID_LEVEL || Decidable.decide (jl < s.level' (s.crefLit c i))) = true then
          s.level' (s.crefLit c i) else jl), cl,
        (if (cl == s.level' (s.crefLit c i)) = true then on + 1 else on), fl)) = (jl', cl', on', fl')) :
    (∃ k, k < i + 1 ∧ fl' = s.crefLit c k ∧ s.level' fl' = cl') ∧
      ∀ k, k < i + 1 → s.level' (s.crefLit c k) ≤ cl' := by
  have hli : s.level' (s.crefLit c i) ≤ s.level := hall i (Nat.le_refl _)
  have hinvL : s.level' (s.crefLit c i) ≠ INVALID_LEVEL := by
    intro e; rw [e] at hli; exact absurd (UInt32.lt_of_le_of_lt hli hL) (UInt32.lt_irrefl _)
  split at hstep
  · rename_i hc
    simp only [Prod.mk.injEq] at hstep
    obtain ⟨_, rfl, _, rfl⟩ := hstep
    refine ⟨⟨i, by omega, rfl, rfl⟩, fun k hk => ?_⟩
    by_cases e : k = i
    · subst e; exact UInt32.le_refl _
    · rcases hinv with ⟨h0, _⟩ | ⟨h1, ⟨k0, hk0, hfl, hcl⟩, h3⟩
      · omega
      · have hclL : cl ≠ INVALID_LEVEL := by
          rw [← hcl, hfl]; intro e
          have := hall k0 (by omega); rw [e] at this; exact absurd (UInt32.lt_of_le_of_lt this hL) (UInt32.lt_irrefl _)
        simp only [Bool.or_eq_true, beq_iff_eq, hclL, false_or, decide_eq_true_eq] at hc
        exact UInt32.le_of_lt (UInt32.lt_of_le_of_lt (h3 k (by omega)) hc)
  · rename_i hc
    simp only [Prod.mk.injEq] at hstep
    obtain ⟨_, rfl, _, rfl⟩ := hstep
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
    obtain ⟨hc1, hc2⟩ := hc
    rcases hinv with ⟨_, h0⟩ | ⟨h1, ⟨k0, hk0, hfl, hcl⟩, h3⟩
    · exact absurd h0 hc1
    · refine ⟨⟨k0, by omega, hfl, hcl⟩, fun k hk => ?_⟩
      by_cases e : k = i
      · subst e; exact UInt32.not_lt.mp hc2
      · exact h3 k (by omega)

theorem conflictLevelLoop_spec (s : Solver) (c : CRef) (size : Nat) (hL : s.level < INVALID_LEVEL)
    (hall : ∀ k, k < size → s.level' (s.crefLit c k) ≤ s.level) :
    ∀ (i : Nat) (jl cl : UInt32) (on : Nat) (fl : Lit), i ≤ size →
      ((i = 0 ∧ cl = INVALID_LEVEL) ∨ (1 ≤ i ∧ (∃ k, k < i ∧ fl = s.crefLit c k ∧ s.level' fl = cl) ∧
        ∀ k, k < i → s.level' (s.crefLit c k) ≤ cl)) → 1 ≤ size →
      (∃ k, k < size ∧ (s.conflictLevelLoop c size i jl cl on fl).2.2.2 = s.crefLit c k ∧
        s.level' (s.conflictLevelLoop c size i jl cl on fl).2.2.2 = (s.conflictLevelLoop c size i jl cl on fl).2.1) ∧
      ∀ k, k < size → s.level' (s.crefLit c k) ≤ (s.conflictLevelLoop c size i jl cl on fl).2.1 := by
  intro i jl cl on fl
  fun_induction conflictLevelLoop s c size i jl cl on fl with
  | case1 i jl cl on fl hi lit litLevel jl' cl' on' fl' hstep hbrk =>
    intro _ hinv _
    obtain ⟨⟨k, hk, h1, h2⟩, h3⟩ := clStep hL (fun k hk => hall k (by omega)) hinv hstep
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbrk
    refine ⟨⟨k, by omega, h1, h2⟩, fun k' hk' => ?_⟩
    by_cases e : k' < i + 1
    · exact h3 k' e
    · show s.level' (s.crefLit c k') ≤ cl'
      rw [hbrk.2]; exact hall k' hk'
  | case2 i jl cl on fl hi lit litLevel jl' cl' on' fl' hstep hbrk ih =>
    intro _ hinv hsz
    obtain ⟨h1, h3⟩ := clStep hL (fun k hk => hall k (by omega)) hinv hstep
    exact ih (by omega) (Or.inr ⟨by omega, h1, h3⟩) hsz
  | case3 i jl cl on fl hi =>
    intro hle hinv hsz
    have hi' : i = size := by omega
    subst hi'
    rcases hinv with ⟨h0, _⟩ | ⟨_, h1, h2⟩
    · omega
    · exact ⟨h1, h2⟩

/-- The jump level of `one_literal_on_conflict_level` after `i` literals: no literal is above the
  conflict level, the forced literal is on it, and the other literals are at most at the jump
  level; with a single literal on the conflict level, the jump level is below it. -/
def CJ (s : Solver) (c : CRef) (i : Nat) (jl cl : UInt32) (on : Nat) (fl : Lit) : Prop :=
  (i = 0 ∧ cl = INVALID_LEVEL) ∨
  (i = 1 ∧ on = 1 ∧ jl = INVALID_LEVEL ∧ cl ≠ INVALID_LEVEL ∧ fl = s.crefLit c 0 ∧ s.level' fl = cl) ∨
  (2 ≤ i ∧ cl ≠ INVALID_LEVEL ∧ jl ≠ INVALID_LEVEL ∧ jl.toNat ≤ cl.toNat ∧ 1 ≤ on ∧ (on = 1 → jl.toNat < cl.toNat) ∧
    (∀ k, k < i → s.crefLit c k ≠ fl → (s.level' (s.crefLit c k)).toNat ≤ jl.toNat) ∧
    (∀ k, k < i → (s.level' (s.crefLit c k)).toNat ≤ cl.toNat) ∧ s.level' fl = cl ∧
    (∃ k, k < i ∧ s.crefLit c k = fl) ∧
    (2 ≤ on → ∃ k1 k2, k1 < i ∧ k2 < i ∧ k1 ≠ k2 ∧ s.level' (s.crefLit c k1) = cl ∧
      s.level' (s.crefLit c k2) = cl))

theorem invalid_level_toNat : INVALID_LEVEL.toNat = 4294967295 := rfl

theorem cjStep {s : Solver} {c : CRef} {i : Nat} {jl cl : UInt32} {on : Nat} {fl : Lit} {jl' cl' : UInt32}
    {on' : Nat} {fl' : Lit}
    (hL : (s.level' (s.crefLit c i)).toNat < INVALID_LEVEL.toNat) (h : CJ s c i jl cl on fl)
    (hstep : (if (cl == INVALID_LEVEL || Decidable.decide (cl < s.level' (s.crefLit c i))) = true then
        (cl, s.level' (s.crefLit c i), 1, s.crefLit c i)
      else ((if (jl == INVALID_LEVEL || Decidable.decide (jl < s.level' (s.crefLit c i))) = true then
          s.level' (s.crefLit c i) else jl), cl,
        (if (cl == s.level' (s.crefLit c i)) = true then on + 1 else on), fl)) = (jl', cl', on', fl')) :
    CJ s c (i + 1) jl' cl' on' fl' := by
  generalize hLd : s.level' (s.crefLit c i) = L at hL hstep
  have hLne : L ≠ INVALID_LEVEL := fun e => by rw [e] at hL; omega
  rw [invalid_level_toNat] at hL
  unfold CJ at h ⊢
  split at hstep
  · rename_i hc
    simp only [Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hstep
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, -, -, hcl, hfl, hflc⟩ | ⟨hi, hcl, -, -, -, -, -, hall, -⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hLne, rfl, hLd⟩)
    · simp only [Bool.or_eq_true, beq_iff_eq, hcl, false_or, decide_eq_true_eq] at hc
      have := UInt32.lt_iff_toNat_lt.mp hc
      refine Or.inr (Or.inr ⟨by omega, hLne, hcl, by omega, Nat.le_refl _, fun _ => this, fun k hk hne => ?_,
        fun k hk => ?_, hLd, ⟨1, by omega, rfl⟩, fun h2 => absurd h2 (by omega)⟩)
      · have hk0 : k = 0 := by
          rcases (by omega : k = 0 ∨ k = 1) with e | e
          · exact e
          · subst e; exact absurd rfl hne
        subst hk0; rw [← hfl, hflc]; exact Nat.le_refl _
      · rcases (by omega : k = 0 ∨ k = 1) with e | e
        · subst e; rw [← hfl, hflc]; omega
        · subst e; rw [hLd]; exact Nat.le_refl _
    · simp only [Bool.or_eq_true, beq_iff_eq, hcl, false_or, decide_eq_true_eq] at hc
      have := UInt32.lt_iff_toNat_lt.mp hc
      refine Or.inr (Or.inr ⟨by omega, hLne, hcl, by omega, Nat.le_refl _, fun _ => this, fun k hk hne => ?_,
        fun k hk => ?_, hLd, ⟨i, by omega, rfl⟩, fun h2 => absurd h2 (by omega)⟩)
      · by_cases e : k = i
        · subst e; exact absurd rfl hne
        · exact hall k (by omega)
      · by_cases e : k = i
        · subst e; rw [hLd]; exact Nat.le_refl _
        · have := hall k (by omega); omega
  · rename_i hc
    simp only [Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hstep
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hLc : L.toNat ≤ cl.toNat := by have := UInt32.not_lt.mp hc2; exact UInt32.le_iff_toNat_le.mp this
    rcases h with ⟨-, h0⟩ | ⟨rfl, rfl, rfl, hcl, hfl, hflc⟩ |
      ⟨hi, hcl, hjl, hjc, hon1, hon, hoth, hall, hflc, ⟨kf, hkf, hkfe⟩, hcnt⟩
    · exact absurd h0 hc1
    · right; right
      simp only [beq_self_eq_true, Bool.true_or, ite_true]
      refine ⟨by omega, hcl, hLne, hLc, by split <;> omega, fun h1 => ?_, fun k hk hne => ?_, fun k hk => ?_, hflc,
        ⟨0, by omega, hfl.symm⟩, fun h2 => ?_⟩
      rotate_left 3
      · split at h2
        · rename_i he
          have he' : cl = L := by simpa using he
          exact ⟨0, 1, by omega, by omega, by omega, by rw [← hfl]; exact hflc, by rw [hLd]; exact he'.symm⟩
        · omega
      · split at h1
        · omega
        · rename_i hne
          have : cl ≠ L := by simpa using hne
          have : cl.toNat ≠ L.toNat := fun e => this (UInt32.toNat_inj.mp e)
          omega
      · rcases (by omega : k = 0 ∨ k = 1) with e | e
        · subst e; exact absurd hfl.symm hne
        · subst e; rw [hLd]; exact Nat.le_refl _
      · rcases (by omega : k = 0 ∨ k = 1) with e | e
        · subst e; rw [← hfl, hflc]; exact Nat.le_refl _
        · subst e; rw [hLd]; exact hLc
    · right; right
      have hjl' : jl.toNat ≤ (if (jl == INVALID_LEVEL || Decidable.decide (jl < L)) = true then L else jl).toNat ∧
          L.toNat ≤ (if (jl == INVALID_LEVEL || Decidable.decide (jl < L)) = true then L else jl).toNat := by
        split
        · rename_i h'
          simp only [Bool.or_eq_true, beq_iff_eq, hjl, false_or, decide_eq_true_eq] at h'
          exact ⟨by have := UInt32.lt_iff_toNat_lt.mp h'; omega, Nat.le_refl _⟩
        · rename_i h'
          simp only [Bool.or_eq_true, beq_iff_eq, hjl, false_or, decide_eq_true_eq] at h'
          exact ⟨Nat.le_refl _, by have := UInt32.not_lt.mp h'; exact UInt32.le_iff_toNat_le.mp this⟩
      refine ⟨by omega, hcl, ?_, ?_, by split <;> omega, fun h1 => ?_, fun k hk hne => ?_, fun k hk => ?_, hflc,
        ⟨kf, by omega, hkfe⟩, fun h2 => ?_⟩
      rotate_left 5
      · split at h2
        · rename_i he
          have he' : cl = L := by simpa using he
          by_cases hon2 : 2 ≤ on
          · obtain ⟨k1, k2, a1, a2, a3, a4, a5⟩ := hcnt hon2
            exact ⟨k1, k2, by omega, by omega, a3, a4, a5⟩
          · exact ⟨kf, i, by omega, by omega, by omega, by rw [hkfe]; exact hflc, by rw [hLd]; exact he'.symm⟩
        · obtain ⟨k1, k2, a1, a2, a3, a4, a5⟩ := hcnt h2
          exact ⟨k1, k2, by omega, by omega, a3, a4, a5⟩
      · split
        · exact hLne
        · exact hjl
      · split
        · exact hLc
        · exact hjc
      · have hne : cl ≠ L := by
          intro e; rw [ite_eq_left (by simp [e])] at h1; omega
        rw [ite_eq_right (by simpa using hne)] at h1
        have hlt := hon h1
        have : cl.toNat ≠ L.toNat := fun e => hne (UInt32.toNat_inj.mp e)
        split
        · omega
        · exact hlt
      · by_cases e : k = i
        · subst e; rw [hLd]; exact hjl'.2
        · have := hoth k (by omega) hne; omega
      · by_cases e : k = i
        · subst e; rw [hLd]; exact hLc
        · exact hall k (by omega)

/-- With a single literal on the conflict level, the jump level is below the conflict level and
  every other literal is at most at the jump level. -/
theorem conflictLevelLoop_jump (s : Solver) (c : CRef) (size : Nat) (hL : s.level < INVALID_LEVEL)
    (hall : ∀ k, k < size → s.level' (s.crefLit c k) ≤ s.level) :
    ∀ (i : Nat) (jl cl : UInt32) (on : Nat) (fl : Lit), i ≤ size → CJ s c i jl cl on fl → 2 ≤ size →
      1 ≤ (s.conflictLevelLoop c size i jl cl on fl).2.2.1 ∧ ((s.conflictLevelLoop c size i jl cl on fl).2.2.1 = 1 →
      (s.conflictLevelLoop c size i jl cl on fl).1.toNat < (s.conflictLevelLoop c size i jl cl on fl).2.1.toNat ∧
      ∀ k, k < size → s.crefLit c k ≠ (s.conflictLevelLoop c size i jl cl on fl).2.2.2 →
        (s.level' (s.crefLit c k)).toNat ≤ (s.conflictLevelLoop c size i jl cl on fl).1.toNat) ∧
      (2 ≤ (s.conflictLevelLoop c size i jl cl on fl).2.2.1 → ∃ k1 k2, k1 < size ∧ k2 < size ∧ k1 ≠ k2 ∧
        s.level' (s.crefLit c k1) = (s.conflictLevelLoop c size i jl cl on fl).2.1 ∧
        s.level' (s.crefLit c k2) = (s.conflictLevelLoop c size i jl cl on fl).2.1) := by
  have hLv : ∀ k, k < size → (s.level' (s.crefLit c k)).toNat < INVALID_LEVEL.toNat := fun k hk =>
    UInt32.lt_iff_toNat_lt.mp (UInt32.lt_of_le_of_lt (hall k hk) hL)
  intro i jl cl on fl
  fun_induction conflictLevelLoop s c size i jl cl on fl with
  | case1 i jl cl on fl hi lit litLevel jl' cl' on' fl' hstep hbrk =>
    intro _ hinv _
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbrk
    refine ⟨by show 1 ≤ on'; omega, fun h1 => absurd h1 (by show on' ≠ 1; omega), fun h2 => ?_⟩
    rcases cjStep (hLv i hi) hinv hstep with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hcnt⟩
    · omega
    · omega
    · obtain ⟨k1, k2, a1, a2, a3, a4, a5⟩ := hcnt h2
      exact ⟨k1, k2, by omega, by omega, a3, a4, a5⟩
  | case2 i jl cl on fl hi lit litLevel jl' cl' on' fl' hstep hbrk ih =>
    intro _ hinv hsz
    exact ih (by omega) (cjStep (hLv i hi) hinv hstep) hsz
  | case3 i jl cl on fl hi =>
    intro hle hinv hsz
    have hi' : i = size := by omega
    subst hi'
    rcases hinv with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, _, _, hon1, hon, hoth, _, _, _, hcnt⟩
    · omega
    · omega
    · exact ⟨hon1, fun h1 => ⟨hon h1, hoth⟩, hcnt⟩

end Solver
end LeanKissat
