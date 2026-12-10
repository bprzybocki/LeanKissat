import LeanKissat.Proofs.ProbeRounds

/-!
# Transitive reduction (`transitive.c`)

`prioritize_binaries` moves the binary watches in front of the large ones (`prio_spec`); the
reduction then removes binary clauses implied by other binary clauses and learns failed literals.
-/

namespace LeanKissat
namespace Solver
open Arena

/-! ### `prioritize_binaries` -/

/-- Binary watch-list entries. -/
def isBinE : WEntry → Bool
  | .bin _ => true
  | .large _ _ => false

theorem prio_loop (ws : WVec) : ∀ (R : List WEntry) (bin large : Array UInt32) (p : Nat),
    ws.data.toList.drop p = encodeWatches R → (∀ e ∈ R, e.WF) →
    (prioLoop ws p bin large).1.toList = bin.toList ++ encodeWatches (R.filter isBinE) ∧
    (prioLoop ws p bin large).2.toList = large.toList ++ encodeWatches (R.filter (fun e => !isBinE e)) := by
  intro R
  induction R with
  | nil =>
    intro bin large p hd _
    have hp : ¬ p < ws.size := by
      intro hp
      have : ws.data.toList.drop p = [] := by simpa [encodeWatches] using hd
      rw [List.drop_eq_nil_iff, Array.length_toList] at this; simp [WVec.size] at hp; omega
    rw [prioLoop, dite_eq_right_iff.mpr (fun h => absurd h hp)]
    simp [encodeWatches]
  | cons e R ih =>
    intro bin large p hd hwf
    have hpl : p < ws.data.toList.length := by
      have : ws.data.toList.drop p ≠ [] := by
        rw [hd]; cases e <;> simp [encodeWatches, WEntry.words]
      rw [Ne, List.drop_eq_nil_iff] at this; omega
    have hp : p < ws.size := by simpa [WVec.size] using hpl
    have hwfe := hwf e (List.mem_cons_self ..)
    have hRwf : ∀ e ∈ R, e.WF := fun e he => hwf e (List.mem_cons_of_mem _ he)
    rw [prioLoop, dite_eq_left_iff.mpr (fun h => absurd hp h)]
    cases e with
    | bin o =>
      have hd' : ws.data.toList.drop p = binaryWatch o :: encodeWatches R := by
        rw [hd]; simp [encodeWatches, WEntry.words]
      obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
      have hw : ws.get! p = binaryWatch o := by rw [wvec_get!_eq ws p hpl]; exact h1
      have hb : watchIsBinary (ws.get! p) = true := by rw [hw]; exact binary_is_binary o hwfe
      simp only [hb, ite_true]
      obtain ⟨k1, k2⟩ := ih (bin.push (ws.get! p)) large (p + 1) h2 hRwf
      refine ⟨?_, ?_⟩
      · rw [k1, Array.toList_push, hw]
        simp only [List.filter_cons, isBinE, ite_true, encodeWatches, List.flatMap_cons, WEntry.words,
          List.append_assoc, List.singleton_append]
      · rw [k2]; simp only [List.filter_cons, isBinE, Bool.not_true, Bool.false_eq_true, ite_false]
    | large b rr =>
      have hd' : ws.data.toList.drop p = blockingWatch b :: (largeWatch rr :: encodeWatches R) := by
        rw [hd]; simp [encodeWatches, WEntry.words]
      obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
      obtain ⟨hL1, h3, h4⟩ := drop_cons_getElem _ _ _ _ h2
      have hw : ws.get! p = blockingWatch b := by rw [wvec_get!_eq ws p hpl]; exact h1
      have hw1 : ws.get! (p + 1) = largeWatch rr := by rw [wvec_get!_eq ws (p + 1) hL1]; exact h3
      have hb : watchIsBinary (ws.get! p) = false := by rw [hw]; exact blocking_not_binary b hwfe.1
      simp only [hb, Bool.false_eq_true, ite_false]
      obtain ⟨k1, k2⟩ := ih bin ((large.push (ws.get! p)).push (ws.get! (p + 1))) (p + 2) h4 hRwf
      refine ⟨?_, ?_⟩
      · rw [k1]; simp only [List.filter_cons, isBinE, Bool.false_eq_true, ite_false]
      · rw [k2, Array.toList_push, Array.toList_push, hw, hw1]
        simp only [List.filter_cons, isBinE, Bool.not_false, ite_true, encodeWatches, List.flatMap_cons,
          WEntry.words, List.append_assoc, List.cons_append, List.nil_append]

/-- One watch list of `prioritize_binaries`: the binary entries, then the large ones. -/
theorem prio_spec (ws : WVec) (hw : WordsOK ws.data.toList) :
    (prioritizeWatches ws).data.toList = encodeWatches ((parseWatches ws.data.toList).filter isBinE) ++
      encodeWatches ((parseWatches ws.data.toList).filter (fun e => !isBinE e)) := by
  obtain ⟨k1, k2⟩ := prio_loop ws (parseWatches ws.data.toList) #[] #[] 0
    (by rw [List.drop_zero]; exact (encode_parse _ hw).symm) (parse_wf _)
  unfold prioritizeWatches
  generalize prioLoop ws 0 #[] #[] = P at k1 k2
  obtain ⟨bin, large⟩ := P
  show (bin ++ large).toList = _
  rw [Array.toList_append, k1, k2]; simp

theorem parse_prio (ws : WVec) (hw : WordsOK ws.data.toList) :
    parseWatches (prioritizeWatches ws).data.toList = (parseWatches ws.data.toList).filter isBinE ++
      (parseWatches ws.data.toList).filter (fun e => !isBinE e) ∧ WordsOK (prioritizeWatches ws).data.toList := by
  have hwf := parse_wf ws.data.toList
  have h := parse_encode ((parseWatches ws.data.toList).filter isBinE ++
    (parseWatches ws.data.toList).filter (fun e => !isBinE e)) (fun e he => by
      rcases List.mem_append.mp he with he | he <;> exact hwf e (List.mem_filter.mp he).1)
  have e : encodeWatches ((parseWatches ws.data.toList).filter isBinE ++
      (parseWatches ws.data.toList).filter (fun e => !isBinE e)) =
      encodeWatches ((parseWatches ws.data.toList).filter isBinE) ++
        encodeWatches ((parseWatches ws.data.toList).filter (fun e => !isBinE e)) := by
    simp [encodeWatches, List.flatMap_append]
  rw [prio_spec ws hw, ← e]
  exact h

/-- The watches after `prioritize_binaries`. -/
theorem prioBin_watches (s : Solver) :
    s.prioritizeBinaries = { s with watches := s.prioritizeBinaries.watches } ∧
    s.prioritizeBinaries.watches.size = s.watches.size ∧
    ∀ l, l < s.watches.size → s.prioritizeBinaries.watches[l]! =
      if l < 2 * s.vars.toNat then prioritizeWatches s.watches[l]! else s.watches[l]! := by
  unfold prioritizeBinaries
  dsimp only [Id.run]
  have key : ∀ (W : Array WVec), (W.size = s.watches.size ∧ ∀ l, l < s.watches.size → W[l]! =
      if l < 2 * s.vars.toNat then prioritizeWatches s.watches[l]! else s.watches[l]!) →
      ({ s with watches := W } : Solver) = { s with watches := ({ s with watches := W } : Solver).watches } ∧
      ({ s with watches := W } : Solver).watches.size = s.watches.size ∧ ∀ l, l < s.watches.size →
        ({ s with watches := W } : Solver).watches[l]! =
          if l < 2 * s.vars.toNat then prioritizeWatches s.watches[l]! else s.watches[l]! :=
    fun W h => ⟨rfl, h.1, h.2⟩
  apply key
  refine forIn_range_all (fun j (W : Array WVec) => W.size = s.watches.size ∧ ∀ l, l < s.watches.size → W[l]! =
      if l < j then prioritizeWatches s.watches[l]! else s.watches[l]!) _ _ ?_ _ ⟨rfl, fun l _ => by simp⟩
  intro j W hj ⟨h1, h2⟩
  refine ⟨_, rfl, by simp [h1], fun l hl => ?_⟩
  have hlW : l < W.size := by rw [h1]; exact hl
  rw [getElem!_pos (W.modify j prioritizeWatches) l (by simpa using hlW), Array.getElem_modify]
  by_cases e : j = l
  · subst e
    rw [ite_eq_left rfl, ← getElem!_pos W j hlW, h2 j hl, ite_eq_right (Nat.lt_irrefl j), ite_eq_left (Nat.lt_succ_self j)]
  · rw [ite_eq_right e, ← getElem!_pos W l hlW, h2 l hl]
    by_cases hlj : l < j
    · rw [ite_eq_left hlj, ite_eq_left (by omega)]
    · rw [ite_eq_right hlj, ite_eq_right (by omega)]

/-! ### Changing only the watch lists -/

theorem countRef_filter_nb (r : Ref) : ∀ L : List WEntry, countRef r (L.filter (fun e => !isBinE e)) = countRef r L
  | [] => rfl
  | .bin _ :: L => by
    rw [List.filter_cons_of_neg (by simp [isBinE])]; simp only [countRef]; exact countRef_filter_nb r L
  | .large b r' :: L => by
    rw [List.filter_cons_of_pos (by rfl)]; simp only [countRef]; rw [countRef_filter_nb r L]

theorem mem_large_of_nb {L L' : List WEntry} (h : L.filter (fun e => !isBinE e) = L'.filter (fun e => !isBinE e))
    {b : Lit} {r : Ref} (hm : WEntry.large b r ∈ L) : WEntry.large b r ∈ L' := by
  have : WEntry.large b r ∈ L.filter (fun e => !isBinE e) := List.mem_filter.mpr ⟨hm, rfl⟩
  rw [h] at this; exact (List.mem_filter.mp this).1

/-- The watch structure after changing only the watch lists. -/
theorem WatchStruct.of_watches {s : Solver} {W : Array WVec} (hS : s.WatchStruct)
    (hw : ∀ l : Lit, WordsOK (W[l.toNat]!).data.toList) (hsz : W.size = s.watches.size)
    (hL : ∀ l : Lit, (parseWatches (W[l.toNat]!).data.toList).filter (fun e => !isBinE e) =
      (s.entries l).filter (fun e => !isBinE e))
    (hB : ∀ a b, WEntry.bin b ∈ parseWatches (W[a.toNat]!).data.toList → s.BinWatched a b)
    (hC : ∀ a b, (parseWatches (W[a.toNat]!).data.toList).count (.bin b) =
      (parseWatches (W[b.toNat]!).data.toList).count (.bin a)) :
    ({ s with watches := W } : Solver).WatchStruct := by
  have eE : ∀ l, ({ s with watches := W } : Solver).entries l = parseWatches (W[l.toNat]!).data.toList := fun _ => rfl
  have hcnt : ∀ l r, countRef r (({ s with watches := W } : Solver).entries l) = countRef r (s.entries l) := by
    intro l r; rw [eE, ← countRef_filter_nb, hL l, countRef_filter_nb]
  refine ⟨hw, fun l b r hm => ?_, fun r hr => ?_, fun a b hab => ?_, hS.delayed, by rw [hsz]; exact hS.watchesSize,
    hS.varsBound, fun a b => by rw [eE, eE]; exact hC a b, fun l hl => ?_⟩
  rotate_left 3
  · rw [eE]
    apply entries_nil_of
    · intro b hm
      have := validLit_lt (hS.bin l b (hB l b hm)).2.1
      exact absurd hl (by simp only at this ⊢; omega)
    · intro b r hm
      have := mem_large_of_nb (hL l) hm
      rw [hS.high l hl] at this; simp at this
  · exact hS.refOK l b r (mem_large_of_nb (hL l) hm)
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hS.live r hr
    exact ⟨g1, g2, g3, g4, by rw [hcnt]; exact g5, by rw [hcnt]; exact g6, g7⟩
  · have hab' : WEntry.bin b ∈ parseWatches (W[a.toNat]!).data.toList := hab
    obtain ⟨_, k2, k3, k4⟩ := hS.bin a b (hB a b hab')
    refine ⟨?_, k2, k3, k4⟩
    show WEntry.bin a ∈ parseWatches (W[b.toNat]!).data.toList
    apply List.count_pos_iff.mp
    rw [← hC a b]; exact List.count_pos_iff.mpr hab'

/-- The search invariants after changing only the watch lists. -/
theorem SearchInv.of_watches {Φ : (Nat → Bool) → Prop} {s : Solver} (W : Array WVec) (hS : SearchInv Φ s)
    (hW : ({ s with watches := W } : Solver).WatchStruct)
    (hdb : ∀ c, ({ s with watches := W } : Solver).InDB c → s.InDB c) :
    SearchInv Φ { s with watches := W } :=
  ⟨⟨core_congr (v := s) rfl rfl hS.inv.core, levelOK_congr (s := s) rfl rfl rfl rfl hS.inv.levelOK, hW, hS.inv.layout, hS.inv.reasons, hS.inv.roots, hS.inv.rsizes,
    fun c hc => hS.inv.db c (hdb c hc), hS.inv.binImp⟩, fun c hc => hS.invS c (hdb c hc), hS.clean, hS.clauseEmpty,
    hS.incons, hS.watching, hS.imp, hS.marks, hS.ll,
    ActInv.of_memA hS.act rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun c hc _ hx => ⟨c, hdb c hc, hx⟩),
    hS.x.of_new (t := { s with watches := W }) rfl (LiveSub.of_arena rfl) (fun x hx => hx) (fun c hc => Or.inl (hdb c hc)),
    hS.levelsEmpty, hS.shrinkEmpty, hS.anaEmpty⟩

/-! ### `prioritize_binaries` keeps the invariants -/

theorem prioBin_entries {s : Solver} (hW : s.WatchStruct) (l : Lit) :
    parseWatches (s.prioritizeBinaries.watches[l.toNat]!).data.toList =
      if l.toNat < 2 * s.vars.toNat then (s.entries l).filter isBinE ++ (s.entries l).filter (fun e => !isBinE e)
      else s.entries l := by
  obtain ⟨_, e2, e3⟩ := prioBin_watches s
  by_cases hl : l.toNat < s.watches.size
  · rw [e3 _ hl]
    split
    · exact (parse_prio _ (hW.words l)).1
    · rfl
  · have h1 : s.prioritizeBinaries.watches[l.toNat]! = s.watches[l.toNat]! := by
      rw [getElem!_neg s.prioritizeBinaries.watches l.toNat (by rw [e2]; exact hl), getElem!_neg s.watches l.toNat hl]
    have h2 : ¬ l.toNat < 2 * s.vars.toNat := by have := hW.watchesSize; omega
    rw [h1, ite_eq_right h2]; rfl

theorem prioBin_words {s : Solver} (hW : s.WatchStruct) (l : Lit) :
    WordsOK (s.prioritizeBinaries.watches[l.toNat]!).data.toList := by
  obtain ⟨_, e2, e3⟩ := prioBin_watches s
  by_cases hl : l.toNat < s.watches.size
  · rw [e3 _ hl]
    split
    · exact (parse_prio _ (hW.words l)).2
    · exact hW.words l
  · rw [getElem!_neg s.prioritizeBinaries.watches l.toNat (by rw [e2]; exact hl)]
    have := hW.words l; unfold watchesOf at this; rw [getElem!_neg s.watches l.toNat hl] at this; exact this

theorem prioBin_bin {s : Solver} (hW : s.WatchStruct) (a b : Lit) :
    WEntry.bin b ∈ parseWatches (s.prioritizeBinaries.watches[a.toNat]!).data.toList ↔ s.BinWatched a b := by
  rw [prioBin_entries hW]
  unfold BinWatched
  split
  · simp only [List.mem_append, List.mem_filter, isBinE]; simp
  · exact Iff.rfl

theorem prioBin_count {s : Solver} (hW : s.WatchStruct) (a b : Lit) :
    (parseWatches (s.prioritizeBinaries.watches[a.toNat]!).data.toList).count (.bin b) = (s.entries a).count (.bin b) := by
  rw [prioBin_entries hW]
  split
  · have h1 : ((s.entries a).filter isBinE).count (.bin b) = (s.entries a).count (.bin b) := List.count_filter (by rfl)
    have h2 : ((s.entries a).filter (fun e => !isBinE e)).count (.bin b) = 0 :=
      List.count_eq_zero.mpr (fun h => by have := (List.mem_filter.mp h).2; simp [isBinE] at this)
    rw [List.count_append, h1, h2, Nat.add_zero]
  · rfl

/-- `prioritize_binaries` keeps the state at the start of a round. -/
theorem prioritize_rstart {Φ : (Nat → Bool) → Prop} {s0 s : Solver} (hR : RStart Φ s0 s) :
    RStart Φ s0 s.prioritizeBinaries ∧ s.prioritizeBinaries = { s with watches := s.prioritizeBinaries.watches } := by
  obtain ⟨e1, e2, _⟩ := prioBin_watches s
  have hW := hR.inv.inv.ws
  have hB : ∀ a b, ({ s with watches := s.prioritizeBinaries.watches } : Solver).BinWatched a b ↔ s.BinWatched a b :=
    fun a b => prioBin_bin hW a b
  have hdb : ∀ c, ({ s with watches := s.prioritizeBinaries.watches } : Solver).InDB c ↔ s.InDB c := by
    intro c; unfold InDB
    constructor
    · rintro (⟨r, h1, h2⟩ | ⟨a, b, h1, h2⟩)
      · exact Or.inl ⟨r, h1, h2⟩
      · exact Or.inr ⟨a, b, (hB a b).mp h1, h2⟩
    · rintro (⟨r, h1, h2⟩ | ⟨a, b, h1, h2⟩)
      · exact Or.inl ⟨r, h1, h2⟩
      · exact Or.inr ⟨a, b, (hB a b).mpr h1, h2⟩
  have hWt : ({ s with watches := s.prioritizeBinaries.watches } : Solver).WatchStruct :=
    WatchStruct.of_watches hW (prioBin_words hW) e2
      (fun l => by
        rw [prioBin_entries hW]
        split
        · rw [List.filter_append, List.filter_filter, List.filter_filter]
          have h1 : (s.entries l).filter (fun e => !isBinE e && isBinE e) = [] :=
            List.filter_eq_nil_iff.mpr (fun e _ => by cases e <;> simp [isBinE])
          rw [h1, List.nil_append]
          congr 1; funext e; cases e <;> simp [isBinE]
        · rfl)
      (fun a b h => (prioBin_bin hW a b).mp h)
      (fun a b => by rw [prioBin_count hW, prioBin_count hW]; exact hW.binCnt a b)
  have hS' := SearchInv.of_watches _ hR.inv hWt (fun c hc => (hdb c).mp hc)
  have hM : IMono s ({ s with watches := s.prioritizeBinaries.watches } : Solver) :=
    ⟨IrrMono.mk' (fun d hd => Or.inr ⟨d, by
        rcases hd with ⟨r, h1, h2, h3⟩ | ⟨a, b, h1, h2⟩
        · exact Or.inl ⟨r, h1, h2, h3⟩
        · exact Or.inr ⟨a, b, (hB a b).mpr h1, h2⟩, fun x hx => hx⟩) (fun l h => h), ⟨rfl, rfl, rfl⟩⟩
  rw [e1]
  exact ⟨⟨hR.inc, hS', hR.cont.trans (hM.cont hS'.inv.core), hR.level, hR.prop, hR.unfl⟩, rfl⟩

/-! ### Watch-list operations of the reduction -/

theorem binaryWatch_ne_of_large {w o : UInt32} (h : watchIsBinary w = false) (ho : o.toNat < 2 ^ 31) :
    w ≠ binaryWatch o := by
  intro e; subst e; rw [binary_is_binary o ho] at h; simp at h

theorem parse_erase_bin (o : Lit) (ho : o.toNat < 2 ^ 31) : ∀ W : List UInt32, WordsOK W →
    parseWatches (W.erase (binaryWatch o)) = (parseWatches W).erase (.bin o) ∧ WordsOK (W.erase (binaryWatch o))
  | [], _ => by simp [parseWatches, WordsOK]
  | [w], h => by
    have hb : watchIsBinary w = true := by
      unfold WordsOK at h; by_cases hb : watchIsBinary w = true
      · exact hb
      · simp [hb] at h
    by_cases hw : w = binaryWatch o
    · subst hw; simp [parseWatches, hb, watchLit_binary o ho, WordsOK]
    · have hne : watchLit w ≠ o := fun e => hw (by rw [← e, binaryWatch_watchLit w hb])
      rw [List.erase_cons_tail (by simpa using fun e => hw e)]
      simp [parseWatches, hb, WordsOK, hne]
  | w :: t :: rest, h => by
    by_cases hb : watchIsBinary w = true
    · have hrest : WordsOK (t :: rest) := by unfold WordsOK at h; simpa [hb] using h
      obtain ⟨ih1, ih2⟩ := parse_erase_bin o ho (t :: rest) hrest
      by_cases hw : w = binaryWatch o
      · subst hw
        rw [List.erase_cons_head]
        have : parseWatches (binaryWatch o :: t :: rest) = .bin o :: parseWatches (t :: rest) := by
          rw [parseWatches.eq_def]; simp [hb, watchLit_binary o ho]
        rw [this, List.erase_cons_head]; exact ⟨rfl, hrest⟩
      · have hne : watchLit w ≠ o := fun e => hw (by rw [← e, binaryWatch_watchLit w hb])
        rw [List.erase_cons_tail (by simpa using fun e => hw e)]
        have e1 : parseWatches (w :: (t :: rest).erase (binaryWatch o)) =
            .bin (watchLit w) :: parseWatches ((t :: rest).erase (binaryWatch o)) := by
          rw [parseWatches.eq_def]; simp [hb]
        have e2 : parseWatches (w :: t :: rest) = .bin (watchLit w) :: parseWatches (t :: rest) := by
          rw [parseWatches.eq_def]; simp [hb]
        rw [e1, e2, ih1, List.erase_cons_tail (by simpa using hne)]
        refine ⟨rfl, ?_⟩
        unfold WordsOK; simp [hb, ih2]
    · have hb' : watchIsBinary w = false := by simpa using hb
      have h' := h
      unfold WordsOK at h'; simp only [hb', Bool.false_eq_true, ite_false] at h'
      obtain ⟨ht, hrest⟩ := h'
      obtain ⟨ih1, ih2⟩ := parse_erase_bin o ho rest hrest
      rw [List.erase_cons_tail (by simpa using fun e => binaryWatch_ne_of_large hb' ho e),
        List.erase_cons_tail (by simpa using fun e => binaryWatch_ne_of_large ht ho e)]
      have e1 : ∀ R, parseWatches (w :: t :: R) = .large (watchLit w) (watchRef t) :: parseWatches R := by
        intro R; rw [parseWatches.eq_def]; simp [hb']
      rw [e1, e1, ih1, List.erase_cons_tail (by simp)]
      refine ⟨rfl, ?_⟩
      unfold WordsOK; simp [hb', ht, ih2]

theorem removeFromVector_spec (ws : WVec) (x : UInt32) :
    (removeFromVector ws x).data.toList = ws.data.toList.erase x := by
  unfold removeFromVector
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun i : Nat => (i < ws.size ∧ ws.get! i = x ∧ ∀ q < i, ws.get! q ≠ x) ∨
      (i = ws.size ∧ ∀ q < ws.size, ws.get! q ≠ x))
    (P := fun w : WVec => w.data.toList = ws.data.toList.erase x) ?_ ?_
  · refine forIn_range_idx_done (fun j (st : Nat) => st = ws.size ∧ ∀ q < j, ws.get! q ≠ x)
      (fun st => (st < ws.size ∧ ws.get! st = x ∧ ∀ q < st, ws.get! q ≠ x) ∨ (st = ws.size ∧ ∀ q < ws.size, ws.get! q ≠ x))
      _ _ ?_ ?_ _ ⟨rfl, fun q h => absurd h (Nat.not_lt_zero _)⟩
    · intro j st hj ⟨hst, hq⟩
      by_cases hx : (ws.get! j == x) = true
      · right; exact ⟨j, by rw [ite_eq_left hx]; rfl, Or.inl ⟨hj, by simpa using hx, hq⟩⟩
      · left
        refine ⟨st, by rw [ite_eq_right hx]; rfl, hst, fun q hq' => ?_⟩
        by_cases e : q = j
        · subst e; simpa using hx
        · exact hq q (by omega)
    · intro st ⟨hst, hq⟩; exact Or.inr ⟨hst, hq⟩
  intro i hi
  have hsz : ws.size = ws.data.toList.length := by simp [WVec.size]
  have hget : ∀ q (hq : q < ws.size), ws.get! q = ws.data.toList[q]'(by omega) := fun q hq => wvec_get!_eq ws q (by omega)
  rcases hi with ⟨hlt, hix, hfirst⟩ | ⟨hieq, hnone⟩
  · -- the shifting loop
    have key := forIn_range'_all (fun k (w : WVec) => i + 1 ≤ k ∧ w.size = ws.size ∧ ∀ q, q < ws.size →
        w.get! q = if q < i then ws.get! q else if q < k - 1 then ws.get! (q + 1) else ws.get! q)
      (fun j (w : WVec) => (pure (ForInStep.yield (w.set! (j - 1) (w.get! j))) : Id (ForInStep WVec))) ws.size
      (fun j w hj ⟨h0, h1, h2⟩ => by
        refine ⟨_, rfl, by omega, by simp [WVec.set!, WVec.size] at h1 ⊢; exact h1, fun q hq => ?_⟩
        rw [WVec.get!_set!, h1]
        by_cases e : j - 1 = q
        · rw [ite_eq_left ⟨e, hq⟩, h2 j hj, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
          congr 1; omega
        · rw [ite_eq_right (fun h => e h.1), h2 q hq]
          by_cases hqi : q < i
          · rw [ite_eq_left hqi, ite_eq_left hqi]
          · rw [ite_eq_right hqi, ite_eq_right hqi]
            by_cases hq1 : q < j - 1
            · rw [ite_eq_left hq1, ite_eq_left (by omega)]
            · rw [ite_eq_right hq1, ite_eq_right (by omega)])
      (ws.size - (i + 1)) (i + 1) ws (by omega) ⟨Nat.le_refl _, rfl, fun q hq => by
        by_cases h : q < i
        · rw [ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right (by omega)]⟩
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hrs : Std.Legacy.Range.size [i + 1:ws.size] = ws.size - (i + 1) := by
      simp [Std.Legacy.Range.size]
    rw [hrs]
    generalize forIn (m := Id) (List.range' (i + 1) (ws.size - (i + 1))) ws _ = w at key
    obtain ⟨_, k1, k2⟩ := key
    show (if i < ws.size then w.shrink (ws.size - 1) else w).data.toList = _
    rw [ite_eq_left hlt]
    show (w.data.shrink (ws.size - 1)).toList = _
    rw [Array.toList_shrink]
    -- the first occurrence
    have hidx : ws.data.toList.idxOf? x = some i := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨by omega, by rw [← hget i hlt]; exact hix, fun q hq => by rw [← hget q (by omega)]; exact hfirst q hq⟩
    rw [List.erase_eq_eraseIdx, hidx]
    dsimp only
    have hw1 : w.data.toList.length = ws.size := by simpa [WVec.size] using k1
    have hl1 : (List.take (ws.size - 1) w.data.toList).length = ws.size - 1 := by simp [hw1]
    have hl2 : (ws.data.toList.eraseIdx i).length = ws.size - 1 := by
      rw [List.length_eraseIdx_of_lt (by omega)]; omega
    apply List.ext_getElem (by rw [hl1, hl2])
    intro q h1 h2
    have hq1 : q < ws.size - 1 := by omega
    have hqw : q < w.data.toList.length := by omega
    rw [List.getElem_take, ← wvec_get!_eq w q hqw, k2 q (by omega), List.getElem_eraseIdx]
    by_cases hqi : q < i
    · rw [ite_eq_left hqi, dite_eq_left_of_eq_true (eq_true hqi), hget q (by omega)]
    · rw [ite_eq_right hqi, dite_eq_right_of_eq_false (eq_false hqi), ite_eq_left hq1, hget (q + 1) (by omega)]
  · subst hieq
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hrs : Std.Legacy.Range.size [ws.size + 1:ws.size] = 0 := by simp [Std.Legacy.Range.size]
    rw [hrs]
    show (if ws.size < ws.size then ws.shrink (ws.size - 1) else ws).data.toList = _
    rw [ite_eq_right (Nat.lt_irrefl _)]
    symm; apply List.erase_of_not_mem
    intro hm
    obtain ⟨q, hq, e⟩ := List.getElem_of_mem hm
    exact hnone q (by omega) (by rw [hget q (by omega)]; exact e)

/-- A prefix of binary words parses to binary entries. -/
theorem parse_bin_prefix : ∀ (k : Nat) (W : List UInt32), (∀ q (_ : q < k), ∃ h : q < W.length, watchIsBinary W[q] = true) →
    parseWatches W = (W.take k).map (fun w => WEntry.bin (watchLit w)) ++ parseWatches (W.drop k)
  | 0, W, _ => by simp
  | k + 1, [], h => by obtain ⟨h0, _⟩ := h 0 (by omega); simp at h0
  | k + 1, w :: rest, h => by
    obtain ⟨_, hb⟩ := h 0 (by omega)
    simp only [List.getElem_cons_zero] at hb
    have ih := parse_bin_prefix k rest (fun q hq => by
      obtain ⟨h1, h2⟩ := h (q + 1) (by omega)
      exact ⟨by simp at h1; omega, by simpa using h2⟩)
    rw [parseWatches.eq_def]; simp only [hb, ite_true]
    rw [ih]; simp

theorem parse_set_bin (W : List UInt32) (pi : Nat) (w' : UInt32)
    (hpre : ∀ q (_ : q ≤ pi), ∃ h : q < W.length, watchIsBinary W[q] = true) (hw' : watchIsBinary w' = true) :
    ∃ (hpi : pi < W.length), parseWatches W = (W.take pi).map (fun w => WEntry.bin (watchLit w)) ++
        [WEntry.bin (watchLit W[pi])] ++ parseWatches (W.drop (pi + 1)) ∧
      parseWatches (W.set pi w') = (W.take pi).map (fun w => WEntry.bin (watchLit w)) ++
        [WEntry.bin (watchLit w')] ++ parseWatches (W.drop (pi + 1)) := by
  obtain ⟨hpi, _⟩ := hpre pi (Nat.le_refl _)
  refine ⟨hpi, ?_, ?_⟩
  · rw [parse_bin_prefix (pi + 1) W (fun q hq => hpre q (by omega)), List.take_succ_eq_append_getElem hpi,
      List.map_append, List.map_singleton]
  · have hpre' : ∀ q (hq : q < pi + 1), ∃ h : q < (W.set pi w').length, watchIsBinary (W.set pi w')[q] = true := by
      intro q hq
      obtain ⟨h1, h2⟩ := hpre q (by omega)
      refine ⟨by simpa using h1, ?_⟩
      rw [List.getElem_set]
      split
      · exact hw'
      · exact h2
    rw [parse_bin_prefix (pi + 1) _ hpre', take_set_one W pi w' hpi, List.drop_set_of_lt (by omega),
      List.map_append, List.map_singleton]

theorem drop_loop (ws : WVec) : ∀ (R : List WEntry) (out : Array UInt32) (p : Nat),
    ws.data.toList.drop p = encodeWatches R → (∀ e ∈ R, e.WF) →
    (dropLoop ws p out).toList = out.toList ++ encodeWatches (R.filter (fun e => e != .bin ILLEGAL_LIT)) := by
  intro R
  induction R with
  | nil =>
    intro out p hd _
    have hp : ¬ p < ws.size := by
      intro hp
      have : ws.data.toList.drop p = [] := by simpa [encodeWatches] using hd
      rw [List.drop_eq_nil_iff, Array.length_toList] at this; simp [WVec.size] at hp; omega
    rw [dropLoop, dite_eq_right_iff.mpr (fun h => absurd h hp)]
    simp [encodeWatches]
  | cons e R ih =>
    intro out p hd hwf
    have hpl : p < ws.data.toList.length := by
      have : ws.data.toList.drop p ≠ [] := by
        rw [hd]; cases e <;> simp [encodeWatches, WEntry.words]
      rw [Ne, List.drop_eq_nil_iff] at this; omega
    have hp : p < ws.size := by simpa [WVec.size] using hpl
    have hwfe := hwf e (List.mem_cons_self ..)
    have hRwf : ∀ e ∈ R, e.WF := fun e he => hwf e (List.mem_cons_of_mem _ he)
    rw [dropLoop, dite_eq_left_iff.mpr (fun h => absurd hp h)]
    cases e with
    | bin o =>
      have hd' : ws.data.toList.drop p = binaryWatch o :: encodeWatches R := by
        rw [hd]; simp [encodeWatches, WEntry.words]
      obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
      have hw : ws.get! p = binaryWatch o := by rw [wvec_get!_eq ws p hpl]; exact h1
      have hb : watchIsBinary (ws.get! p) = true := by rw [hw]; exact binary_is_binary o hwfe
      have ho : watchLit (ws.get! p) = o := by rw [hw]; exact watchLit_binary o hwfe
      simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false, ho]
      rw [ih _ (p + 1) h2 hRwf]
      by_cases hk : (o != ILLEGAL_LIT) = true
      · rw [ite_eq_left hk, Array.toList_push, hw]
        have : (WEntry.bin o != WEntry.bin ILLEGAL_LIT) = true := by simpa using hk
        simp [encodeWatches, this, WEntry.words]
      · rw [ite_eq_right hk]
        have : o = ILLEGAL_LIT := by simpa using hk
        subst this; simp
    | large b rr =>
      have hd' : ws.data.toList.drop p = blockingWatch b :: (largeWatch rr :: encodeWatches R) := by
        rw [hd]; simp [encodeWatches, WEntry.words]
      obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
      obtain ⟨hL1, h3, h4⟩ := drop_cons_getElem _ _ _ _ h2
      have hw : ws.get! p = blockingWatch b := by rw [wvec_get!_eq ws p hpl]; exact h1
      have hw1 : ws.get! (p + 1) = largeWatch rr := by rw [wvec_get!_eq ws (p + 1) hL1]; exact h3
      have hb : watchIsBinary (ws.get! p) = false := by rw [hw]; exact blocking_not_binary b hwfe.1
      simp only [hb, Bool.not_false, ite_true]
      rw [ih _ (p + 2) h4 hRwf, Array.toList_push, Array.toList_push, hw, hw1]
      simp [encodeWatches, WEntry.words]

theorem dropIllegal_spec (ws : WVec) (hw : WordsOK ws.data.toList) :
    (dropIllegalWatches ws).data.toList =
      encodeWatches ((parseWatches ws.data.toList).filter (fun e => e != .bin ILLEGAL_LIT)) := by
  have := drop_loop ws (parseWatches ws.data.toList) #[] 0
    (by rw [List.drop_zero]; exact (encode_parse _ hw).symm) (parse_wf _)
  show (dropLoop ws 0 #[]).toList = _
  rw [this]; simp

/-! ### Overlaid values -/

theorem ovl_set (B : Solver) (T : List Lit) (V : ByteArray) (hV : ∀ j, V.get! j = ovl B T j) {y : Lit}
    (_hyT : y ∉ T) (hnT : NOT y ∉ T) (hvs : y.toNat < V.size) (hnvs : (NOT y).toNat < V.size) :
    ∀ j, ((V.set! y.toNat VAL_TRUE).set! (NOT y).toNat VAL_FALSE).get! j = ovl B (T ++ [y]) j := by
  have hne : (NOT y).toNat ≠ y.toNat := fun e => NOT_ne' y (UInt32.toNat_inj.mp e)
  intro j
  unfold ovl
  by_cases hj1 : j = (NOT y).toNat
  · subst hj1
    rw [ByteArray.get!_set!_self _ _ _ (by simpa using hnvs)]
    have a1 : (T ++ [y]).any (·.toNat == (NOT y).toNat) = false := by
      cases e : (T ++ [y]).any (·.toNat == (NOT y).toNat)
      · rfl
      · exfalso; have := (any_toNat _ _).mp e
        rcases List.mem_append.mp this with h' | h'
        · exact hnT h'
        · exact hne (by rw [List.mem_singleton.mp h'])
    have a2 : (T ++ [y]).any (fun z => (NOT z).toNat == (NOT y).toNat) = true :=
      (any_NOT_toNat _ _).mpr (by rw [NOT_NOT]; simp)
    rw [a1, a2]; rfl
  · rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm hj1)]
    by_cases hj2 : j = y.toNat
    · subst hj2
      rw [ByteArray.get!_set!_self _ _ _ hvs]
      have a1 : (T ++ [y]).any (·.toNat == y.toNat) = true := (any_toNat _ _).mpr (by simp)
      rw [a1]; rfl
    · rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm hj2), hV j]
      unfold ovl
      have e1 : (T ++ [y]).any (·.toNat == j) = T.any (·.toNat == j) := by
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        have : (y.toNat == j) = false := by simp; omega
        rw [this, Bool.or_false]
      have e2 : (T ++ [y]).any (fun z => (NOT z).toNat == j) = T.any (fun z => (NOT z).toNat == j) := by
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        have : ((NOT y).toNat == j) = false := by simp; omega
        rw [this, Bool.or_false]
      rw [e1, e2]

theorem ovl_isTrue {B z : Solver} {T : List Lit} (hV : ∀ j, z.asg.values.get! j = ovl B T j) (hvc : B.ValCons)
    (hun : ∀ y ∈ T, ¬ B.IsTrue y ∧ ¬ B.IsFalse y) (l : Lit) : z.IsTrue l ↔ l ∈ T ∨ B.IsTrue l := by
  unfold IsTrue
  rw [hV]
  unfold ovl
  by_cases h1 : T.any (·.toNat == l.toNat) = true
  · rw [ite_eq_left h1]; exact ⟨fun _ => Or.inl ((any_toNat _ _).mp h1), fun _ => rfl⟩
  · rw [ite_eq_right h1]
    have hl : l ∉ T := fun hm => h1 ((any_toNat _ _).mpr hm)
    by_cases h2 : T.any (fun y => (NOT y).toNat == l.toNat) = true
    · rw [ite_eq_left h2]
      have hn := (any_NOT_toNat _ _).mp h2
      have hu := hun _ hn
      refine ⟨fun e => by simp [VAL_TRUE, VAL_FALSE] at e, fun e => ?_⟩
      rcases e with e | e
      · exact absurd e hl
      · exact absurd ((hvc l).1.mp e) hu.2
    · rw [ite_eq_right h2]
      exact ⟨fun e => Or.inr e, fun e => e.elim (fun e => absurd e hl) id⟩

theorem ovl_isFalse {B z : Solver} {T : List Lit} (hV : ∀ j, z.asg.values.get! j = ovl B T j)
    (hnd : (T.map IDX).Nodup) (hun : ∀ y ∈ T, ¬ B.IsTrue y ∧ ¬ B.IsFalse y) (l : Lit) :
    z.IsFalse l ↔ NOT l ∈ T ∨ B.IsFalse l := by
  unfold IsFalse
  rw [hV]
  unfold ovl
  by_cases h1 : T.any (·.toNat == l.toNat) = true
  · rw [ite_eq_left h1]
    have hl := (any_toNat _ _).mp h1
    have hu := hun _ hl
    refine ⟨fun e => by simp [VAL_TRUE, VAL_FALSE] at e, fun e => ?_⟩
    rcases e with e | e
    · exfalso
      exact NOT_ne' l (nodup_map_eq hnd e hl (by rw [IDX_NOT]))
    · exact absurd e hu.2
  · rw [ite_eq_right h1]
    have hl : l ∉ T := fun hm => h1 ((any_toNat _ _).mpr hm)
    by_cases h2 : T.any (fun y => (NOT y).toNat == l.toNat) = true
    · rw [ite_eq_left h2]; exact ⟨fun _ => Or.inl ((any_NOT_toNat _ _).mp h2), fun _ => rfl⟩
    · rw [ite_eq_right h2]
      have hn : NOT l ∉ T := fun hm => h2 ((any_NOT_toNat _ _).mpr hm)
      exact ⟨fun e => Or.inr e, fun e => e.elim (fun e => absurd e hn) id⟩

/-! ### The temporary assignments of a probe -/

/-- `x` without the fields written by a probe. -/
def stripTT (x : Solver) : Solver :=
  { x with
    asg := { x.asg with values := .empty, trail := .empty }
    level := 0
    propagate := 0 }

/-- The binary watch at position `j` of the watch list of `l` is scanned by the propagation of the
  probe of the watch at position `pi` of `src`: it is in the binary prefix, not the probed watch and
  not a removed (illegal) one. -/
def AllowedE (x : Solver) (src : Lit) (pi : Nat) (l o : Lit) : Prop :=
  ∃ j, (∀ q (_ : q ≤ j), ∃ h : q < (x.watchesOf l).data.toList.length,
      watchIsBinary (x.watchesOf l).data.toList[q] = true) ∧
    watchLit ((x.watchesOf l).get! j) = o ∧ o ≠ ILLEGAL_LIT ∧ ¬ (l = src ∧ j = pi)

theorem AllowedE.mem {x : Solver} {src : Lit} {pi : Nat} {l o : Lit} (h : AllowedE x src pi l o) :
    WEntry.bin o ∈ x.entries l := by
  obtain ⟨j, hp, ho, _, _⟩ := h
  obtain ⟨hj, _⟩ := hp j (Nat.le_refl _)
  unfold entries
  rw [parse_bin_prefix (j + 1) _ (fun q hq => hp q (by omega)), List.take_succ_eq_append_getElem hj]
  apply List.mem_append_left
  rw [List.map_append]
  apply List.mem_append_right
  rw [← wvec_get!_eq _ _ hj]; simp [ho]

/-- The temporary assignments of a probe on top of `x`. -/
structure TT (x z : Solver) (src : Lit) (pi : Nat) : Prop where
  strip : stripTT z = stripTT x
  vals : ∀ j, z.asg.values.get! j = ovl x z.trailL j
  vsize : z.asg.values.size = x.asg.values.size
  nodup : (z.trailL.map IDX).Nodup
  valid : ∀ y ∈ z.trailL, x.ValidLit y
  unas : ∀ y ∈ z.trailL, ¬ x.IsTrue y ∧ ¬ x.IsFalse y
  head : z.trailL.head? = some (NOT src)
  just : ∀ k (hk : k < z.trailL.length), 0 < k →
    ∃ i, ∃ hi : i < k, AllowedE x src pi (NOT (z.trailL[i]'(by omega))) (z.trailL[k])

theorem TT.watches {x z : Solver} {src : Lit} {pi : Nat} (h : TT x z src pi) : z.watches = x.watches := by
  have := congrArg Solver.watches h.strip; exact this

theorem TT.vars {x z : Solver} {src : Lit} {pi : Nat} (h : TT x z src pi) : z.vars = x.vars := by
  have := congrArg Solver.vars h.strip; exact this

theorem transitiveAssign_trailL (z : Solver) (y : Lit) : (z.transitiveAssign y).trailL = z.trailL ++ [y] := by
  unfold transitiveAssign trailL; dsimp only; rw [U32Vec.view_push]

/-- `transitive_assign` of an unassigned literal justified by an allowed watch. -/
theorem TT.assign {x z : Solver} {src : Lit} {pi : Nat} (h : TT x z src pi) (hvc : x.ValCons)
    (hsz : 2 * x.vars.toNat ≤ x.asg.values.size) {y : Lit} (hy : x.ValidLit y)
    (hu : ¬ z.IsTrue y ∧ ¬ z.IsFalse y)
    (hj : ∃ i, ∃ hi : i < z.trailL.length, AllowedE x src pi (NOT (z.trailL[i]'hi)) y) :
    TT x (z.transitiveAssign y) src pi := by
  have hyT : y ∉ z.trailL := fun hm => hu.1 ((ovl_isTrue h.vals hvc h.unas y).mpr (Or.inl hm))
  have hnT : NOT y ∉ z.trailL := fun hm => hu.2 ((ovl_isFalse h.vals h.nodup h.unas y).mpr (Or.inl hm))
  have hxu : ¬ x.IsTrue y ∧ ¬ x.IsFalse y :=
    ⟨fun e => hu.1 ((ovl_isTrue h.vals hvc h.unas y).mpr (Or.inr e)),
     fun e => hu.2 ((ovl_isFalse h.vals h.nodup h.unas y).mpr (Or.inr e))⟩
  have hyl := validLit_lt hy
  have hnl := validLit_lt (validLit_not hy)
  have hvs : y.toNat < z.asg.values.size := by rw [h.vsize]; omega
  have hnvs : (NOT y).toNat < z.asg.values.size := by rw [h.vsize]; omega
  have hIy : ∀ w ∈ z.trailL, IDX w ≠ IDX y := by
    intro w hw e
    rcases (IDX_eq_iff w y).mp e with rfl | rfl
    · exact hyT hw
    · exact hnT hw
  have eT := transitiveAssign_trailL z y
  refine ⟨h.strip, fun j => ?_, ?_, ?_, fun w hw => ?_, fun w hw => ?_, ?_, fun k hk hk0 => ?_⟩
  · rw [eT]; exact ovl_set x z.trailL z.asg.values h.vals hyT hnT hvs hnvs j
  · show ((z.asg.values.set! y.toNat VAL_TRUE).set! (NOT y).toNat VAL_FALSE).size = _
    simp only [ByteArray.size_set!']; exact h.vsize
  · rw [eT, List.map_append, List.nodup_append]
    refine ⟨h.nodup, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    rw [hb] at e; exact hIy w hw e
  · rw [eT] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact h.valid w hw
    · rw [List.mem_singleton.mp hw]; exact hy
  · rw [eT] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact h.unas w hw
    · rw [List.mem_singleton.mp hw]; exact hxu
  · rw [eT]
    have := h.head
    cases hz : z.trailL with
    | nil => rw [hz] at this; simp at this
    | cons a L => rw [hz] at this; simpa using this
  · simp only [eT] at hk ⊢
    rw [List.length_append, List.length_singleton] at hk
    by_cases hkl : k < z.trailL.length
    · obtain ⟨i, hi, hA⟩ := h.just k hkl hk0
      refine ⟨i, hi, ?_⟩
      rw [List.getElem_append_left (by omega), List.getElem_append_left hkl]
      exact hA
    · have hk' : k = z.trailL.length := by omega
      subst hk'
      obtain ⟨i, hi, hA⟩ := hj
      refine ⟨i, hi, ?_⟩
      rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_refl _)]
      simpa using hA

theorem TT.init {x : Solver} {src : Lit} {pi : Nat} (hT : x.trailL = []) (hvc : x.ValCons)
    (hsz : 2 * x.vars.toNat ≤ x.asg.values.size) (hv : x.ValidLit src) (hu : ¬ x.IsTrue src ∧ ¬ x.IsFalse src) :
    TT x (transitiveProbeStart src x) src pi := by
  have hv' : x.ValidLit (NOT src) := validLit_not hv
  have hu' : ¬ x.IsTrue (NOT src) ∧ ¬ x.IsFalse (NOT src) := by
    refine ⟨fun e => hu.2 ?_, fun e => hu.1 ?_⟩
    · have := (hvc (NOT src)).1.mp e; rwa [NOT_NOT] at this
    · exact (hvc src).1.mpr e
  have eT : (transitiveProbeStart src x).trailL = [NOT src] := by
    unfold transitiveProbeStart; rw [transitiveAssign_trailL]; show x.trailL ++ _ = _; rw [hT]; rfl
  have hyl := validLit_lt hv'
  have hnl := validLit_lt (validLit_not hv')
  have hV0 : ∀ j, x.asg.values.get! j = ovl x [] j := fun j => by unfold ovl; simp
  refine ⟨rfl, fun j => ?_, ?_, ?_, fun y hy => ?_, fun y hy => ?_, by rw [eT]; rfl, fun k hk hk0 => ?_⟩
  · rw [eT]
    exact ovl_set x [] x.asg.values hV0 (by simp) (by simp) (by omega) (by omega) j
  · show ((x.asg.values.set! (NOT src).toNat VAL_TRUE).set! (NOT (NOT src)).toNat VAL_FALSE).size = _
    simp only [ByteArray.size_set!']
  · rw [eT]; simp
  · rw [eT] at hy; rw [List.mem_singleton.mp hy]; exact hv'
  · rw [eT] at hy; rw [List.mem_singleton.mp hy]; exact hu'
  · rw [eT] at hk; simp at hk; omega

/-- Values are `0`, true or false. -/
def VDom (x : Solver) : Prop := ∀ j, x.asg.values.get! j = 0 ∨ x.asg.values.get! j = VAL_TRUE ∨ x.asg.values.get! j = VAL_FALSE

theorem values_zero_of_unassigned' {x : Solver} (hd : VDom x) {y : Lit} (hun : ¬ x.IsTrue y ∧ ¬ x.IsFalse y)
    (hvc : x.ValCons) : x.asg.values.get! y.toNat = 0 ∧ x.asg.values.get! (NOT y).toNat = 0 := by
  constructor
  · rcases hd y.toNat with e | e | e
    · exact e
    · exact absurd e hun.1
    · exact absurd e hun.2
  · rcases hd (NOT y).toNat with e | e | e
    · exact e
    · exact absurd ((hvc (NOT y)).1.mp e) (by rw [NOT_NOT]; exact hun.2)
    · exact absurd ((hvc y).1.mpr e) hun.1

theorem TT.isFalse_of_vNeg {x z : Solver} {src : Lit} {pi : Nat} (h : TT x z src pi) (hd : VDom x) {o : Lit}
    (hv : vNeg (z.value o) = true) : z.IsFalse o := by
  unfold IsFalse; unfold value at hv
  rw [h.vals] at hv ⊢
  unfold ovl at hv ⊢
  split
  · rename_i h1; rw [ite_eq_left h1] at hv; simp [VAL_TRUE, vNeg] at hv
  · rename_i h1; rw [ite_eq_right h1] at hv
    split
    · rfl
    · rename_i h2; rw [ite_eq_right h2] at hv
      rcases hd o.toNat with e | e | e <;> rw [e] at hv ⊢ <;> simp_all [VAL_TRUE, vNeg]

/-- The watch loop of a probe. -/
theorem tWatchLoop_spec {x : Solver} {src dst notLit lit : Lit} {pi : Nat} (hvc : x.ValCons) (hd : VDom x)
    (hsz : 2 * x.vars.toNat ≤ x.asg.values.size)
    (hval : ∀ l o, WEntry.bin o ∈ x.entries l → o ≠ ILLEGAL_LIT → x.ValidLit o)
    (hill : notLit ≠ src → ∀ o, WEntry.bin o ∈ x.entries notLit → o ≠ ILLEGAL_LIT)
    (hn : notLit = NOT lit)
    (hpi : notLit = src → ∃ h : pi < (x.watchesOf src).data.toList.length,
      watchIsBinary (x.watchesOf src).data.toList[pi] = true)
    (ws : WVec) (hws : ws = x.watchesOf notLit) :
    ∀ (m j : Nat) (z : Solver), ws.size - j < m → TT x z src pi → lit ∈ z.trailL →
      (∀ q (_ : q < j), ∃ h : q < ws.data.toList.length, watchIsBinary ws.data.toList[q] = true) →
      TT x (transitiveWatchLoop src dst notLit pi ws j z).1 src pi ∧
      (∃ U, (transitiveWatchLoop src dst notLit pi ws j z).1.trailL = z.trailL ++ U) ∧
      ((transitiveWatchLoop src dst notLit pi ws j z).2 = .transitive → AllowedE x src pi notLit dst) ∧
      ((transitiveWatchLoop src dst notLit pi ws j z).2 = .failed → ∃ o, AllowedE x src pi notLit o ∧
        (transitiveWatchLoop src dst notLit pi ws j z).1.IsFalse o) := by
  intro m
  induction m with
  | zero => intro j z h; omega
  | succ m ih =>
  intro j z hm hz hl hpre
  have hws' : ws.data.toList = (x.watchesOf notLit).data.toList := by rw [hws]
  rw [transitiveWatchLoop]
  split
  · rename_i hj
    have hjL : j < ws.data.toList.length := by simpa [WVec.size] using hj
    have hget : ws[j] = ws.data.toList[j] := rfl
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hns, hjp⟩ := hc
      subst hjp
      refine ih (j + 1) z (by omega) hz hl (fun q hq => ?_)
      by_cases hqj : q < j
      · exact hpre q hqj
      · have : q = j := by omega
        subst this
        obtain ⟨h1, h2⟩ := hpi hns
        rw [hws', hns]; exact ⟨h1, h2⟩
    dsimp only
    rename_i hc0
    generalize hw : ws[j] = w at hget ⊢
    split
    · exact ⟨hz, ⟨[], by simp⟩, fun h => by simp at h, fun h => by simp at h⟩
    rename_i hb
    have hb' : watchIsBinary ws.data.toList[j] = true := by rw [← hget]; simpa using hb
    have hpre' : ∀ q (_ : q < j + 1), ∃ h : q < ws.data.toList.length, watchIsBinary ws.data.toList[q] = true := by
      intro q hq
      by_cases hqj : q < j
      · exact hpre q hqj
      · have : q = j := by omega
        subst this; exact ⟨hjL, hb'⟩
    split
    · exact ih (j + 1) z (by omega) hz hl hpre'
    rename_i hc1
    -- the watch is allowed
    have hA : AllowedE x src pi notLit (watchLit w) := by
      refine ⟨j, fun q hq => ?_, ?_, ?_, ?_⟩
      · have := hpre' q (by omega); rw [hws'] at this; exact this
      · rw [← hws, wvec_get!_eq ws j hjL, ← hget]
      · by_cases hns : notLit = src
        · intro e; apply hc1; simp [hns, e]
        · have hmem : WEntry.bin (watchLit w) ∈ x.entries notLit := by
            unfold entries
            rw [← hws', parse_bin_prefix (j + 1) _ hpre', List.take_succ_eq_append_getElem hjL, List.map_append]
            apply List.mem_append_left; apply List.mem_append_right; simp [hget]
          exact hill hns _ hmem
      · intro ⟨e1, e2⟩; apply hc0; simp [e1, e2]
    split
    · rename_i hd'
      have : watchLit w = dst := by simpa using hd'
      exact ⟨hz, ⟨[], by simp⟩, fun _ => this ▸ hA, fun h => by simp at h⟩
    split
    · rename_i hneg
      exact ⟨hz, ⟨[], by simp⟩, fun h => by simp at h, fun _ => ⟨_, hA, hz.isFalse_of_vNeg hd hneg⟩⟩
    split
    · rename_i h0
      have hu := unas_of_value (x := z) (by simpa using h0)
      have hne : watchLit w ≠ ILLEGAL_LIT := by obtain ⟨_, _, _, h, _⟩ := hA; exact h
      have hvo : x.ValidLit (watchLit w) := hval notLit _ hA.mem hne
      obtain ⟨i, hi, hli⟩ := List.getElem_of_mem hl
      have hz' := hz.assign hvc hsz hvo hu ⟨i, hi, by rw [hli, ← hn]; exact hA⟩
      obtain ⟨k1, ⟨U, hU⟩, k3, k4⟩ := ih (j + 1) _ (by omega) hz'
        (by rw [transitiveAssign_trailL]; exact List.mem_append_left _ hl) hpre'
      refine ⟨k1, ⟨[watchLit w] ++ U, by rw [hU, transitiveAssign_trailL, List.append_assoc]⟩, k3, k4⟩
    · exact ih (j + 1) z (by omega) hz hl hpre'
  · exact ⟨hz, ⟨[], by simp⟩, fun h => by simp at h, fun h => by simp at h⟩

/-- The propagation loop of a probe. -/
theorem tPropLoop_spec {x : Solver} {src dst : Lit} {pi : Nat} (hvc : x.ValCons) (hd : VDom x)
    (hsz : 2 * x.vars.toNat ≤ x.asg.values.size)
    (hval : ∀ l o, WEntry.bin o ∈ x.entries l → o ≠ ILLEGAL_LIT → x.ValidLit o)
    (hill : ∀ l, l ≠ src → ∀ o, WEntry.bin o ∈ x.entries l → o ≠ ILLEGAL_LIT)
    (hpi : ∃ h : pi < (x.watchesOf src).data.toList.length, watchIsBinary (x.watchesOf src).data.toList[pi] = true)
    (bound i : Nat) (ticks : UInt64) (z : Solver) (hz : TT x z src pi) :
      TT x (transitivePropLoop src dst pi bound i ticks z).1 src pi ∧
      (∃ U, (transitivePropLoop src dst pi bound i ticks z).1.trailL = z.trailL ++ U) ∧
      ((transitivePropLoop src dst pi bound i ticks z).2.1 = .transitive →
        ∃ lit ∈ (transitivePropLoop src dst pi bound i ticks z).1.trailL, AllowedE x src pi (NOT lit) dst) ∧
      ((transitivePropLoop src dst pi bound i ticks z).2.1 = .failed →
        ∃ lit ∈ (transitivePropLoop src dst pi bound i ticks z).1.trailL, ∃ o, AllowedE x src pi (NOT lit) o ∧
          (transitivePropLoop src dst pi bound i ticks z).1.IsFalse o) := by
  rw [transitivePropLoop]
  split
  · rename_i hi
    dsimp only
    have hl : z.asg.trail.get! i ∈ z.trailL := by unfold trailL; exact U32Vec.get!_mem_view _ _ hi.1
    have hws : z.watchesOf (NOT (z.asg.trail.get! i)) = x.watchesOf (NOT (z.asg.trail.get! i)) := by
      unfold watchesOf; rw [hz.watches]
    obtain ⟨g1, ⟨U, hU⟩, g3, g4⟩ := tWatchLoop_spec (dst := dst) hvc hd hsz hval
      (hill (NOT (z.asg.trail.get! i))) rfl (fun _ => hpi) _ hws
      ((z.watchesOf (NOT (z.asg.trail.get! i))).size + 1) 0 z (by omega) hz hl (fun q hq => absurd hq (Nat.not_lt_zero _))
    generalize transitiveWatchLoop src dst (NOT (z.asg.trail.get! i)) pi
      (z.watchesOf (NOT (z.asg.trail.get! i))) 0 z = R at g1 hU g3 g4
    obtain ⟨z', r⟩ := R
    dsimp only at g1 hU g3 g4 ⊢
    have hl' : z.asg.trail.get! i ∈ z'.trailL := by rw [hU]; exact List.mem_append_left _ hl
    split
    · obtain ⟨k1, ⟨V, hV⟩, k3, k4⟩ := tPropLoop_spec (dst := dst) hvc hd hsz hval hill hpi bound (i + 1) _ z' g1
      exact ⟨k1, ⟨U ++ V, by rw [hV, hU, List.append_assoc]⟩, k3, k4⟩
    · exact ⟨g1, ⟨U, hU⟩, fun h => ⟨_, hl', g3 h⟩, fun h => by obtain ⟨o, ho, hf⟩ := g4 h; exact ⟨_, hl', o, ho, hf⟩⟩
  · exact ⟨hz, ⟨[], by simp⟩, fun h => by simp at h, fun h => by simp at h⟩
termination_by bound - i
decreasing_by omega

/-- Without an outcome the loop stops at the end of the trail or at the bound. -/
theorem transitivePropLoop_exit (src dst : Lit) (pi : Nat) (bound i : Nat) (ticks : UInt64) (z : Solver) :
    (transitivePropLoop src dst pi bound i ticks z).2.1 = .none →
    (transitivePropLoop src dst pi bound i ticks z).1.asg.trail.size ≤ (transitivePropLoop src dst pi bound i ticks z).2.2.1 ∨
    bound ≤ (transitivePropLoop src dst pi bound i ticks z).2.2.1 := by
  rw [transitivePropLoop]
  by_cases hlt : i < z.asg.trail.size ∧ i < bound
  · rw [dif_pos hlt]
    dsimp only
    generalize transitiveWatchLoop src dst (NOT (z.asg.trail.get! i)) pi
      (z.watchesOf (NOT (z.asg.trail.get! i))) 0 z = R
    obtain ⟨z', r⟩ := R
    dsimp only
    split
    · exact transitivePropLoop_exit src dst pi bound (i + 1) _ z'
    · rename_i hr; intro e; dsimp only at e; subst e; exact absurd rfl hr
  · rw [dif_neg hlt]
    intro _
    dsimp only
    omega
termination_by bound - i
decreasing_by omega

/-- The trail position reached by the propagation loop of a probe is within its temporary trail. -/
theorem tPropLoop_le {x : Solver} {src dst : Lit} {pi : Nat} (hvc : x.ValCons) (hd : VDom x)
    (hsz : 2 * x.vars.toNat ≤ x.asg.values.size)
    (hval : ∀ l o, WEntry.bin o ∈ x.entries l → o ≠ ILLEGAL_LIT → x.ValidLit o)
    (hill : ∀ l, l ≠ src → ∀ o, WEntry.bin o ∈ x.entries l → o ≠ ILLEGAL_LIT)
    (hpi : ∃ h : pi < (x.watchesOf src).data.toList.length, watchIsBinary (x.watchesOf src).data.toList[pi] = true)
    (bound i : Nat) (ticks : UInt64) (z : Solver) (hz : TT x z src pi) (hi : i ≤ z.trailL.length) :
    (transitivePropLoop src dst pi bound i ticks z).2.2.1 ≤
      (transitivePropLoop src dst pi bound i ticks z).1.trailL.length := by
  rw [transitivePropLoop]
  split
  · rename_i hlt
    dsimp only
    have hl : z.asg.trail.get! i ∈ z.trailL := by unfold trailL; exact U32Vec.get!_mem_view _ _ hlt.1
    have hws : z.watchesOf (NOT (z.asg.trail.get! i)) = x.watchesOf (NOT (z.asg.trail.get! i)) := by
      unfold watchesOf; rw [hz.watches]
    obtain ⟨g1, ⟨U, hU⟩, -, -⟩ := tWatchLoop_spec (dst := dst) hvc hd hsz hval
      (hill (NOT (z.asg.trail.get! i))) rfl (fun _ => hpi) _ hws
      ((z.watchesOf (NOT (z.asg.trail.get! i))).size + 1) 0 z (by omega) hz hl (fun q hq => absurd hq (Nat.not_lt_zero _))
    generalize transitiveWatchLoop src dst (NOT (z.asg.trail.get! i)) pi
      (z.watchesOf (NOT (z.asg.trail.get! i))) 0 z = R at g1 hU
    obtain ⟨z', r⟩ := R
    dsimp only at g1 hU ⊢
    have hlen : z.trailL.length = z.asg.trail.size := by unfold trailL; rw [U32Vec.length_view]
    have hz' : i + 1 ≤ z'.trailL.length := by rw [hU, List.length_append]; omega
    split
    · exact tPropLoop_le (dst := dst) hvc hd hsz hval hill hpi bound (i + 1) _ z' g1 hz'
    · exact hz'
  · exact hi
termination_by bound - i
decreasing_by omega

/-- The temporary trail of a probe has distinct valid variables. -/
theorem TT.trail_le {x z : Solver} {src : Lit} {pi : Nat} (h : TT x z src pi) : z.trailL.length ≤ x.vars.toNat := by
  have := nodup_length_le x.vars.toNat ((z.trailL.map IDX).map UInt32.toNat)
    (List.Pairwise.map UInt32.toNat (fun a b hab e => hab (UInt32.toNat_inj.mp e)) h.nodup)
    (by
      intro v hv
      simp only [List.map_map, List.mem_map, Function.comp] at hv
      obtain ⟨l, hl, rfl⟩ := hv
      exact h.valid l hl)
  simpa using this

/-- Without an outcome the propagation loop of a probe propagates the whole temporary trail: the
  bound never stops it early. -/
theorem tPropLoop_exhaust {x : Solver} {src dst : Lit} {pi : Nat} (hvc : x.ValCons) (hd : VDom x)
    (hsz : 2 * x.vars.toNat ≤ x.asg.values.size)
    (hval : ∀ l o, WEntry.bin o ∈ x.entries l → o ≠ ILLEGAL_LIT → x.ValidLit o)
    (hill : ∀ l, l ≠ src → ∀ o, WEntry.bin o ∈ x.entries l → o ≠ ILLEGAL_LIT)
    (hpi : ∃ h : pi < (x.watchesOf src).data.toList.length, watchIsBinary (x.watchesOf src).data.toList[pi] = true)
    (i : Nat) (ticks : UInt64) (z : Solver) (hz : TT x z src pi) (hi : i ≤ z.trailL.length) :
    (transitivePropLoop src dst pi z.vars.toNat i ticks z).2.1 = .none →
    (transitivePropLoop src dst pi z.vars.toNat i ticks z).2.2.1 =
      (transitivePropLoop src dst pi z.vars.toNat i ticks z).1.trailL.length := by
  have hS := tPropLoop_spec (dst := dst) hvc hd hsz hval hill hpi z.vars.toNat i ticks z hz
  have hE := transitivePropLoop_exit src dst pi z.vars.toNat i ticks z
  have hM := tPropLoop_le (dst := dst) hvc hd hsz hval hill hpi z.vars.toNat i ticks z hz hi
  generalize transitivePropLoop src dst pi z.vars.toNat i ticks z = R at hS hE hM ⊢
  obtain ⟨z', r, j, t⟩ := R
  obtain ⟨h1, -, -, -⟩ := hS
  dsimp only at hE hM h1 ⊢
  intro hr
  have hl := h1.trail_le
  have hlen : z'.trailL.length = z'.asg.trail.size := by unfold trailL; rw [U32Vec.length_view]
  rw [hz.vars] at hE
  rcases hE hr with h | h <;> omega

theorem TT.zero {x z : Solver} {src : Lit} {pi : Nat} (h : TT x z src pi) (hk : 0 < z.trailL.length) :
    z.trailL[0] = NOT src := by
  have : z.trailL[0]? = some (NOT src) := by rw [← List.head?_eq_getElem?]; exact h.head
  rw [List.getElem?_eq_getElem hk] at this
  exact Option.some.inj this

/-- All temporary literals are true under an assignment satisfying the allowed watches (except those
  of `src`, which is false). -/
theorem TT.sem {x z : Solver} {src : Lit} {pi : Nat} (h : TT x z src pi) (τ : Lit → Bool)
    (hneg : ∀ y, τ (NOT y) = !τ y)
    (hA : ∀ l o, AllowedE x src pi l o → o ≠ src → τ l = true ∨ τ o = true) (hs : τ (NOT src) = true) :
    ∀ y ∈ z.trailL, τ y = true := by
  have key : ∀ k (hk : k < z.trailL.length), τ (z.trailL[k]) = true := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0; rw [h.zero hk]; exact hs
      · obtain ⟨i, hi, hAi⟩ := h.just k hk (by omega)
        have hti := ih i hi (by omega)
        have hne : z.trailL[k] ≠ src := by
          intro e
          have h0 := h.zero (by omega)
          have := nodup_map_eq h.nodup (List.getElem_mem hk) (List.getElem_mem (by omega : 0 < z.trailL.length))
            (by rw [e, h0, IDX_NOT])
          rw [e, h0] at this
          exact NOT_ne' src this.symm
        rcases hA _ _ hAi hne with h1 | h1
        · rw [hneg, hti] at h1; simp at h1
        · exact h1
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  exact key k hk

/-! ### Backtracking a probe -/

/-- `x` without the fields written by the transitive reduction of a literal. -/
def stripTR (x : Solver) : Solver :=
  { x with
    asg := { x.asg with values := .empty, trail := .empty }
    watches := #[]
    level := 0
    propagate := 0
    stats := {}
    flags := .empty }

theorem stripTR_stripTT (x : Solver) : stripTR (stripTT x) = stripTR x := rfl

theorem transitiveBacktrack_trailL (x : Solver) (saved : Nat) :
    (x.transitiveBacktrack saved).trailL = x.trailL.take saved := by
  unfold transitiveBacktrack trailL; dsimp only; rw [U32Vec.view_shrink]

/-- Backtracking a probe restores the values of `x`. -/
theorem tBacktrack_spec {x z z' : Solver} {src : Lit} {pi : Nat} (h : TT x z src pi) (hvx : VDom x)
    (hvc : x.ValCons) (ha : z'.asg = z.asg) (hs : stripTR z' = stripTR z) :
    stripTR (z'.transitiveBacktrack 0) = stripTR x ∧
    (∀ j, (z'.transitiveBacktrack 0).asg.values.get! j = x.asg.values.get! j) ∧
    (z'.transitiveBacktrack 0).asg.values.size = x.asg.values.size ∧
    (z'.transitiveBacktrack 0).trailL = [] ∧ (z'.transitiveBacktrack 0).level = 0 ∧
    (z'.transitiveBacktrack 0).propagate = 0 := by
  have eTL : z'.trailL = z.trailL := by unfold trailL; rw [ha]
  have hstrip : stripTR (z'.transitiveBacktrack 0) = stripTR x := by
    have e1 : stripTR (z'.transitiveBacktrack 0) = stripTR z' := rfl
    rw [e1, hs, ← stripTR_stripTT z, h.strip, stripTR_stripTT]
  obtain ⟨u1, u2⟩ := unassignFrom_spec z'.asg.trail z'.asg.values 0
  refine ⟨hstrip, fun j => ?_, ?_, by rw [transitiveBacktrack_trailL]; simp, rfl, rfl⟩
  · show (unassignFrom z'.asg.values z'.asg.trail 0).get! j = _
    rw [u2 j, ha]
    split
    · rename_i hj
      obtain ⟨y, hy, hyj⟩ := hj
      have hyT : y ∈ z.trailL := by unfold trailL; simpa using hy
      have hz := values_zero_of_unassigned' hvx (h.unas y hyT) hvc
      rcases hyj with rfl | rfl
      · exact hz.1.symm
      · exact hz.2.symm
    · rename_i hj
      rw [h.vals j]
      unfold ovl
      have a1 : z.trailL.any (·.toNat == j) = false := by
        cases e : z.trailL.any (·.toNat == j)
        · rfl
        · exfalso; obtain ⟨y, hy, e'⟩ := List.any_eq_true.mp e
          exact hj ⟨y, by unfold trailL at hy; simpa using hy, Or.inl (by simpa using e')⟩
      have a2 : z.trailL.any (fun w => (NOT w).toNat == j) = false := by
        cases e : z.trailL.any (fun w => (NOT w).toNat == j)
        · rfl
        · exfalso; obtain ⟨y, hy, e'⟩ := List.any_eq_true.mp e
          exact hj ⟨y, by unfold trailL at hy; simpa using hy, Or.inr (by simpa using e')⟩
      rw [a1, a2]; rfl
  · show (unassignFrom z'.asg.values z'.asg.trail 0).size = _
    rw [u1, ha, h.vsize]

/-! ### The loop over the binary watches of `src` -/

theorem wvec_set_toList (ws : WVec) (i : Nat) (v : UInt32) : (ws.set! i v).data.toList = ws.data.toList.set i v := by
  simp [WVec.set!, Array.set!_eq_setIfInBounds]

theorem wordsOK_cons_bin {w : UInt32} (hw : watchIsBinary w = true) (R : List UInt32) :
    WordsOK (w :: R) ↔ WordsOK R := by
  have : WordsOK (w :: R) = WordsOK R := by
    conv => lhs; unfold WordsOK
    rw [ite_eq_left hw]
  rw [this]

theorem wordsOK_bin_append : ∀ (B R : List UInt32), (∀ w ∈ B, watchIsBinary w = true) →
    (WordsOK (B ++ R) ↔ WordsOK R)
  | [], R, _ => Iff.rfl
  | w :: B, R, h => by
    have hw := h w (List.mem_cons_self ..)
    have ih := wordsOK_bin_append B R (fun v hv => h v (List.mem_cons_of_mem _ hv))
    show WordsOK (w :: (B ++ R)) ↔ _
    rw [wordsOK_cons_bin hw]; exact ih

theorem wordsOK_set_bin (W : List UInt32) (pi : Nat) (w' : UInt32)
    (hpre : ∀ q (_ : q ≤ pi), ∃ h : q < W.length, watchIsBinary W[q] = true) (hw' : watchIsBinary w' = true)
    (hW : WordsOK W) : WordsOK (W.set pi w') := by
  obtain ⟨hpi, _⟩ := hpre pi (Nat.le_refl _)
  have hB : ∀ w ∈ W.take pi, watchIsBinary w = true := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hw
    rw [List.getElem_take]; exact (hpre q (by simp at hq; omega)).2
  have e1 : W = W.take pi ++ [W[pi]] ++ W.drop (pi + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hpi, List.take_append_drop]
  have e2 : W.set pi w' = W.take pi ++ [w'] ++ W.drop (pi + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hpi]; simp
  rw [e2, List.append_assoc, wordsOK_bin_append _ _ hB]
  rw [e1, List.append_assoc, wordsOK_bin_append _ _ hB] at hW
  show WordsOK (w' :: W.drop (pi + 1)); rw [wordsOK_cons_bin hw']
  have hb := (hpre pi (Nat.le_refl _)).2
  have : WordsOK (W[pi] :: W.drop (pi + 1)) := hW
  rwa [wordsOK_cons_bin hb] at this

theorem filter_nb_erase_bin (o : Lit) : ∀ L : List WEntry,
    (L.erase (.bin o)).filter (fun e => !isBinE e) = L.filter (fun e => !isBinE e)
  | [] => rfl
  | e :: L => by
    by_cases he : e = .bin o
    · subst he; rw [List.erase_cons_head, List.filter_cons_of_neg (by simp [isBinE])]
    · rw [List.erase_cons_tail (by simpa using he)]
      by_cases hk : (!isBinE e) = true
      · rw [List.filter_cons_of_pos (p := fun e => !isBinE e) hk, List.filter_cons_of_pos (p := fun e => !isBinE e) hk,
          filter_nb_erase_bin o L]
      · rw [List.filter_cons_of_neg (p := fun e => !isBinE e) hk, List.filter_cons_of_neg (p := fun e => !isBinE e) hk,
          filter_nb_erase_bin o L]

/-- The invariant of the loop over the binary watches of `src` (from position `pi`), relative to
  the state `S` at the start of `transitive_reduce`: the watches of the reduced clauses `Del`
  (`src ∨ d` for `d ∈ Del`) are gone (`ILLEGAL_LIT` in the watch list of `src`), and every
  assignment satisfying the remaining binary clauses satisfies those of `S`. -/
structure TL (S x : Solver) (src : Lit) (pi : Nat) (Del : List Lit) : Prop where
  strip : stripTR x = stripTR S
  vals : ∀ j, x.asg.values.get! j = S.asg.values.get! j
  vsize : x.asg.values.size = S.asg.values.size
  trail : x.trailL = []
  level : x.level = 0
  prop : x.propagate = 0
  act : actF x.flags = actF S.flags
  fx : fxS x.flags = fxS S.flags
  wsize : x.watches.size = S.watches.size
  words : ∀ l, WordsOK (x.watchesOf l).data.toList
  large : ∀ l, (x.entries l).filter (fun e => !isBinE e) = (S.entries l).filter (fun e => !isBinE e)
  cnt : ∀ l y, y ≠ ILLEGAL_LIT → (x.entries l).count (.bin y) + (if l = src then Del.count y else 0) +
    (if y = src then Del.count l else 0) = (S.entries l).count (.bin y)
  ill : ∀ l, l ≠ src → (x.entries l).count (.bin ILLEGAL_LIT) = 0
  illSrc : (x.entries src).count (.bin ILLEGAL_LIT) = Del.length
  srcN : (x.watchesOf src).size = (S.watchesOf src).size
  srcSuf : ∀ q, pi ≤ q → (x.watchesOf src).get! q = (S.watchesOf src).get! q
  pre : ∀ q (_ : q < pi), ∃ h : q < (x.watchesOf src).data.toList.length,
    watchIsBinary (x.watchesOf src).data.toList[q] = true
  preS : ∀ q (_ : q < pi), ∃ h : q < (S.watchesOf src).data.toList.length,
    watchIsBinary (S.watchesOf src).data.toList[q] = true
  sem : ∀ τ : Lit → Bool, (∀ y, τ (NOT y) = !τ y) →
    (∀ a b, WEntry.bin b ∈ x.entries a → b ≠ ILLEGAL_LIT → τ a = true ∨ τ b = true) →
    (∀ l, S.RootTrue l → τ l = true) → ∀ a b, S.BinWatched a b → τ a = true ∨ τ b = true

theorem deleteBinary_frame (s : Solver) (a b : Lit) :
    (s.deleteBinary a b).watches = s.watches ∧ (s.deleteBinary a b).asg = s.asg ∧
    stripTR (s.deleteBinary a b) = stripTR s := by
  have h := strip_deleteBinary s a b
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg Solver.watches h; exact this
  · have := congrArg Solver.asg h; exact this
  · have := congrArg stripTR h; exact this

theorem bin_mem_prefix {W : List UInt32} {j : Nat}
    (hp : ∀ q (_ : q ≤ j), ∃ h : q < W.length, watchIsBinary W[q] = true) :
    ∃ h : j < W.length, WEntry.bin (watchLit W[j]) ∈ parseWatches W := by
  obtain ⟨hj, _⟩ := hp j (Nat.le_refl _)
  refine ⟨hj, ?_⟩
  rw [parse_bin_prefix (j + 1) _ (fun q hq => hp q (by omega)), List.take_succ_eq_append_getElem hj, List.map_append]
  apply List.mem_append_left; apply List.mem_append_right; simp

theorem illegal_not_valid {s : Solver} (h : s.vars.toNat < 2 ^ 30) : ¬ s.ValidLit ILLEGAL_LIT := by
  unfold ValidLit; rw [IDX_toNat]; simp [ILLEGAL_LIT]; omega

/-- The entries after removing the reduced clause `src ∨ dst`. -/
theorem tDelete_entries {y : Solver} {src dst : Lit} {pi : Nat}
    (hsl : src.toNat < y.watches.size) (hdl : dst.toNat < y.watches.size) (hne : dst ≠ src)
    (hwd : WordsOK (y.watchesOf dst).data.toList) (hws0 : WordsOK (y.watchesOf src).data.toList)
    (hs31 : src.toNat < 2 ^ 31)
    (hpre : ∀ q (_ : q ≤ pi), ∃ h : q < (y.watchesOf src).data.toList.length,
      watchIsBinary (y.watchesOf src).data.toList[q] = true) :
    let y3 := ((y.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary src dst).modifyWatches src
      (·.set! pi (binaryWatch ILLEGAL_LIT))
    y3.watchesOf src = (y.watchesOf src).set! pi (binaryWatch ILLEGAL_LIT) ∧
    y3.watchesOf dst = removeFromVector (y.watchesOf dst) (binaryWatch src) ∧
    (∀ l, l ≠ src → l ≠ dst → y3.watchesOf l = y.watchesOf l) ∧
    y3.entries dst = (y.entries dst).erase (.bin src) ∧ WordsOK (y3.watchesOf dst).data.toList ∧
    (∃ hpi : pi < (y.watchesOf src).data.toList.length,
      y.entries src = ((y.watchesOf src).data.toList.take pi).map (fun w => WEntry.bin (watchLit w)) ++
        [WEntry.bin (watchLit (y.watchesOf src).data.toList[pi])] ++
        parseWatches ((y.watchesOf src).data.toList.drop (pi + 1)) ∧
      y3.entries src = ((y.watchesOf src).data.toList.take pi).map (fun w => WEntry.bin (watchLit w)) ++
        [WEntry.bin ILLEGAL_LIT] ++ parseWatches ((y.watchesOf src).data.toList.drop (pi + 1))) ∧
    WordsOK (y3.watchesOf src).data.toList := by
  intro y3
  obtain ⟨d1, d2, d3⟩ := deleteBinary_frame (y.modifyWatches dst (removeFromVector · (binaryWatch src))) src dst
  have hsz1 : (y.modifyWatches dst (removeFromVector · (binaryWatch src))).watches.size = y.watches.size :=
    modifyWatches_size _ _ _
  have w1 : ∀ l, ((y.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary src dst).watchesOf l =
      if l = dst then removeFromVector (y.watchesOf dst) (binaryWatch src) else y.watchesOf l := by
    intro l; unfold watchesOf; rw [d1]; exact watchesOf_modify' y dst l _ hdl
  have w3 : ∀ l, y3.watchesOf l = if l = src then (((y.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary
      src dst).watchesOf src).set! pi (binaryWatch ILLEGAL_LIT) else
      ((y.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary src dst).watchesOf l := by
    intro l; exact watchesOf_modify' _ src l _ (by rw [d1, hsz1]; exact hsl)
  have ws : y3.watchesOf src = (y.watchesOf src).set! pi (binaryWatch ILLEGAL_LIT) := by
    rw [w3, ite_eq_left rfl, w1, ite_eq_right (Ne.symm hne)]
  have wd : y3.watchesOf dst = removeFromVector (y.watchesOf dst) (binaryWatch src) := by
    rw [w3, ite_eq_right hne, w1, ite_eq_left rfl]
  have hwb : watchIsBinary (binaryWatch ILLEGAL_LIT) = true := binary_is_binary _ (by simp [ILLEGAL_LIT])
  obtain ⟨hpi, p1, p2⟩ := parse_set_bin (y.watchesOf src).data.toList pi (binaryWatch ILLEGAL_LIT) hpre hwb
  obtain ⟨e1, e2⟩ := parse_erase_bin src hs31 _ hwd
  refine ⟨ws, wd, fun l h1 h2 => by rw [w3, ite_eq_right h1, w1, ite_eq_right h2], ?_, ?_, ⟨hpi, p1, ?_⟩, ?_⟩
  · show parseWatches (y3.watchesOf dst).data.toList = _
    rw [wd, removeFromVector_spec]; exact e1
  · rw [wd, removeFromVector_spec]; exact e2
  · show parseWatches (y3.watchesOf src).data.toList = _
    rw [ws, wvec_set_toList, p2, watchLit_binary _ (by simp [ILLEGAL_LIT])]
  · rw [ws, wvec_set_toList]
    exact wordsOK_set_bin _ pi _ hpre hwb hws0

/-- Removing the reduced clause `src ∨ dst` (implied by the remaining binary clauses). -/
theorem tDelete_spec {S y : Solver} {src : Lit} {pi : Nat} {Del : List Lit} (hW : S.WatchStruct)
    (hy : TL S y src pi Del) (hvs : S.ValidLit src)
    (hpi : ∃ h : pi < (y.watchesOf src).data.toList.length, watchIsBinary (y.watchesOf src).data.toList[pi] = true)
    (hpath : ∀ τ : Lit → Bool, (∀ v, τ (NOT v) = !τ v) →
      (∀ l o, AllowedE y src pi l o → o ≠ src → τ l = true ∨ τ o = true) → τ (NOT src) = true →
      τ (watchLit ((y.watchesOf src).get! pi)) = true) :
    TL S (((y.modifyWatches (watchLit ((y.watchesOf src).get! pi)) (removeFromVector · (binaryWatch src))).deleteBinary
      src (watchLit ((y.watchesOf src).get! pi))).modifyWatches src (·.set! pi (binaryWatch ILLEGAL_LIT))) src (pi + 1)
      (Del ++ [watchLit ((y.watchesOf src).get! pi)]) := by
  generalize hdst : watchLit ((y.watchesOf src).get! pi) = dst at hpath ⊢
  obtain ⟨hpiL, hpib⟩ := hpi
  have hpre : ∀ q (_ : q ≤ pi), ∃ h : q < (y.watchesOf src).data.toList.length,
      watchIsBinary (y.watchesOf src).data.toList[q] = true := by
    intro q hq
    by_cases e : q = pi
    · subst e; exact ⟨hpiL, hpib⟩
    · exact hy.pre q (by omega)
  have hget : (y.watchesOf src).get! pi = (y.watchesOf src).data.toList[pi] := wvec_get!_eq _ _ hpiL
  -- the word at `pi` is the one of `S`
  have hSsuf := hy.srcSuf pi (Nat.le_refl _)
  have hSL : pi < (S.watchesOf src).data.toList.length := by
    have e : (S.watchesOf src).data.toList.length = (y.watchesOf src).data.toList.length := by
      simp only [Array.length_toList]; exact hy.srcN.symm
    omega
  have hSget : (S.watchesOf src).get! pi = (S.watchesOf src).data.toList[pi] := wvec_get!_eq _ _ hSL
  have hpreS : ∀ q (_ : q ≤ pi), ∃ h : q < (S.watchesOf src).data.toList.length,
      watchIsBinary (S.watchesOf src).data.toList[q] = true := by
    intro q hq
    by_cases e : q = pi
    · subst e; refine ⟨hSL, ?_⟩; rw [← hSget, ← hSsuf, hget]; exact hpib
    · exact hy.preS q (by omega)
  obtain ⟨_, hmS⟩ := bin_mem_prefix hpreS
  have hdS : (S.watchesOf src).data.toList[pi] = (y.watchesOf src).data.toList[pi] := by rw [← hSget, ← hSsuf, hget]
  rw [hdS, ← hget, hdst] at hmS
  have hbS : S.BinWatched src dst := hmS
  obtain ⟨hbS', _, hvd, hne⟩ := hW.bin _ _ hbS
  have hne' : dst ≠ src := Ne.symm hne
  have hdI : dst ≠ ILLEGAL_LIT := fun e => illegal_not_valid hW.varsBound (e ▸ hvd)
  have hsI : src ≠ ILLEGAL_LIT := fun e => illegal_not_valid hW.varsBound (e ▸ hvs)
  have hsl : src.toNat < y.watches.size := by rw [hy.wsize]; exact (validLit_toNat hW hvs).2.2
  have hdl : dst.toNat < y.watches.size := by rw [hy.wsize]; exact (validLit_toNat hW hvd).2.2
  obtain ⟨t1, t2, t3, t4, t5, ⟨_, t6, t7⟩, t8⟩ := tDelete_entries (pi := pi) hsl hdl hne' (hy.words dst) (hy.words src)
    (validLit_toNat hW hvs).2.1 hpre
  rw [← hget, hdst] at t6
  obtain ⟨d1, d2, d3⟩ := deleteBinary_frame (y.modifyWatches dst (removeFromVector · (binaryWatch src))) src dst
  have f_strip : stripTR (((y.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary src dst).modifyWatches
      src (·.set! pi (binaryWatch ILLEGAL_LIT))) = stripTR y := d3
  have f_asg : (((y.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary src dst).modifyWatches
      src (·.set! pi (binaryWatch ILLEGAL_LIT))).asg = y.asg := d2
  have f_act : actF (((y.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary src dst).modifyWatches
      src (·.set! pi (binaryWatch ILLEGAL_LIT))).flags = actF y.flags := actF_deleteBinary _ _ _
  have f_fx : fxS (((y.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary src dst).modifyWatches
      src (·.set! pi (binaryWatch ILLEGAL_LIT))).flags = fxS y.flags := fxS_deleteBinary _ _ _
  have f_lp : (((y.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary src dst).modifyWatches
      src (·.set! pi (binaryWatch ILLEGAL_LIT))).level = y.level ∧
      (((y.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary src dst).modifyWatches
      src (·.set! pi (binaryWatch ILLEGAL_LIT))).propagate = y.propagate := by
    have h := strip_deleteBinary (y.modifyWatches dst (removeFromVector · (binaryWatch src))) src dst
    have e1 := congrArg Solver.level h
    have e2 := congrArg Solver.propagate h
    exact ⟨e1, e2⟩
  have f_wsz : (((y.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary src dst).modifyWatches
      src (·.set! pi (binaryWatch ILLEGAL_LIT))).watches.size = y.watches.size := by
    rw [modifyWatches_size, d1, modifyWatches_size]
  generalize ((y.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary src dst).modifyWatches src
    (·.set! pi (binaryWatch ILLEGAL_LIT)) = y3 at t1 t2 t3 t4 t5 t6 t7 t8 f_strip f_asg f_act f_fx f_wsz f_lp ⊢
  generalize ((y.watchesOf src).data.toList.take pi).map (fun w => WEntry.bin (watchLit w)) = A at t6 t7
  generalize parseWatches ((y.watchesOf src).data.toList.drop (pi + 1)) = R at t6 t7
  have hE3 : ∀ l, l ≠ src → l ≠ dst → y3.entries l = y.entries l := fun l h1 h2 => by
    unfold entries; rw [t3 l h1 h2]
  -- the counts of the two removed watches
  have c1 : 1 ≤ (y.entries src).count (.bin dst) := by
    rw [t6]; simp [List.count_append]; omega
  have c2 : (y.entries dst).count (.bin src) = (y.entries src).count (.bin dst) := by
    have k1 := hy.cnt dst src hsI
    have k2 := hy.cnt src dst hdI
    rw [ite_eq_right hne', ite_eq_left rfl] at k1
    rw [ite_eq_left rfl, ite_eq_right hne'] at k2
    have k3 := hW.binCnt src dst
    omega
  have cS : ∀ v, (y3.entries src).count (.bin v) + (if v = dst then 1 else 0) =
      (y.entries src).count (.bin v) + (if v = ILLEGAL_LIT then 1 else 0) := by
    intro v; rw [t6, t7]
    simp only [List.count_append, List.count_singleton, beq_iff_eq, WEntry.bin.injEq]
    by_cases h1 : v = dst
    · subst h1
      have h2 : ¬ v = ILLEGAL_LIT := hdI
      have h2' : ¬ ILLEGAL_LIT = v := fun e => h2 e.symm
      simp only [h2, h2', ite_true, ite_false]; omega
    · have h1' : ¬ dst = v := fun e => h1 e.symm
      by_cases h2 : v = ILLEGAL_LIT
      · subst h2; simp only [h1, h1', ite_true, ite_false]; omega
      · have h2' : ¬ ILLEGAL_LIT = v := fun e => h2 e.symm
        simp only [h1, h1', h2, h2', ite_false]
  have cD : ∀ v, (y3.entries dst).count (.bin v) + (if v = src then 1 else 0) = (y.entries dst).count (.bin v) := by
    intro v; rw [t4]
    by_cases h1 : v = src
    · subst h1; rw [List.count_erase_self, ite_eq_left rfl]
      have := c2; have := c1
      generalize (y.entries dst).count (.bin v) = c at *
      omega
    · rw [List.count_erase_of_ne (by simpa using h1), ite_eq_right h1, Nat.add_zero]
  have hsrcL : (y3.watchesOf src).data.toList = (y.watchesOf src).data.toList.set pi (binaryWatch ILLEGAL_LIT) := by
    rw [t1, wvec_set_toList]
  have hwb : watchIsBinary (binaryWatch ILLEGAL_LIT) = true := binary_is_binary _ (by simp [ILLEGAL_LIT])
  refine ⟨f_strip.trans hy.strip, fun j => by rw [f_asg]; exact hy.vals j, by rw [f_asg]; exact hy.vsize,
    by unfold trailL; rw [f_asg]; exact hy.trail, ?_, ?_, by rw [f_act]; exact hy.act, by rw [f_fx]; exact hy.fx,
    by rw [f_wsz]; exact hy.wsize, fun l => ?_, fun l => ?_, fun l v hv => ?_, fun l hl => ?_, ?_, ?_,
    fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_⟩
  · rw [f_lp.1]; exact hy.level
  · rw [f_lp.2]; exact hy.prop
  · -- words
    by_cases h1 : l = src
    · subst h1; exact t8
    · by_cases h2 : l = dst
      · subst h2; exact t5
      · rw [t3 l h1 h2]; exact hy.words l
  · -- large
    rw [← hy.large l]
    by_cases h1 : l = src
    · subst h1; rw [t6, t7]; simp [List.filter_append, isBinE]
    · by_cases h2 : l = dst
      · subst h2; rw [t4, filter_nb_erase_bin]
      · rw [hE3 l h1 h2]
  · -- counts
    have hDc : ∀ u, (Del ++ [dst]).count u = Del.count u + if u = dst then 1 else 0 := by
      intro u; rw [List.count_append, List.count_singleton]
      by_cases h : u = dst
      · rw [h]; simp
      · have : (dst == u) = false := by simpa using fun e => h e.symm
        rw [this, ite_eq_right h]; rfl
    have hc := hy.cnt l v hv
    rw [hDc, hDc]
    by_cases h1 : l = src
    · have kS := cS v
      rw [ite_eq_right hv] at kS
      rw [h1] at hc ⊢
      have hd : ¬ src = dst := fun e => hne' e.symm
      rw [ite_eq_left rfl] at hc ⊢
      rw [ite_eq_right hd]
      by_cases h2 : v = src
      · rw [ite_eq_left h2] at hc ⊢; omega
      · rw [ite_eq_right h2] at hc ⊢; omega
    · rw [ite_eq_right h1] at hc ⊢
      by_cases h3 : l = dst
      · have kD := cD v
        rw [h3] at hc ⊢
        rw [ite_eq_left rfl]
        by_cases h2 : v = src
        · rw [ite_eq_left h2] at hc kD ⊢; omega
        · rw [ite_eq_right h2] at hc kD ⊢; omega
      · rw [hE3 l h1 h3, ite_eq_right h3, Nat.add_zero]; exact hc
  · -- no illegal watches outside `src`
    by_cases h3 : l = dst
    · rw [h3]; have := cD ILLEGAL_LIT; rw [ite_eq_right (Ne.symm hsI)] at this; rw [Nat.add_zero] at this
      rw [this]; exact hy.ill dst hne'
    · rw [hE3 l hl h3]; exact hy.ill l hl
  · -- the illegal watches of `src`
    have := cS ILLEGAL_LIT
    rw [ite_eq_right (Ne.symm hdI), ite_eq_left rfl, hy.illSrc] at this
    rw [List.length_append, List.length_singleton]; omega
  · rw [t1]; simp [WVec.set!, WVec.size]; exact hy.srcN
  · rw [t1, WVec.get!_set!, ite_eq_right (fun h => by omega)]; exact hy.srcSuf q (by omega)
  · rw [hsrcL]
    refine ⟨by simp; exact (hpre q (by omega)).1, ?_⟩
    rw [List.getElem_set]
    split
    · exact hwb
    · exact (hpre q (by omega)).2
  · exact hpreS q (by omega)
  · -- every assignment satisfying the remaining binary clauses satisfies `src ∨ dst`
    intro τ hneg hτ3 hroot
    have hA3 : ∀ l o, AllowedE y src pi l o → o ≠ src → τ l = true ∨ τ o = true := by
      intro l o hA ho
      have hoI : o ≠ ILLEGAL_LIT := by obtain ⟨_, _, _, h, _⟩ := hA; exact h
      apply hτ3 l o _ hoI
      by_cases h1 : l = src
      · subst h1
        obtain ⟨j, hp, hoj, _, hjp⟩ := hA
        have hjpi : j ≠ pi := fun e => hjp ⟨rfl, e⟩
        have hp3 : ∀ q (_ : q ≤ j), ∃ h : q < (y3.watchesOf l).data.toList.length,
            watchIsBinary (y3.watchesOf l).data.toList[q] = true := by
          intro q hq
          obtain ⟨hq1, hq2⟩ := hp q hq
          rw [hsrcL]
          refine ⟨by simpa using hq1, ?_⟩
          rw [List.getElem_set]
          split
          · exact hwb
          · exact hq2
        obtain ⟨hj3, hm⟩ := bin_mem_prefix hp3
        have : (y3.watchesOf l).data.toList[j] = (y.watchesOf l).data.toList[j]'(hp j (Nat.le_refl _)).1 := by
          simp only [hsrcL, List.getElem_set, ite_eq_right (Ne.symm hjpi)]
        rw [this, ← wvec_get!_eq _ _ (hp j (Nat.le_refl _)).1, hoj] at hm
        exact hm
      · by_cases h2 : l = dst
        · subst h2; rw [t4]; exact (List.mem_erase_of_ne (by simpa using ho)).mpr hA.mem
        · rw [hE3 l h1 h2]; exact hA.mem
    have hsd : τ src = true ∨ τ dst = true := by
      cases hs : τ src
      · right; apply hpath τ hneg hA3; rw [hneg, hs]; rfl
      · left; rfl
    apply hy.sem τ hneg _ hroot
    intro a b hab hbI
    by_cases h1 : a = src
    · subst h1
      by_cases h2 : b = dst
      · subst h2; exact hsd
      · apply hτ3 a b _ hbI
        have := cS b
        rw [ite_eq_right h2, ite_eq_right hbI] at this
        apply List.count_pos_iff.mp
        rw [Nat.add_zero, Nat.add_zero] at this; rw [this]; exact List.count_pos_iff.mpr hab
    · by_cases h2 : a = dst
      · subst h2
        by_cases h3 : b = src
        · subst h3; exact hsd.symm
        · apply hτ3 a b _ hbI
          rw [t4]; exact (List.mem_erase_of_ne (by simpa using h3)).mpr hab
      · apply hτ3 a b _ hbI
        rw [hE3 a h1 h2]; exact hab

/-- Moving to the next watch of `src`. -/
theorem TL.next {S x : Solver} {src : Lit} {pi : Nat} {Del : List Lit} (h : TL S x src pi Del)
    (hpi : ∃ hp : pi < (x.watchesOf src).data.toList.length, watchIsBinary (x.watchesOf src).data.toList[pi] = true) :
    TL S x src (pi + 1) Del := by
  obtain ⟨hpiL, hpib⟩ := hpi
  have hSL : pi < (S.watchesOf src).data.toList.length := by
    have e : (S.watchesOf src).data.toList.length = (x.watchesOf src).data.toList.length := by
      simp only [Array.length_toList]; exact h.srcN.symm
    omega
  refine ⟨h.strip, h.vals, h.vsize, h.trail, h.level, h.prop, h.act, h.fx, h.wsize, h.words, h.large, h.cnt, h.ill,
    h.illSrc, h.srcN, fun q hq => h.srcSuf q (by omega), fun q hq => ?_, fun q hq => ?_, h.sem⟩
  · by_cases e : q = pi
    · subst e; exact ⟨hpiL, hpib⟩
    · exact h.pre q (by omega)
  · by_cases e : q = pi
    · subst e
      refine ⟨hSL, ?_⟩
      rw [← wvec_get!_eq _ _ hSL, ← h.srcSuf q (Nat.le_refl _), wvec_get!_eq _ _ hpiL]; exact hpib
    · exact h.preS q (by omega)

/-- The invariant carries over to a state with the same watches and the same root values. -/
theorem TL.of_frame {S x y : Solver} {src : Lit} {pi : Nat} {Del : List Lit} (h : TL S x src pi Del)
    (hs : stripTR y = stripTR x) (hw : y.watches = x.watches) (hv : ∀ j, y.asg.values.get! j = x.asg.values.get! j)
    (hvs : y.asg.values.size = x.asg.values.size) (ht : y.trailL = []) (hl : y.level = 0) (hp : y.propagate = 0)
    (hf : y.flags = x.flags) : TL S y src pi Del := by
  have eW : ∀ l, y.watchesOf l = x.watchesOf l := fun l => by unfold watchesOf; rw [hw]
  have eE : ∀ l, y.entries l = x.entries l := fun l => by unfold entries; rw [eW]
  refine ⟨hs.trans h.strip, fun j => by rw [hv]; exact h.vals j, by rw [hvs]; exact h.vsize, ht, hl, hp,
    by rw [hf]; exact h.act, by rw [hf]; exact h.fx, by rw [hw]; exact h.wsize, fun l => by rw [eW]; exact h.words l,
    fun l => by rw [eE]; exact h.large l, fun l v hv' => by rw [eE]; exact h.cnt l v hv',
    fun l hl' => by rw [eE]; exact h.ill l hl', by rw [eE]; exact h.illSrc, by rw [eW]; exact h.srcN,
    fun q hq => by rw [eW]; exact h.srcSuf q hq, fun q hq => by rw [eW]; exact h.pre q hq, h.preS,
    fun τ hn hτ hr => h.sem τ hn (fun a b hab hb => hτ a b (by rw [eE]; exact hab) hb) hr⟩

/-- A failed probe: `src` is implied. -/
theorem TT.failed_implied {Φ : (Nat → Bool) → Prop} {x z : Solver} {src : Lit} {pi : Nat} (h : TT x z src pi)
    (hA : ∀ l o, AllowedE x src pi l o → Implied Φ [l, o]) (hF : ∀ o, x.IsFalse o → Implied Φ [NOT o])
    (hf : ∃ lit ∈ z.trailL, ∃ o, AllowedE x src pi (NOT lit) o ∧ z.IsFalse o) : Implied Φ [src] := by
  intro β hβ
  refine ⟨src, List.mem_singleton_self _, ?_⟩
  cases hs : litVal β src
  · exfalso
    have hneg : ∀ y, litVal β (NOT y) = !litVal β y := fun y => litVal_NOT β y
    have hT := h.sem (litVal β) hneg (fun l o hlo _ => by
      obtain ⟨w, hw, hv⟩ := hA l o hlo β hβ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Or.inl hv
      · exact Or.inr hv) (by rw [hneg, hs]; rfl)
    obtain ⟨lit, hlit, o, hAo, hfo⟩ := hf
    have hlt := hT lit hlit
    have ho : litVal β o = true := by
      obtain ⟨w, hw, hv⟩ := hA _ _ hAo β hβ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [hneg, hlt] at hv; simp at hv
      · exact hv
    rcases (ovl_isFalse h.vals h.nodup h.unas o).mp hfo with hn | hn
    · have := hT _ hn; rw [hneg, ho] at this; simp at this
    · obtain ⟨w, hw, hv⟩ := hF o hn β hβ
      simp only [List.mem_singleton] at hw
      rw [hw, hneg, ho] at hv; simp at hv
  · rfl

/-! ### One probe -/

theorem TL.isTrue {S x : Solver} {src : Lit} {pi : Nat} {Del : List Lit} (h : TL S x src pi Del) (l : Lit) :
    x.IsTrue l ↔ S.IsTrue l := by unfold IsTrue; rw [h.vals]
theorem TL.isFalse {S x : Solver} {src : Lit} {pi : Nat} {Del : List Lit} (h : TL S x src pi Del) (l : Lit) :
    x.IsFalse l ↔ S.IsFalse l := by unfold IsFalse; rw [h.vals]
theorem TL.vars {S x : Solver} {src : Lit} {pi : Nat} {Del : List Lit} (h : TL S x src pi Del) : x.vars = S.vars := by
  have := congrArg Solver.vars h.strip; exact this
theorem TL.valCons {S x : Solver} {src : Lit} {pi : Nat} {Del : List Lit} (h : TL S x src pi Del) (hc : S.Core) :
    x.ValCons := fun l => by simp only [h.isTrue, h.isFalse]; exact hc.valCons l
theorem TL.vdom {S x : Solver} {src : Lit} {pi : Nat} {Del : List Lit} (h : TL S x src pi Del) (hc : S.Core) :
    VDom x := fun j => by rw [h.vals]; exact hc.domain j
theorem TL.validLit {S x : Solver} {src : Lit} {pi : Nat} {Del : List Lit} (h : TL S x src pi Del) (l : Lit) :
    x.ValidLit l ↔ S.ValidLit l := by unfold ValidLit; rw [h.vars]

/-- A binary watch of `x` (not removed) is one of `S`. -/
theorem TL.binS {S x : Solver} {src : Lit} {pi : Nat} {Del : List Lit} (h : TL S x src pi Del) {l o : Lit}
    (hm : WEntry.bin o ∈ x.entries l) (ho : o ≠ ILLEGAL_LIT) : S.BinWatched l o := by
  have h1 := h.cnt l o ho
  have h2 : 0 < (x.entries l).count (.bin o) := List.count_pos_iff.mpr hm
  show WEntry.bin o ∈ S.entries l
  apply List.count_pos_iff.mp
  omega

theorem probeEnd_frame (saved : Nat) (R : Solver × TStop × Nat × UInt64) :
    (transitiveProbeEnd saved R).2 = R.2.1 ∧ ∃ z', z'.asg = R.1.asg ∧ stripTR z' = stripTR R.1 ∧
      z'.watches = R.1.watches ∧ z'.flags = R.1.flags ∧ (transitiveProbeEnd saved R).1 = z'.transitiveBacktrack saved := by
  obtain ⟨z, r, i, tk⟩ := R
  refine ⟨rfl, ?_⟩
  refine ⟨_, ?_, ?_, ?_, ?_, rfl⟩ <;> rfl

/-- One probe of `transitive_reduce`. -/
theorem tProbe_spec {Φ : (Nat → Bool) → Prop} {S x : Solver} {src : Lit} {pi : Nat} {Del : List Lit}
    (hS : SearchInv Φ S) (hl0 : S.level = 0) (hx : TL S x src pi Del) (hvs : S.ValidLit src)
    (hus : ¬ S.IsTrue src ∧ ¬ S.IsFalse src)
    (hpi : ∃ h : pi < (x.watchesOf src).data.toList.length, watchIsBinary (x.watchesOf src).data.toList[pi] = true)
    {dst : Lit} (hdS : dst ≠ src) :
    TL S (transitiveProbe src dst pi x).1 src pi Del ∧ (transitiveProbe src dst pi x).1.watches = x.watches ∧
    ((transitiveProbe src dst pi x).2 = .transitive → ∀ τ : Lit → Bool, (∀ v, τ (NOT v) = !τ v) →
      (∀ l o, AllowedE x src pi l o → o ≠ src → τ l = true ∨ τ o = true) → τ (NOT src) = true → τ dst = true) ∧
    ((transitiveProbe src dst pi x).2 = .failed → Implied Φ [src]) := by
  have hc := hS.inv.core
  have hW := hS.inv.ws
  have hvc := hx.valCons hc
  have hd := hx.vdom hc
  have hsz : 2 * x.vars.toNat ≤ x.asg.values.size := by rw [hx.vars, hx.vsize]; exact hc.sizes.1
  have hval : ∀ l o, WEntry.bin o ∈ x.entries l → o ≠ ILLEGAL_LIT → x.ValidLit o := fun l o hm ho =>
    (hx.validLit o).mpr (hW.bin _ _ (hx.binS hm ho)).2.2.1
  have hill : ∀ l, l ≠ src → ∀ o, WEntry.bin o ∈ x.entries l → o ≠ ILLEGAL_LIT := fun l hl o hm e => by
    have := hx.ill l hl; rw [List.count_eq_zero] at this; exact this (e ▸ hm)
  have h0 : TT x (transitiveProbeStart src x) src pi :=
    TT.init hx.trail hvc hsz ((hx.validLit src).mpr hvs) ⟨fun e => hus.1 ((hx.isTrue src).mp e),
      fun e => hus.2 ((hx.isFalse src).mp e)⟩
  have hz := tPropLoop_spec (dst := dst) hvc hd hsz hval hill hpi (transitiveProbeStart src x).vars.toNat
    (transitiveProbeStart src x).propagate 0 _ h0
  unfold transitiveProbe
  dsimp only
  generalize transitivePropLoop src dst pi (transitiveProbeStart src x).vars.toNat (transitiveProbeStart src x).propagate 0
    (transitiveProbeStart src x) = R at hz ⊢
  obtain ⟨e1, z', a1, a2, a3, a4, a5⟩ := probeEnd_frame x.propagate R
  rw [a5, e1, hx.prop]
  obtain ⟨hT, _, htr, hfa⟩ := hz
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := tBacktrack_spec hT hd hvc a1 a2
  have hwz : (z'.transitiveBacktrack 0).watches = x.watches := by
    show z'.watches = _; rw [a3]; exact hT.watches
  have hfz : (z'.transitiveBacktrack 0).flags = x.flags := by
    show z'.flags = _; rw [a4]; have := congrArg Solver.flags hT.strip; exact this
  refine ⟨hx.of_frame b1 hwz b2 b3 b4 b5 b6 hfz, hwz, fun hr τ hneg hA hs => ?_, fun hr => ?_⟩
  · obtain ⟨lit, hlit, hAl⟩ := htr hr
    have hTl := hT.sem τ hneg hA hs lit hlit
    rcases hA _ _ hAl hdS with h1 | h1
    · rw [hneg, hTl] at h1; simp at h1
    · exact h1
  · refine hT.failed_implied (fun l o hlo => ?_) (fun o ho => ?_) (hfa hr)
    · have hoI : o ≠ ILLEGAL_LIT := by obtain ⟨_, _, _, h, _⟩ := hlo; exact h
      exact hS.inv.db _ (Or.inr ⟨l, o, hx.binS hlo.mem hoI, rfl⟩)
    · have hf : S.IsFalse o := (hx.isFalse o).mp ho
      have ht : S.IsTrue (NOT o) := (hc.valCons (NOT o)).1.mpr (by rw [NOT_NOT]; exact hf)
      exact hS.inv.roots _ ht (by have := hS.inv.levelOK.trueLe _ ht; rw [hl0] at this; simpa using this)

/-! ### The loop over the binary watches of `src` -/

theorem AllowedE.congr {x y : Solver} (hw : y.watches = x.watches) {src : Lit} {pi : Nat} {l o : Lit} :
    AllowedE y src pi l o ↔ AllowedE x src pi l o := by
  unfold AllowedE watchesOf; rw [hw]

theorem transitiveRemove_eq (src dst : Lit) (pi : Nat) (s : Solver) : transitiveRemove src dst pi s =
    ((s.modifyWatches dst (removeFromVector · (binaryWatch src))).deleteBinary src dst).modifyWatches src
      (·.set! pi (binaryWatch ILLEGAL_LIT)) := rfl

theorem tSrcLoop_spec {Φ : (Nat → Bool) → Prop} {S : Solver} (hS : SearchInv Φ S) (hl0 : S.level = 0) {src : Lit}
    (hvs : S.ValidLit src) (hus : ¬ S.IsTrue src ∧ ¬ S.IsFalse src) (limit : UInt64) :
    ∀ (m pi reduced : Nat) (Del : List Lit) (x : Solver), (S.watchesOf src).size - pi < m →
      TL S x src pi Del → reduced = Del.length →
      ∃ pi' Del', TL S (transitiveSrcLoop src limit (S.watchesOf src).size pi reduced x).s src pi' Del' ∧
        (transitiveSrcLoop src limit (S.watchesOf src).size pi reduced x).reduced = Del'.length ∧
        ((transitiveSrcLoop src limit (S.watchesOf src).size pi reduced x).failed = true → Implied Φ [src]) := by
  have hW := hS.inv.ws
  intro m
  induction m with
  | zero => intro pi reduced Del x h; omega
  | succ m ih =>
  intro pi reduced Del x hm hx hred
  rw [transitiveSrcLoop]
  split
  · rename_i hpn
    dsimp only
    have hpiL : pi < (x.watchesOf src).data.toList.length := by
      have := hx.srcN; simp only [WVec.size] at this hpn; simp only [Array.length_toList]; omega
    have hget : (x.watchesOf src).get! pi = (x.watchesOf src).data.toList[pi] := wvec_get!_eq _ _ hpiL
    split
    · exact ⟨pi, Del, hx, hred, fun h => by simp at h⟩
    rename_i hb
    have hb' : watchIsBinary (x.watchesOf src).data.toList[pi] = true := by rw [← hget]; simpa using hb
    have hpi : ∃ h : pi < (x.watchesOf src).data.toList.length, watchIsBinary (x.watchesOf src).data.toList[pi] = true :=
      ⟨hpiL, hb'⟩
    have hx' := hx.next hpi
    -- the probed binary clause is one of `S`
    have hSL : pi < (S.watchesOf src).data.toList.length := by
      have e : (S.watchesOf src).data.toList.length = (x.watchesOf src).data.toList.length := by
        simp only [Array.length_toList]; exact hx.srcN.symm
      omega
    have hpreS : ∀ q (_ : q ≤ pi), ∃ h : q < (S.watchesOf src).data.toList.length,
        watchIsBinary (S.watchesOf src).data.toList[q] = true := by
      intro q hq
      by_cases e : q = pi
      · subst e; refine ⟨hSL, ?_⟩; rw [← wvec_get!_eq _ _ hSL, ← hx.srcSuf q (Nat.le_refl _), hget]; exact hb'
      · exact hx.preS q (by omega)
    obtain ⟨_, hmS⟩ := bin_mem_prefix hpreS
    rw [← wvec_get!_eq _ _ hSL, ← hx.srcSuf pi (Nat.le_refl _)] at hmS
    have hdS : watchLit ((x.watchesOf src).get! pi) ≠ src := fun e => (hW.bin _ _ hmS).2.2.2 e.symm
    split
    · exact ih (pi + 1) reduced Del x (by omega) hx' hred
    split
    · exact ih (pi + 1) reduced Del x (by omega) hx' hred
    obtain ⟨p1, p2, p3, p4⟩ := tProbe_spec hS hl0 hx hvs hus hpi hdS
    generalize transitiveProbe src (watchLit ((x.watchesOf src).get! pi)) pi x = P at p1 p2 p3 p4
    obtain ⟨y, r⟩ := P
    dsimp only at p1 p2 p3 p4 ⊢
    have hwy : y.watchesOf src = x.watchesOf src := by unfold watchesOf; rw [p2]
    have hpiy : ∃ h : pi < (y.watchesOf src).data.toList.length, watchIsBinary (y.watchesOf src).data.toList[pi] = true := by
      rw [hwy]; exact hpi
    by_cases hrt : r = .transitive
    · subst hrt
      have hD := tDelete_spec hW p1 hvs hpiy (fun τ hneg hA hs => by
        rw [hwy]; exact p3 rfl τ hneg (fun l o h ho => hA l o ((AllowedE.congr p2).mpr h) ho) hs)
      rw [hwy, ← transitiveRemove_eq] at hD
      simp only [show (TStop.transitive == TStop.transitive) = true from rfl, ite_true,
        show (TStop.transitive == TStop.failed) = false from rfl, Bool.false_eq_true, ite_false]
      split
      · exact ⟨pi + 1, _, hD, by rw [hred]; simp, fun h => by simp at h⟩
      · exact ih (pi + 1) (reduced + 1) _ _ (by omega) hD (by rw [hred]; simp)
    · have hr1 : (r == TStop.transitive) = false := by
        cases r with
        | none => rfl
        | transitive => exact absurd rfl hrt
        | failed => rfl
      simp only [hr1, Bool.false_eq_true, ite_false]
      split
      · rename_i hf
        have : r = .failed := by
          cases r with
          | none => exact absurd hf (by decide)
          | transitive => exact absurd rfl hrt
          | failed => rfl
        exact ⟨pi, Del, p1, hred, fun _ => p4 this⟩
      split
      · exact ⟨pi, Del, p1, hred, fun h => by simp at h⟩
      · exact ih (pi + 1) reduced Del y (by omega) (p1.next hpiy) hred
  · exact ⟨pi, Del, hx, hred, fun h => by simp at h⟩

/-! ### The end of `transitive_reduce` -/

theorem TL.init {Φ : (Nat → Bool) → Prop} {S : Solver} (hS : SearchInv Φ S) (hT : S.trailL = [])
    (hp : S.propagate = 0) (hl : S.level = 0) (src : Lit) : TL S S src 0 [] := by
  have hW := hS.inv.ws
  refine ⟨rfl, fun _ => rfl, rfl, hT, hl, hp, rfl, rfl, rfl, hW.words, fun _ => rfl, fun l v _ => by simp, fun l _ => ?_,
    ?_, rfl, fun _ _ => rfl, fun q hq => absurd hq (Nat.not_lt_zero _), fun q hq => absurd hq (Nat.not_lt_zero _),
    fun τ _ hτ _ a b hab => hτ a b hab (fun e => illegal_not_valid hW.varsBound (e ▸ (hW.bin a b hab).2.2.1))⟩
  · exact List.count_eq_zero.mpr (fun hm => illegal_not_valid hW.varsBound (hW.bin l _ hm).2.2.1)
  · exact List.count_eq_zero.mpr (fun hm => illegal_not_valid hW.varsBound (hW.bin src _ hm).2.2.1)

/-- The state `S` with the counters and flags of `f`. -/
abbrev scratchTR (S f : Solver) : Solver :=
  { S with
    stats := f.stats
    flags := f.flags }

theorem eq_of_stripTR {f S : Solver} (h : stripTR f = stripTR S) (hv : f.asg.values = S.asg.values)
    (hl : f.level = S.level) (hp : f.propagate = S.propagate) :
    f = { withLR (scratchTR S f) f.asg.trail S.asg.aLevel S.asg.aReason S.asg.aBits with watches := f.watches } := by
  have e1 : ∀ T : Solver, stripTR f = T → f = { T with
      asg := { T.asg with
        values := f.asg.values
        trail := f.asg.trail }
      watches := f.watches
      level := f.level
      propagate := f.propagate
      stats := f.stats
      flags := f.flags } := by
    intro T hT; subst hT; rfl
  refine (e1 _ h).trans ?_
  rw [hv, hl, hp]
  rfl

/-- The watch lists after the compaction at the end of `transitive_reduce`. -/
theorem tCompact_entries {S x : Solver} {src : Lit} {pi : Nat} {Del : List Lit} (hW : S.WatchStruct)
    (hx : TL S x src pi Del) (hvs : S.ValidLit src) (reduced : Nat) (hred : reduced = Del.length) :
    let f := if (reduced != 0) = true then x.modifyWatches src dropIllegalWatches else x
    stripTR f = stripTR x ∧ f.asg = x.asg ∧ f.level = x.level ∧ f.propagate = x.propagate ∧ f.flags = x.flags ∧
      f.watches.size = x.watches.size ∧ (∀ l, WordsOK (f.watchesOf l).data.toList) ∧
      (∀ l, f.entries l = if l = src then (x.entries src).filter (fun e => e != .bin ILLEGAL_LIT) else x.entries l) := by
  intro f
  have hsl : src.toNat < x.watches.size := by rw [hx.wsize]; exact (validLit_toNat hW hvs).2.2
  by_cases hr : (reduced != 0) = true
  · have ef : f = x.modifyWatches src dropIllegalWatches := by show (if _ then _ else _) = _; rw [ite_eq_left hr]
    rw [ef]
    have hw : ∀ l, (x.modifyWatches src dropIllegalWatches).watchesOf l =
        if l = src then dropIllegalWatches (x.watchesOf src) else x.watchesOf l := fun l => watchesOf_modify' x src l _ hsl
    have hd := dropIllegal_spec (x.watchesOf src) (hx.words src)
    have hwf : ∀ e ∈ (x.entries src).filter (fun e => e != .bin ILLEGAL_LIT), e.WF :=
      fun e he => parse_wf _ e (List.mem_filter.mp he).1
    obtain ⟨p1, p2⟩ := parse_encode _ hwf
    refine ⟨rfl, rfl, rfl, rfl, rfl, modifyWatches_size _ _ _, fun l => ?_, fun l => ?_⟩
    · rw [hw]; split
      · rw [hd]; exact p2
      · exact hx.words l
    · show parseWatches ((x.modifyWatches src dropIllegalWatches).watchesOf l).data.toList = _
      rw [hw]; split
      · rw [hd]; exact p1
      · rfl
  · have ef : f = x := by show (if _ then _ else _) = _; rw [ite_eq_right hr]
    rw [ef]
    have hD : Del = [] := by
      have : reduced = 0 := by simpa using hr
      rw [hred] at this; exact List.eq_nil_of_length_eq_zero this
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx.words, fun l => ?_⟩
    split
    · rename_i hl; subst hl
      symm; apply List.filter_eq_self.mpr
      intro e he
      have h0 := hx.illSrc; rw [hD, List.length_nil] at h0
      simp only [bne_iff_ne, ne_eq]
      intro e'; subst e'
      have := List.count_pos_iff.mpr he; rw [h0] at this; exact absurd this (Nat.lt_irrefl 0)
    · rfl

/-- The state at the end of the loop over the watches of `src`, after the compaction of the watches
  of `src`: the search invariants hold, and it continues `S`. -/
theorem tFinal_spec {Φ : (Nat → Bool) → Prop} {S f : Solver} {src : Lit} {Del : List Lit} (hS : SearchInv Φ S)
    (hST : S.trailL = []) (hSp : S.propagate = 0) (hl0 : S.level = 0)
    (hs : stripTR f = stripTR S) (hv : ∀ j, f.asg.values.get! j = S.asg.values.get! j)
    (hvs : f.asg.values.size = S.asg.values.size) (ht : f.trailL = []) (hl : f.level = 0) (hp : f.propagate = 0)
    (hact : actF f.flags = actF S.flags) (hfx : fxS f.flags = fxS S.flags) (hwsz : f.watches.size = S.watches.size)
    (hwords : ∀ l, WordsOK (f.watchesOf l).data.toList)
    (hlarge : ∀ l, (f.entries l).filter (fun e => !isBinE e) = (S.entries l).filter (fun e => !isBinE e))
    (hcnt : ∀ l y, y ≠ ILLEGAL_LIT → (f.entries l).count (.bin y) + (if l = src then Del.count y else 0) +
      (if y = src then Del.count l else 0) = (S.entries l).count (.bin y))
    (hill : ∀ l, (f.entries l).count (.bin ILLEGAL_LIT) = 0)
    (hsem : ∀ τ : Lit → Bool, (∀ y, τ (NOT y) = !τ y) →
      (∀ a b, WEntry.bin b ∈ f.entries a → τ a = true ∨ τ b = true) →
      (∀ l, S.RootTrue l → τ l = true) → ∀ a b, S.BinWatched a b → τ a = true ∨ τ b = true) :
    SearchInv Φ f ∧ Cont Φ S Φ f := by
  have hW := hS.inv.ws
  have hV : f.asg.values = S.asg.values := ByteArray.ext_get! _ _ hvs hv
  have e := eq_of_stripTR hs hV (by rw [hl, hl0]) (by rw [hp, hSp])
  -- the counters and flags
  have hF : SFr (scratchTR S f) S :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, hact, hfx, DecStep.of_eq rfl rfl rfl, rfl, rfl⟩
  have hS1 := hF.searchInv hS
  -- the trail representation
  have hT' : f.asg.trail.view = (scratchTR S f).asg.trail.view := by show f.trailL = S.trailL; rw [ht, hST]
  obtain ⟨a2, b2⟩ := withLR_searchInv (s := scratchTR S f) (L := S.asg.aLevel) (R := S.asg.aReason) (B := S.asg.aBits)
    hT' hS1.inv.core (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hS1 rfl rfl rfl
    (fun i b hb => by have := hS.clean i b hb; unfold abit abits at this; exact this)
  generalize hS2 : withLR (scratchTR S f) f.asg.trail S.asg.aLevel S.asg.aReason S.asg.aBits = S2 at a2 b2 e
  have eS2 : ∀ l, S2.entries l = S.entries l := fun l => by rw [← hS2]; rfl
  have eF : ∀ l, ({ S2 with watches := f.watches } : Solver).entries l = f.entries l := fun l => by
    rw [e]
  -- binary watches of `f` are watches of `S`
  have hbS : ∀ a b, WEntry.bin b ∈ f.entries a → S.BinWatched a b := by
    intro a b hm
    have hbI : b ≠ ILLEGAL_LIT := fun h' => by
      have := hill a; rw [List.count_eq_zero] at this; exact this (h' ▸ hm)
    have h1 := hcnt a b hbI
    have h2 := List.count_pos_iff.mpr hm
    show WEntry.bin b ∈ S.entries a
    exact List.count_pos_iff.mp (by omega)
  have hWf : ({ S2 with watches := f.watches } : Solver).WatchStruct := by
    refine WatchStruct.of_watches (s := S2) a2.inv.ws (fun l => ?_) ?_ (fun l => ?_) (fun a b hm => ?_) (fun a b => ?_)
    · exact hwords l
    · rw [hwsz, ← hS2]
    · rw [eS2]; exact hlarge l
    · show WEntry.bin b ∈ S2.entries a; rw [eS2]; exact hbS a b hm
    · show (f.entries a).count _ = (f.entries b).count _
      by_cases ha : a = ILLEGAL_LIT <;> by_cases hb : b = ILLEGAL_LIT
      · subst ha; subst hb; rfl
      · subst ha
        rw [hill b]
        apply List.count_eq_zero.mpr
        intro hm; exact illegal_not_valid hW.varsBound (hW.bin _ _ (hbS _ _ hm)).2.1
      · subst hb
        rw [hill a]; symm
        apply List.count_eq_zero.mpr
        intro hm; exact illegal_not_valid hW.varsBound (hW.bin _ _ (hbS _ _ hm)).2.1
      · have h1 := hcnt a b hb
        have h2 := hcnt b a ha
        have h3 := hW.binCnt a b
        by_cases e1 : a = src <;> by_cases e2 : b = src
        · subst e1; subst e2; rfl
        · rw [ite_eq_left e1, ite_eq_right e2] at h1; rw [ite_eq_right e2, ite_eq_left e1] at h2; omega
        · rw [ite_eq_right e1, ite_eq_left e2] at h1; rw [ite_eq_left e2, ite_eq_right e1] at h2; omega
        · rw [ite_eq_right e1, ite_eq_right e2] at h1; rw [ite_eq_right e2, ite_eq_right e1] at h2; omega
  have hdb : ∀ c, ({ S2 with watches := f.watches } : Solver).InDB c → S2.InDB c := by
    intro c hc
    rcases hc with ⟨r, h1, h2⟩ | ⟨a, b, h1, h2⟩
    · exact Or.inl ⟨r, h1, h2⟩
    · refine Or.inr ⟨a, b, ?_, h2⟩
      show WEntry.bin b ∈ S2.entries a; rw [eS2]; exact hbS a b (by rw [← eF]; exact h1)
  have hSf := SearchInv.of_watches f.watches a2 hWf hdb
  rw [← e] at hSf
  refine ⟨hSf, ⟨id, CovRel.of_tau (fun τ hτ => ?_) (by have := congrArg Solver.importLit hs; exact this)
    (by have := congrArg Solver.importBits hs; exact this) (by have := congrArg Solver.extend hs; exact this)⟩⟩
  have hRT : ∀ l, S.RootTrue l → f.RootTrue l := fun l ⟨h1, h2⟩ => by
    refine ⟨by unfold IsTrue at h1 ⊢; rw [hv]; exact h1, ?_⟩
    have : f.asg.aLevel = S.asg.aLevel := by
      have := congrArg (fun x : Solver => x.asg.aLevel) hs; exact this
    unfold lvl at h2 ⊢; rw [this]; exact h2
  refine ⟨hτ.neg, fun d hd => ?_, fun l hl' => hτ.roots l (hRT l hl')⟩
  rcases hd with ⟨r, h1, h2, h3⟩ | ⟨a, b, h1, h2⟩
  · have ea : f.arena = S.arena := by have := congrArg Solver.arena hs; exact this
    exact hτ.irr d (Or.inl ⟨r, by unfold LiveRef refsL at h1 ⊢; rw [ea]; exact h1, by rw [ea]; exact h2,
      by rw [h3]; unfold clauseL; rw [ea]⟩)
  · subst h2
    have := hsem τ hτ.neg (fun a' b' hm => by
      obtain ⟨z, hz, hzv⟩ := hτ.irr [a', b'] (Or.inr ⟨a', b', hm, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl hzv
      · exact Or.inr hzv) (fun l hl' => hτ.roots l (hRT l hl')) a b h1
    rcases this with h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩

/-! ### `transitive_reduce` -/

theorem transitiveReduceTicks_sfr (s : Solver) (src : Lit) : SFr (s.transitiveReduceTicks src) s := by
  unfold transitiveReduceTicks; sf_rfl

/-- `transitive_reduce` of an unassigned active literal keeps the state at the start of a round. -/
theorem transitiveReduce_spec {Φ : (Nat → Bool) → Prop} {s0 s : Solver} (hR : RStart Φ s0 s) {src : Lit}
    (hvs : s.ValidLit src) (hus : ¬ s.IsTrue src ∧ ¬ s.IsFalse src) (hnv : nvF s.flags s.asg (IDX src).toNat = false)
    (limit : UInt64) :
    ((s.transitiveReduce src limit).1.inconsistent = true → (¬ ∃ β, Φ β) ∧ (s.transitiveReduce src limit).1.level = 0) ∧
    ((s.transitiveReduce src limit).1.inconsistent = false → RStart Φ s0 (s.transitiveReduce src limit).1) ∧
    (s.transitiveReduce src limit).1.vars = s.vars ∧
    NSame s.flags s.asg (s.transitiveReduce src limit).1.flags (s.transitiveReduce src limit).1.asg s.vars.toNat := by
  have hF := transitiveReduceTicks_sfr s src
  have hRS : RStart Φ s0 (s.transitiveReduceTicks src) := hR.of_sfr hF
  unfold transitiveReduce
  dsimp only
  generalize s.transitiveReduceTicks src = S at hF hRS
  have hS := hRS.inv
  have hW := hS.inv.ws
  have hST := trail_nil_of_unflushed hS.inv hRS.level hRS.unfl
  have hSp : S.propagate = 0 := by rw [hRS.prop, hST]; rfl
  have hvS : S.ValidLit src := by unfold ValidLit at *; rw [hF.same.vars]; exact hvs
  have husS : ¬ S.IsTrue src ∧ ¬ S.IsFalse src := by unfold IsTrue IsFalse at *; rw [hF.same.asg]; exact hus
  have hNs : NSame s.flags s.asg S.flags S.asg s.vars.toNat := fun v _ => by unfold nvF asgF; rw [hF.act, hF.same.asg]
  obtain ⟨pi', Del, hL, hred, hfail⟩ := tSrcLoop_spec hS hRS.level hvS husS limit ((S.watchesOf src).size + 1) 0 0 []
    S (by omega) (TL.init hS hST hSp hRS.level src) rfl
  generalize transitiveSrcLoop src limit (S.watchesOf src).size 0 0 S = r at hL hred hfail
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := tCompact_entries hW hL hvS r.reduced hred
  generalize (if (r.reduced != 0) = true then r.s.modifyWatches src dropIllegalWatches else r.s) = f at c1 c2 c3 c4 c5 c6 c7 c8
  -- the entries of `f`
  have hfc : ∀ l y, y ≠ ILLEGAL_LIT → (f.entries l).count (.bin y) = (r.s.entries l).count (.bin y) := by
    intro l y hy; rw [c8]; split
    · rename_i hl; subst hl; exact List.count_filter (by simpa using hy)
    · rfl
  have hfi : ∀ l, (f.entries l).count (.bin ILLEGAL_LIT) = 0 := by
    intro l; rw [c8]; split
    · exact List.count_eq_zero.mpr (fun h => by simp at h)
    · rename_i hl; exact hL.ill l hl
  obtain ⟨hSf, hCf⟩ := tFinal_spec (Del := Del) (src := src) hS hST hSp hRS.level (by rw [c1]; exact hL.strip)
    (fun j => by rw [c2]; exact hL.vals j) (by rw [c2]; exact hL.vsize) (by unfold trailL; rw [c2]; exact hL.trail)
    (by rw [c3]; exact hL.level) (by rw [c4]; exact hL.prop) (by rw [c5]; exact hL.act) (by rw [c5]; exact hL.fx)
    (by rw [c6]; exact hL.wsize) c7
    (fun l => by
      rw [← hL.large l, c8]; split
      · rename_i hl; subst hl
        rw [List.filter_filter]; congr 1; funext e; cases e <;> simp [isBinE]
      · rfl)
    (fun l y hy => by rw [hfc l y hy]; exact hL.cnt l y hy) hfi
    (fun τ hneg hτ hroot => hL.sem τ hneg (fun a b hab hb => hτ a b (by
      apply List.count_pos_iff.mp; rw [hfc a b hb]; exact List.count_pos_iff.mpr hab)) hroot)
  -- facts on `f`
  have hfv : f.vars = s.vars := by
    have := congrArg Solver.vars c1; have h2 := congrArg Solver.vars hL.strip
    rw [← hF.same.vars]; exact this.trans h2
  have hfinc : f.inconsistent = false := by
    have := congrArg Solver.inconsistent c1; have h2 := congrArg Solver.inconsistent hL.strip
    exact (this.trans h2).trans hRS.inc
  have hfT : ∀ l, f.IsTrue l ↔ S.IsTrue l := fun l => by unfold IsTrue; rw [c2, hL.vals]
  have hfF : ∀ l, f.IsFalse l ↔ S.IsFalse l := fun l => by unfold IsFalse; rw [c2, hL.vals]
  have hNf : NSame S.flags S.asg f.flags f.asg S.vars.toNat := fun v _ => by
    unfold nvF asgF; rw [c5, hL.act, c2, hL.vals]
  have hfl : f.level = 0 := by rw [c3]; exact hL.level
  have hfp : f.propagate = f.trailL.length := by unfold trailL; rw [c4, c2, hL.prop]; have := hL.trail; unfold trailL at this; rw [this]; rfl
  have hfu : f.asg.unflushed = 0 := by
    rw [c2]; have := congrArg (fun x : Solver => x.asg.unflushed) hL.strip; exact this.trans hRS.unfl
  have hRf : RStart Φ s0 f := ⟨hfinc, hSf, hRS.cont.trans hCf, hfl, hfp, hfu⟩
  have hNsf : NSame s.flags s.asg f.flags f.asg s.vars.toNat := fun v hv => by
    rw [hNf v (by rw [hF.same.vars]; exact hv), hNs v hv]
  split
  · -- a failed literal: `src` is a unit
    rename_i hfl'
    have himp := hfail hfl'
    have hvf : f.ValidLit src := by unfold ValidLit; rw [hfv]; exact hvs
    have huf : ¬ f.IsTrue src ∧ ¬ f.IsFalse src := ⟨fun e => husS.1 ((hfT src).mp e), fun e => husS.2 ((hfF src).mp e)⟩
    have hnvf : nvF f.flags f.asg (IDX src).toNat = false := by rw [hNsf _ hvs]; exact hnv
    obtain ⟨u1, u2⟩ := learnedUnit_spec hSf hvf huf hnvf himp
    obtain ⟨f1, f2, _, f4⟩ := learnedUnit_frame (s := f) src
    have hNu : NSame f.flags f.asg (f.learnedUnit src).flags (f.learnedUnit src).asg f.vars.toNat :=
      (actF_solverAssign hSf.act.core hSf.inv.core hvf huf hnvf f.probing 0 false UNIT_REASON).2
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := probingProp_root u1 (by rw [f1, hfl])
    dsimp only
    generalize (f.learnedUnit src).probingPropagate none true = P at p1 p2 p3 p4 p5 p6
    obtain ⟨z, c⟩ := P
    dsimp only at p1 p2 p3 p4 p5 p6 ⊢
    have hzv : z.vars = s.vars := by rw [p3, f2, hfv]
    have hNz : NSame s.flags s.asg z.flags z.asg s.vars.toNat := fun v hv => by
      have hv' : v < f.vars.toNat := by rw [hfv]; exact hv
      rw [p4 v (by rw [f2]; exact hv'), hNu v hv', hNsf v hv]
    cases c with
    | none =>
      obtain ⟨g1, g2, g3, g4⟩ := p5 rfl
      refine ⟨fun e => by rw [g4, f4, hfinc] at e; simp at e, fun _ => ⟨by rw [g4, f4, hfinc], g1,
        hRf.cont.trans ((u2.trans p1).cont g1.inv.core), p2, g2, g3⟩, hzv, hNz⟩
    | some c =>
      obtain ⟨i1, i2⟩ := p6 (by simp)
      exact ⟨fun _ => ⟨i2, p2⟩, fun e => by rw [i1] at e; simp at e, hzv, hNz⟩
  · exact ⟨fun e => by rw [hfinc] at e; simp at e, fun _ => hRf, hfv, hNsf⟩

/-! ### The probing loop and the entry -/

theorem IDX_sign (idx : UInt32) (sign : Nat) (hs : sign < 2) (hi : idx.toNat < 2 ^ 30) :
    IDX (2 * idx + UInt32.ofNat sign) = idx := by
  apply UInt32.toNat_inj.mp
  rw [IDX_toNat]
  have h1 : (2 * idx + UInt32.ofNat sign).toNat = 2 * idx.toNat + sign := by
    rw [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat_of_lt' (by show sign < 4294967296; omega)]
    simp; omega
  rw [h1]; omega

theorem trMask (w : UInt32) {m : UInt32} (hm : m = VarFlags.active ∨ m = VarFlags.fixed ∨ m = VarFlags.eliminated) :
    ((w &&& ~~~VarFlags.transitive) &&& m) = (w &&& m) := by
  rcases hm with rfl | rfl | rfl <;>
    simp only [VarFlags.transitive, VarFlags.active, VarFlags.fixed, VarFlags.eliminated] <;> bv_k

theorem sfr_setTr (s : Solver) (idx : UInt32) : SFr (s.setVarFlag idx VarFlags.transitive false) s := by
  have hact : actF (s.setVarFlag idx VarFlags.transitive false).flags = actF s.flags := by
    funext v
    unfold actF
    simp only [setVarFlag, varFlags, Bool.false_eq_true, ite_false]
    rw [U32Vec.get!_set!]
    split
    · rename_i h; rw [h.1, trMask _ (Or.inl rfl)]
    · rfl
  have hfx : fxS (s.setVarFlag idx VarFlags.transitive false).flags = fxS s.flags := by
    unfold fxS fxK fixF elimF
    simp only [setVarFlag, varFlags, Bool.false_eq_true, ite_false, U32Vec.size_set!, Prod.mk.injEq, and_true]
    funext v
    rw [U32Vec.get!_set!]
    split
    · rename_i h; rw [h.1, trMask _ (Or.inr (Or.inl rfl)), trMask _ (Or.inr (Or.inr rfl))]
    · rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, hact, hfx, DecStep.of_eq rfl rfl rfl, rfl, rfl⟩

/-- Both signs of an active variable. -/
theorem transitiveSign_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} (limit : UInt64) (idx : UInt32) :
    ∀ (m sign : Nat) (s : Solver), 2 - sign < m → RStart Φ s0 s → idx.toNat < s.vars.toNat →
      nvF s.flags s.asg idx.toNat = false →
      ((transitiveProbeLoop.transitiveSign limit idx sign s).1.inconsistent = true → (¬ ∃ β, Φ β) ∧
        (transitiveProbeLoop.transitiveSign limit idx sign s).1.level = 0) ∧
      ((transitiveProbeLoop.transitiveSign limit idx sign s).1.inconsistent = false →
        RStart Φ s0 (transitiveProbeLoop.transitiveSign limit idx sign s).1) ∧
      ((transitiveProbeLoop.transitiveSign limit idx sign s).2 = false →
        (transitiveProbeLoop.transitiveSign limit idx sign s).1.inconsistent = false) := by
  intro m
  induction m with
  | zero => intro sign s h; omega
  | succ m ih =>
  intro sign s hm hR hi hn
  rw [transitiveProbeLoop.transitiveSign]
  split
  · rename_i hs
    dsimp only
    split
    · exact ih (sign + 1) s (by omega) hR hi hn
    rename_i hv
    have hsm := hR.inv.inv.ws.varsBound
    have hidx : IDX (2 * idx + UInt32.ofNat sign) = idx := IDX_sign idx sign hs (by omega)
    have hval : s.ValidLit (2 * idx + UInt32.ofNat sign) := by unfold ValidLit; rw [hidx]; exact hi
    have hun := unas_of_value (x := s) (l := 2 * idx + UInt32.ofNat sign) (by simpa using hv)
    obtain ⟨r1, r2, r3, r4⟩ := transitiveReduce_spec hR hval hun (by rw [hidx]; exact hn) limit
    generalize s.transitiveReduce (2 * idx + UInt32.ofNat sign) limit = P at r1 r2 r3 r4
    obtain ⟨s', _⟩ := P
    dsimp only at r1 r2 r3 r4 ⊢
    split
    · rename_i hstop
      refine ⟨r1, r2, fun h => by simp at h⟩
    · rename_i hstop
      have hinc : s'.inconsistent = false := by
        cases e : s'.inconsistent
        · rfl
        · rw [e] at hstop; simp at hstop
      exact ih (sign + 1) s' (by omega) (r2 hinc) (by rw [r3]; exact hi) (by rw [r4 _ hi]; exact hn)
  · exact ⟨fun e => by rw [hR.inc] at e; simp at e, fun _ => hR, fun _ => hR.inc⟩

/-- The probing loop of the transitive reduction. -/
theorem transitiveProbeLoop_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} (limit : UInt64) :
    ∀ (m : Nat) (probes : Array UInt32) (s : Solver), probes.size < m → RStart Φ s0 s →
      ((transitiveProbeLoop limit probes s).1.inconsistent = true → (¬ ∃ β, Φ β) ∧
        (transitiveProbeLoop limit probes s).1.level = 0) ∧
      ((transitiveProbeLoop limit probes s).1.inconsistent = false → RStart Φ s0 (transitiveProbeLoop limit probes s).1) := by
  intro m
  induction m with
  | zero => intro probes s h; omega
  | succ m ih =>
  intro probes s hm hR
  rw [transitiveProbeLoop]
  split
  · exact ⟨fun e => by rw [hR.inc] at e; simp at e, fun _ => hR⟩
  rename_i hp
  dsimp only
  have hR1 := hR.of_sfr (sfr_setTr s probes.back!)
  have hsz : probes.pop.size < m := by simp [Array.size_pop]; omega
  split
  · exact ih _ _ hsz hR1
  rename_i ha
  have hact : actF (s.setVarFlag probes.back! VarFlags.transitive false).flags probes.back!.toNat = true := by
    simpa [isActive, varFlags, actF] using ha
  have hi : probes.back!.toNat < (s.setVarFlag probes.back! VarFlags.transitive false).vars.toNat :=
    hR1.inv.act.core.bound _ hact
  have hn : nvF (s.setVarFlag probes.back! VarFlags.transitive false).flags
      (s.setVarFlag probes.back! VarFlags.transitive false).asg probes.back!.toNat = false := by
    unfold nvF; rw [hact]; rfl
  obtain ⟨q1, q2, q3⟩ := transitiveSign_spec (s0 := s0) limit probes.back! 3 0 _ (by omega) hR1 hi hn
  generalize transitiveProbeLoop.transitiveSign limit probes.back! 0 (s.setVarFlag probes.back! VarFlags.transitive false) = P
    at q1 q2 q3
  obtain ⟨s', stop⟩ := P
  dsimp only at q1 q2 q3 ⊢
  split
  · exact ⟨q1, q2⟩
  · rename_i hst
    exact ih _ _ hsz (q2 (q3 (by simpa using hst)))

theorem setTr_loop_sfr (L : List UInt32) : ∀ s : Solver,
    SFr (L.foldl (fun s idx => s.setVarFlag idx VarFlags.transitive false) s) s := by
  induction L with
  | nil => intro s; exact SFr.refl s
  | cons i L ih => intro s; exact (ih _).trans (sfr_setTr s i)

/-- `kissat_transitive_reduction` keeps the probing invariant. -/
theorem transitive_ok' {Φ : (Nat → Bool) → Prop} (s0 : Solver) : PStepOK Φ s0 transitiveReduction := by
  intro t _ h
  unfold transitiveReduction
  split
  · exact Or.inr h
  split
  · exact Or.inr h
  split
  · exact Or.inr h
  rename_i hinc _ _
  have hinc' : t.inconsistent = false := by simpa using hinc
  obtain ⟨a, b, c, d, e⟩ := h.2 hinc'
  have hR : RStart Φ s0 t := ⟨hinc', a, b, c, d, e⟩
  obtain ⟨hR1, _⟩ := prioritize_rstart hR
  generalize t.prioritizeBinaries = t1 at hR1
  dsimp only
  generalize t1.effortLimit t1.stats.transitive_ticks t1.options.transitiveeffort = limit
  have hR2 : RStart Φ s0 t1 := hR1
  generalize t1 = t2 at hR2 ⊢
  obtain ⟨p1, p2⟩ := transitiveProbeLoop_spec (s0 := s0) limit (t2.scheduleTransitive.size + 1)
    t2.scheduleTransitive t2 (by omega) hR2
  generalize transitiveProbeLoop limit t2.scheduleTransitive t2 = P at p1 p2
  obtain ⟨t3, probes⟩ := P
  dsimp only at p1 p2 ⊢
  have hP3 : PGood Φ s0 t3 := ⟨p1, fun e => by obtain ⟨g1, g2, g3, g4, g5, g6⟩ := p2 e; exact ⟨g2, g3, g4, g5, g6⟩⟩
  split
  · exact Or.inr hP3
  · right
    simp only [Id.run]
    rw [← Array.forIn_toList]
    have key : ∀ (L : List UInt32) (u : Solver), PGood Φ s0 u →
        PGood Φ s0 (forIn (m := Id) L u (fun idx r => ForInStep.yield (r.setVarFlag idx VarFlags.transitive false))) := by
      intro L
      induction L with
      | nil => intro u hu; exact hu
      | cons i L ih => intro u hu; rw [List.forIn_cons]; exact ih _ (hu.of_sfr (sfr_setTr u i))
    exact key _ _ hP3

end Solver
end LeanKissat
