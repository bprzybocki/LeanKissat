import LeanKissat.Proofs.VivifyNW

/-!
# `kissat_flush_large_watches`

Flushing the large watches keeps the binary watches without duplicates (`dd`, using the marks) and
deletes the binary clauses with an assigned literal (root-satisfied at a propagated root).
`flush_nw`: from a probing state the result is a round state without large watches (`NW`).
-/

namespace LeanKissat
namespace Solver
open Arena

/-! ### `kissat_flush_large_watches` on one watch list -/

/-- The loop body of `flushLargeWatchList`. -/
def flvBody (lit : Lit) (ws : WVec) (_ : Nat) (st : Array UInt32 × Solver × ByteArray × Nat) :
    Id (ForInStep (Array UInt32 × Solver × ByteArray × Nat)) :=
  if st.2.2.2 ≥ ws.size then pure (ForInStep.done (st.1, st.2.1, st.2.2.1, st.2.2.2)) else
  if (!watchIsBinary (ws.get! st.2.2.2)) = true then pure (ForInStep.yield (st.1, st.2.1, st.2.2.1, st.2.2.2 + 2))
  else if (st.2.2.1.get! (watchLit (ws.get! st.2.2.2)).toNat != 0) = true then
    if lit < watchLit (ws.get! st.2.2.2) then
      pure (ForInStep.yield (st.1, st.2.1.deleteBinary lit (watchLit (ws.get! st.2.2.2)), st.2.2.1, st.2.2.2 + 1))
    else pure (ForInStep.yield (st.1, st.2.1, st.2.2.1, st.2.2.2 + 1))
  else pure (ForInStep.yield (st.1.push (ws.get! st.2.2.2), st.2.1,
    st.2.2.1.set! (watchLit (ws.get! st.2.2.2)).toNat 1, st.2.2.2 + 1))

theorem flushLargeWatchList_eq (lit : Lit) (ws : WVec) (s : Solver) (marks : ByteArray) :
    flushLargeWatchList lit ws s marks =
      (⟨(forIn (m := Id) [:ws.size] ((#[] : Array UInt32), s, marks, 0) (flvBody lit ws)).1⟩,
        (forIn (m := Id) [:ws.size] ((#[] : Array UInt32), s, marks, 0) (flvBody lit ws)).2.1,
        forIn (m := Id) (forIn (m := Id) [:ws.size] ((#[] : Array UInt32), s, marks, 0) (flvBody lit ws)).1
          (forIn (m := Id) [:ws.size] ((#[] : Array UInt32), s, marks, 0) (flvBody lit ws)).2.2.1
          (fun w (m : ByteArray) => pure (ForInStep.yield (m.set! (watchLit w).toNat 0)))) := rfl


/-- One binary watch of `flushLargeWatchList`. -/
def flvStep (lit : Lit) (st : Array UInt32 × Solver × ByteArray) (o : Lit) : Array UInt32 × Solver × ByteArray :=
  if st.2.2.get! o.toNat != 0 then (st.1, if lit < o then st.2.1.deleteBinary lit o else st.2.1, st.2.2)
  else (st.1.push (binaryWatch o), st.2.1, st.2.2.set! o.toNat 1)

/-- `flushLargeWatchList` on parsed entries. -/
def flvRun (lit : Lit) : Array UInt32 × Solver × ByteArray → List WEntry → Array UInt32 × Solver × ByteArray
  | st, [] => st
  | st, .large _ _ :: es => flvRun lit st es
  | st, .bin o :: es => flvRun lit (flvStep lit st o) es

theorem flvBody_done (lit : Lit) (ws : WVec) (a : Nat) (st : Array UInt32 × Solver × ByteArray) (p : Nat)
    (hp : p ≥ ws.size) : flvBody lit ws a (st.1, st.2.1, st.2.2, p) = pure (ForInStep.done (st.1, st.2.1, st.2.2, p)) := by
  unfold flvBody; simp [hp]

theorem flvBody_bin (lit : Lit) (ws : WVec) (a : Nat) (st : Array UInt32 × Solver × ByteArray) (p : Nat)
    (hp : ¬ p ≥ ws.size) {o : Lit} (hw : ws.get! p = binaryWatch o) (ho : o.toNat < 2 ^ 31) :
    flvBody lit ws a (st.1, st.2.1, st.2.2, p) =
      pure (ForInStep.yield ((flvStep lit st o).1, (flvStep lit st o).2.1, (flvStep lit st o).2.2, p + 1)) := by
  have hb := binary_is_binary o ho
  have hl := watchLit_binary o ho
  obtain ⟨out, s, marks⟩ := st
  unfold flvBody flvStep
  simp only [hp, ↓reduceIte, hw, hb, hl, Bool.not_true, Bool.false_eq_true]
  by_cases h1 : (marks.get! o.toNat != 0) = true
  · simp only [h1, ↓reduceIte]; split <;> rfl
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]

theorem flvBody_large (lit : Lit) (ws : WVec) (a : Nat) (st : Array UInt32 × Solver × ByteArray) (p : Nat)
    (hp : ¬ p ≥ ws.size) {b : Lit} (hw : ws.get! p = blockingWatch b) (hbw : b.toNat < 2 ^ 31) :
    flvBody lit ws a (st.1, st.2.1, st.2.2, p) = pure (ForInStep.yield (st.1, st.2.1, st.2.2, p + 1 + 1)) := by
  have hb := blocking_not_binary b hbw
  unfold flvBody
  simp only [hp, ↓reduceIte, hw, hb, Bool.not_false]

theorem flv_loop (lit : Lit) (ws : WVec) :
    ∀ (m a : Nat) (R : List WEntry) (st : Array UInt32 × Solver × ByteArray) (p : Nat),
      ws.data.toList.drop p = encodeWatches R → (∀ e ∈ R, e.WF) → ws.size ≤ p + m →
      ((forIn (m := Id) (List.range' a m) (st.1, st.2.1, st.2.2, p) (flvBody lit ws)).1,
        (forIn (m := Id) (List.range' a m) (st.1, st.2.1, st.2.2, p) (flvBody lit ws)).2.1,
        (forIn (m := Id) (List.range' a m) (st.1, st.2.1, st.2.2, p) (flvBody lit ws)).2.2.1) =
        flvRun lit st R := by
  intro m
  induction m with
  | zero =>
    intro a R st p hd _ hle
    have : R = [] := by
      apply encodeWatches_nil; rw [← hd]; apply List.drop_eq_nil_of_le; simpa [WVec.size] using hle
    subst this; rfl
  | succ m ih =>
    intro a R st p hd hwf hle
    rw [List.range'_succ, List.forIn_cons]
    by_cases hp : p ≥ ws.size
    · have hR : R = [] := by
        apply encodeWatches_nil; rw [← hd]; apply List.drop_eq_nil_of_le; simpa [WVec.size] using hp
      subst hR
      rw [flvBody_done lit ws a st p hp]
      rfl
    · have hpl : p < ws.data.toList.length := by simp [WVec.size] at hp; simpa using hp
      cases R with
      | nil =>
        exfalso; have : ws.data.toList.drop p = [] := by simpa [encodeWatches] using hd
        rw [List.drop_eq_nil_iff] at this; omega
      | cons e R =>
        cases e with
        | bin o =>
          have hd' : ws.data.toList.drop p = binaryWatch o :: encodeWatches R := by
            rw [hd]; simp [encodeWatches, WEntry.words]
          obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
          have ho : o.toNat < 2 ^ 31 := hwf _ (List.mem_cons_self ..)
          have hw : ws.get! p = binaryWatch o := by rw [wvec_get!_eq ws p (by simpa using hpl)]; exact h1
          rw [flvBody_bin lit ws a st p hp hw ho]
          exact ih (a + 1) R (flvStep lit st o) (p + 1) h2 (fun e he => hwf e (List.mem_cons_of_mem _ he))
            (by omega)
        | large b r =>
          have hd' : ws.data.toList.drop p = blockingWatch b :: (largeWatch r :: encodeWatches R) := by
            rw [hd]; simp [encodeWatches, WEntry.words]
          obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
          obtain ⟨_, _, h3⟩ := drop_cons_getElem _ _ _ _ h2
          have hbw : b.toNat < 2 ^ 31 := (hwf _ (List.mem_cons_self ..)).1
          have hw : ws.get! p = blockingWatch b := by rw [wvec_get!_eq ws p (by simpa using hpl)]; exact h1
          rw [flvBody_large lit ws a st p hp hw hbw]
          show _ = flvRun lit st R
          exact ih (a + 1) R st (p + 1 + 1) h3 (fun e he => hwf e (List.mem_cons_of_mem _ he)) (by omega)


/-- The other literals of the binary watches kept by `flushLargeWatchList`: the first occurrence of
  each. -/
def dd : List Lit → List WEntry → List Lit
  | K, [] => K
  | K, .large _ _ :: es => dd K es
  | K, .bin o :: es => if o ∈ K then dd K es else dd (K ++ [o]) es

theorem mem_dd : ∀ (R : List WEntry) (K : List Lit) (y : Lit), y ∈ dd K R ↔ y ∈ K ∨ WEntry.bin y ∈ R := by
  intro R
  induction R with
  | nil => intro K y; simp [dd]
  | cons e R ih =>
    intro K y
    cases e with
    | large b r => simp only [dd]; rw [ih]; simp
    | bin o =>
      simp only [dd]
      split
      · rename_i ho; rw [ih]; constructor
        · rintro (h | h); exact Or.inl h; exact Or.inr (List.mem_cons_of_mem _ h)
        · rintro (h | h)
          · exact Or.inl h
          · rcases List.mem_cons.mp h with e | h
            · cases e; exact Or.inl ho
            · exact Or.inr h
      · rw [ih]; simp only [List.mem_append, List.mem_cons, WEntry.bin.injEq, List.not_mem_nil, or_false]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h

theorem nodup_dd : ∀ (R : List WEntry) (K : List Lit), K.Nodup → (dd K R).Nodup := by
  intro R
  induction R with
  | nil => intro K h; exact h
  | cons e R ih =>
    intro K h
    cases e with
    | large b r => exact ih K h
    | bin o =>
      simp only [dd]
      split
      · exact ih K h
      · rename_i ho
        exact ih _ (List.nodup_append.mpr ⟨h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb e => by
          simp at hb; subst hb; subst e; exact ho ha⟩)

/-- The state of `flvRun` after keeping the other literals `K`. -/
structure FLVI (s0 : Solver) (M : Nat) (K : List Lit) (st : Array UInt32 × Solver × ByteArray) : Prop where
  out : st.1.toList = (K.map WEntry.bin).flatMap WEntry.words
  marks : ∀ j, st.2.2.get! j = if ∃ o ∈ K, o.toNat = j then 1 else 0
  msize : st.2.2.size = M
  klt : ∀ o ∈ K, o.toNat < M
  strip : strip st.2.1 = strip s0
  act : actF st.2.1.flags = actF s0.flags
  fx : fxS st.2.1.flags = fxS s0.flags

theorem flvRun_spec (lit : Lit) (s0 : Solver) (M : Nat) : ∀ (R : List WEntry) (K : List Lit)
    (st : Array UInt32 × Solver × ByteArray), FLVI s0 M K st → (∀ o, WEntry.bin o ∈ R → o.toNat < M) →
    FLVI s0 M (dd K R) (flvRun lit st R) := by
  intro R
  induction R with
  | nil => intro K st h _; exact h
  | cons e R ih =>
    intro K st h hR
    cases e with
    | large b r => exact ih K st h (fun o ho => hR o (List.mem_cons_of_mem _ ho))
    | bin o =>
      have hoM : o.toNat < M := hR o (List.mem_cons_self ..)
      have hR' : ∀ o', WEntry.bin o' ∈ R → o'.toNat < M := fun o' ho => hR o' (List.mem_cons_of_mem _ ho)
      have hmo : (st.2.2.get! o.toNat != 0) = true ↔ o ∈ K := by
        rw [h.marks]
        constructor
        · intro hh
          split at hh
          · rename_i hex; obtain ⟨o', ho', e⟩ := hex
            have : o' = o := UInt32.toNat_inj.mp e
            rw [← this]; exact ho'
          · simp at hh
        · intro hk; rw [ite_eq_left ⟨o, hk, rfl⟩]; decide
      show FLVI s0 M (dd K (.bin o :: R)) (flvRun lit (flvStep lit st o) R)
      simp only [dd]
      unfold flvStep
      by_cases hk : o ∈ K
      · rw [ite_eq_left hk, ite_eq_left (hmo.mpr hk)]
        apply ih K _ _ hR'
        refine ⟨h.out, h.marks, h.msize, h.klt, ?_, ?_, ?_⟩
        · show strip (if lit < o then st.2.1.deleteBinary lit o else st.2.1) = _
          split
          · exact (strip_deleteBinary _ _ _).trans h.strip
          · exact h.strip
        · show actF (if lit < o then st.2.1.deleteBinary lit o else st.2.1).flags = _
          split
          · exact (actF_deleteBinary _ _ _).trans h.act
          · exact h.act
        · show fxS (if lit < o then st.2.1.deleteBinary lit o else st.2.1).flags = _
          split
          · exact (fxS_deleteBinary _ _ _).trans h.fx
          · exact h.fx
      · rw [ite_eq_right hk, ite_eq_right (fun e => hk (hmo.mp e))]
        apply ih (K ++ [o]) _ _ hR'
        refine ⟨?_, fun j => ?_, ?_, ?_, h.strip, h.act, h.fx⟩
        · show (st.1.push (binaryWatch o)).toList = _
          rw [Array.toList_push, h.out]; simp [WEntry.words]
        · show (st.2.2.set! o.toNat 1).get! j = _
          by_cases e : o.toNat = j
          · rw [← e, ByteArray.get!_set!_self _ _ _ (by rw [h.msize]; exact hoM), ite_eq_left ⟨o, by simp, rfl⟩]
          · rw [ByteArray.get!_set!_ne _ _ _ _ e, h.marks]
            congr 1
            apply propext
            constructor
            · rintro ⟨o', ho', e'⟩; exact ⟨o', List.mem_append_left _ ho', e'⟩
            · rintro ⟨o', ho', e'⟩
              rcases List.mem_append.mp ho' with ho' | ho'
              · exact ⟨o', ho', e'⟩
              · simp at ho'; subst ho'; exact absurd e' e
        · show (st.2.2.set! o.toNat 1).size = M; rw [ByteArray.size_set!']; exact h.msize
        · intro o' ho'
          rcases List.mem_append.mp ho' with ho' | ho'
          · exact h.klt o' ho'
          · simp at ho'; subst ho'; exact hoM


theorem unmark_words (M : ByteArray) : ∀ (L : List Lit), (∀ o ∈ L, o.toNat < 2 ^ 31) →
    forIn (m := Id) ((L.map WEntry.bin).flatMap WEntry.words) M
      (fun w (m : ByteArray) => pure (ForInStep.yield (m.set! (watchLit w).toNat 0))) =
    forIn (m := Id) L M (fun o (m : ByteArray) => pure (ForInStep.yield (m.set! o.toNat 0))) := by
  intro L
  induction L generalizing M with
  | nil => intro _; rfl
  | cons o L ih =>
    intro h
    simp only [List.map_cons, List.flatMap_cons, WEntry.words, List.singleton_append, List.forIn_cons]
    rw [watchLit_binary o (h o (List.mem_cons_self ..))]
    exact ih _ (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))

/-- `kissat_flush_large_watches` on one watch list: the large watches are dropped and the first
  occurrence of each binary watch is kept; the marks are restored. -/
theorem flushLargeWatchList_spec (lit : Lit) (ws : WVec) (s : Solver) (marks : ByteArray)
    (hw : WordsOK ws.data.toList) (hm : ∀ j, marks.get! j = 0)
    (hsz : ∀ o, WEntry.bin o ∈ parseWatches ws.data.toList → o.toNat < marks.size) :
    parseWatches (flushLargeWatchList lit ws s marks).1.data.toList =
      (dd [] (parseWatches ws.data.toList)).map WEntry.bin ∧
    WordsOK (flushLargeWatchList lit ws s marks).1.data.toList ∧
    strip (flushLargeWatchList lit ws s marks).2.1 = strip s ∧
    actF (flushLargeWatchList lit ws s marks).2.1.flags = actF s.flags ∧
    fxS (flushLargeWatchList lit ws s marks).2.1.flags = fxS s.flags ∧
    (flushLargeWatchList lit ws s marks).2.2.size = marks.size ∧
    (∀ j, (flushLargeWatchList lit ws s marks).2.2.get! j = 0) := by
  rw [flushLargeWatchList_eq]
  have hloop := flv_loop lit ws ws.size 0 (parseWatches ws.data.toList) ((#[] : Array UInt32), s, marks) 0
    (by simp; exact (encode_parse _ hw).symm) (parse_wf _) (by omega)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  generalize forIn (m := Id) (List.range' 0 ws.size) ((#[] : Array UInt32), s, marks, 0) (flvBody lit ws) = r at hloop ⊢
  obtain ⟨out, s', m', p⟩ := r
  simp only at hloop ⊢
  have hI := flvRun_spec lit s marks.size (parseWatches ws.data.toList) [] ((#[] : Array UInt32), s, marks)
    ⟨rfl, fun j => by rw [hm j]; simp, rfl, fun o ho => by simp at ho, rfl, rfl, rfl⟩ hsz
  rw [← hloop] at hI
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
  simp only at i1 i2 i3 i4 i5 i6 i7
  have hwf : ∀ e ∈ (dd [] (parseWatches ws.data.toList)).map WEntry.bin, e.WF := by
    intro e he
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
    have := (mem_dd _ [] o).mp ho
    rcases this with h | h
    · simp at h
    · exact parse_wf _ _ h
  obtain ⟨pe1, pe2⟩ := parse_encode _ hwf
  have hdo : (⟨out⟩ : WVec).data.toList = encodeWatches ((dd [] (parseWatches ws.data.toList)).map WEntry.bin) := by
    show out.toList = _; rw [i1]; rfl
  refine ⟨by rw [hdo, pe1], by rw [hdo]; exact pe2, i5, i6, i7, ?_, ?_⟩
  all_goals rw [← Array.forIn_toList, i1, unmark_words m' _ (fun o ho => by
    have := hwf _ (List.mem_map_of_mem (f := WEntry.bin) ho); exact this)]
  all_goals obtain ⟨r1, r2⟩ := reset_marks (dd [] (parseWatches ws.data.toList)) m' (fun j hj => by
    rw [i2] at hj; split at hj
    · rename_i hex; exact hex
    · simp at hj)
  · rw [r1, i3]
  · exact r2


/-! ### `kissat_flush_large_watches` -/

/-- Invariant of the loop of `flushLargeWatches` before literal `L`. -/
def FLW (s0 : Solver) (L : Nat) (st : Array WVec × ByteArray × Solver) : Prop :=
  st.1.size = s0.watches.size ∧
  (∀ j, j < L → parseWatches (st.1[j]!).data.toList =
    (dd [] (parseWatches (s0.watches[j]!).data.toList)).map WEntry.bin ∧ WordsOK (st.1[j]!).data.toList) ∧
  (∀ j, L ≤ j → st.1[j]! = s0.watches[j]!) ∧ st.2.1 = s0.marks ∧
  strip st.2.2 = strip ({ s0 with watches := #[], marks := .empty } : Solver) ∧
  actF st.2.2.flags = actF s0.flags ∧ fxS st.2.2.flags = fxS s0.flags

/-- The outcome of `flushLargeWatches`. -/
def FLWOut (s0 u : Solver) : Prop :=
  u = { s0 with watches := u.watches, flags := u.flags, stats := u.stats } ∧ u.watches.size = s0.watches.size ∧
  (∀ j, j < 2 * s0.vars.toNat → parseWatches (u.watches[j]!).data.toList =
    (dd [] (parseWatches (s0.watches[j]!).data.toList)).map WEntry.bin ∧ WordsOK (u.watches[j]!).data.toList) ∧
  (∀ j, 2 * s0.vars.toNat ≤ j → u.watches[j]! = s0.watches[j]!) ∧
  actF u.flags = actF s0.flags ∧ fxS u.flags = fxS s0.flags

theorem flushLargeWatches_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} (hs : SInv Φ s0) (hmk : MarksClean s0) :
    FLWOut s0 s0.flushLargeWatches := by
  have hW := hs.ws
  have hvb := hW.varsBound
  unfold flushLargeWatches
  simp only [Id.run]
  refine id_bind_inv (Q := FLW s0 (2 * s0.vars.toNat)) ?_ ?_
  · apply forIn_range_all (FLW s0) _ _ ?_ _ ?_
    rotate_left
    · refine ⟨?_, fun j hj => absurd hj (by omega), fun _ _ => ?_, ?_, ?_, ?_, ?_⟩
      all_goals rfl
    intro l st hl hst
    obtain ⟨wss, marks, s⟩ := st
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hst
    simp only at f1 f2 f3 f4 f5 f6 f7 ⊢
    have hlit : (UInt32.ofNat l).toNat = l := by simp; omega
    have hws : wss[l]! = s0.watches[l]! := f3 l (Nat.le_refl _)
    have hwo : WordsOK (wss[l]!).data.toList := by
      rw [hws]; have := hW.words (UInt32.ofNat l); unfold watchesOf at this; rw [hlit] at this; exact this
    have hsz : ∀ o, WEntry.bin o ∈ parseWatches (wss[l]!).data.toList → o.toNat < marks.size := by
      intro o ho
      have hb : s0.BinWatched (UInt32.ofNat l) o := by
        unfold BinWatched entries watchesOf; rw [hlit, ← hws]; exact ho
      have := validLit_lt (hW.bin _ _ hb).2.2.1
      rw [f4]; have := hmk.2; omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := flushLargeWatchList_spec (UInt32.ofNat l) (wss[l]!) s marks hwo
      (by rw [f4]; exact hmk.1) hsz
    refine ⟨_, rfl, ?_⟩
    generalize hR : flushLargeWatchList (UInt32.ofNat l) (wss[l]!) s marks = R at g1 g2 g3 g4 g5 g6 g7
    obtain ⟨ws', s', m'⟩ := R
    simp only at g1 g2 g3 g4 g5 g6 g7 ⊢
    have hm' : m' = s0.marks := ByteArray.ext_get! _ _ (by rw [g6, f4]) (fun j => by rw [g7, hmk.1])
    refine ⟨by simp [f1], fun j hj => ?_, fun j hj => ?_, hm', g3.trans f5, g4.trans f6, g5.trans f7⟩
    · by_cases e : j = l
      · subst e
        rw [Array.getElem!_set!_self _ _ _ (by simp [f1]; have := hW.watchesSize; omega)]
        rw [g1, hws]; exact ⟨rfl, g2⟩
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm e), Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]
        exact f2 j (by omega)
    · rw [Array.getElem!_set!_ne _ _ _ _ (by omega), Array.getElem!_set!_ne _ _ _ _ (by omega)]
      exact f3 j (by omega)
  · intro st hst
    obtain ⟨wss, marks, s⟩ := st
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hst
    simp only at f1 f2 f3 f4 f5 f6 f7 ⊢
    subst f4
    refine ⟨?_, f1, f2, f3, f6, f7⟩
    have := congrArg (fun x : Solver => ({ x with watches := wss, marks := s0.marks, flags := s.flags, stats := s.stats } : Solver)) f5
    exact this


theorem count_nodup_lit : ∀ (L : List Lit), L.Nodup → ∀ y, L.count y = if y ∈ L then 1 else 0 := by
  intro L
  induction L with
  | nil => intro _ y; simp
  | cons x L ih =>
    intro h y
    obtain ⟨hx, hL⟩ := List.nodup_cons.mp h
    rw [List.count_cons, ih hL y]
    by_cases e : x = y
    · subst e; simp [hx]
    · have : (x == y) = false := by simpa using e
      simp only [this, List.mem_cons]
      by_cases hy : y ∈ L
      · simp [hy]
      · simp [hy, Ne.symm e]

theorem count_map_bin : ∀ (L : List Lit) (y : Lit), (L.map WEntry.bin).count (.bin y) = L.count y := by
  intro L y
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    by_cases e : x = y
    · subst e; simp
    · have h1 : (WEntry.bin x == WEntry.bin y) = false := by simpa using e
      have h2 : (x == y) = false := by simpa using e
      rw [h1, h2]

theorem count_bin_dd (R : List WEntry) (y : Lit) :
    ((dd [] R).map WEntry.bin).count (.bin y) = if WEntry.bin y ∈ R then 1 else 0 := by
  have hnd := nodup_dd R [] List.nodup_nil
  rw [count_map_bin, count_nodup_lit _ hnd]
  by_cases hm : WEntry.bin y ∈ R
  · rw [ite_eq_left ((mem_dd R [] y).mpr (Or.inr hm)), ite_eq_left hm]
  · rw [ite_eq_right (fun h => by rcases (mem_dd R [] y).mp h with h | h; simp at h; exact hm h), ite_eq_right hm]

/-- Flushing the large watches of a probing state gives a round state without large watches. -/
theorem flush_nw {Φ : (Nat → Bool) → Prop} {S t : Solver} (hP : PGood Φ S t) (hc : t.inconsistent = false) :
    NW Φ S t.flushLargeWatches ∧ t.flushLargeWatches.refsL = t.refsL ∧
    t.flushLargeWatches.notPorted = t.notPorted := by
  obtain ⟨hS, hcont, hl0, hp, hu⟩ := hP.2 hc
  have hs := hS.inv
  have hW := hs.ws
  have ht := trail_empty_root hs hu hl0
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := flushLargeWatches_spec hs hS.marks
  generalize t.flushLargeWatches = u at e0 e1 e2 e3 e4 e5
  rw [e0] at e1 e2 e3 e4 e5 ⊢
  generalize u.watches = W at e1 e2 e3 e4 e5 ⊢
  generalize u.flags = F at e4 e5 ⊢
  -- the entries
  have hent : ∀ l : Lit, ({ t with watches := W, flags := F, stats := u.stats } : Solver).entries l =
      if l.toNat < 2 * t.vars.toNat then (dd [] (t.entries l)).map WEntry.bin else t.entries l := by
    intro l
    unfold entries watchesOf
    split
    · rename_i hl; exact (e2 _ hl).1
    · rename_i hl; show parseWatches (W[l.toNat]!).data.toList = _; rw [e3 _ (by omega)]
  have hlow : ∀ l : Lit, t.ValidLit l → l.toNat < 2 * t.vars.toNat := fun l h => validLit_lt h
  have hbinI : ∀ a b, ({ t with watches := W, flags := F, stats := u.stats } : Solver).BinWatched a b ↔
      t.BinWatched a b := by
    intro a b
    unfold BinWatched
    rw [hent]
    split
    · rw [List.mem_map]
      constructor
      · rintro ⟨o, ho, e⟩; rw [← WEntry.bin.inj e]; rcases (mem_dd _ [] o).mp ho with h | h; simp at h; exact h
      · intro h; exact ⟨b, (mem_dd _ [] b).mpr (Or.inr h), rfl⟩
    · exact Iff.rfl
  have hcnt : ∀ a b, (({ t with watches := W, flags := F, stats := u.stats } : Solver).entries a).count (.bin b) =
      if WEntry.bin b ∈ t.entries a then 1 else 0 := by
    intro a b
    rw [hent]
    split
    · exact count_bin_dd _ _
    · rename_i ha
      have : ¬ WEntry.bin b ∈ t.entries a := fun h => ha (hlow a (hW.bin a b h).2.1)
      rw [ite_eq_right this]
      exact List.count_eq_zero.mpr this
  have hInDB : ∀ c, ({ t with watches := W, flags := F, stats := u.stats } : Solver).InDB c → t.InDB c := by
    intro c hc'
    rcases (inDB_iff _ _).mp hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact (inDB_iff _ _).mpr (Or.inl ⟨r, hr, rfl⟩)
    · exact (inDB_iff _ _).mpr (Or.inr ⟨a, b, (hbinI a b).mp hab, rfl⟩)
  refine ⟨⟨core_congr (t := ({ t with watches := W, flags := F, stats := u.stats } : Solver)) (v := t) rfl rfl hs.core,
    levelOK_congr (t := ({ t with watches := W, flags := F, stats := u.stats } : Solver)) (s := t) rfl rfl rfl rfl hs.levelOK,
    hs.layout, hs.roots, hs.rsizes, fun c hc' => hs.db c (hInDB c hc'), hl0, ht, by rw [hp, ht]; rfl, hu,
    fun l => ?_, fun l b r hm => ?_, fun a b hab => ?_, hW.delayed, by show 2 * t.vars.toNat ≤ W.size; rw [e1]; exact hW.watchesSize,
    hW.varsBound, fun a b => by
      rw [hcnt, hcnt]
      by_cases h : WEntry.bin b ∈ t.entries a
      · rw [ite_eq_left h, ite_eq_left (show WEntry.bin a ∈ t.entries b from (hW.bin a b h).1)]
      · rw [ite_eq_right h, ite_eq_right (show ¬ WEntry.bin a ∈ t.entries b from fun h' => h (hW.bin b a h').1)],
    fun r hr => ?_, fun r hr => ?_, fun a b hab hfb => ?_, hS.clean, hS.clauseEmpty, hc, hS.watching, hS.imp,
    hS.marks, hS.ll, ?_, hcont.trans ?_, fun l hl => by
      rw [hent, ite_eq_right (show ¬ l.toNat < 2 * t.vars.toNat by simp only at hl; omega)]
      exact hW.high l hl,
    hS.x.of_new (t := ({ t with watches := W, flags := F, stats := u.stats } : Solver)) rfl (LiveSub.of_arena rfl)
      (fun x hx => hx) (fun c hc => Or.inl (hInDB c hc))⟩, rfl, rfl⟩
  · show WordsOK (W[l.toNat]!).data.toList
    by_cases hl : l.toNat < 2 * t.vars.toNat
    · exact (e2 _ hl).2
    · rw [e3 _ (by omega)]; exact hW.words l
  · rw [hent] at hm
    split at hm
    · obtain ⟨o, _, e⟩ := List.mem_map.mp hm; cases e
    · rename_i hl
      obtain ⟨k1, k2⟩ := hW.refOK l b r hm
      refine ⟨k1, ?_⟩
      cases hg : t.arena.garbage r
      · exfalso
        obtain ⟨hl01, _⟩ := k2 hg
        obtain ⟨h3, _, _, _, _, _, hv⟩ := hW.live r ⟨k1, hg⟩
        have : l ∈ t.clauseL r := by
          rcases hl01 with e | e <;> rw [e]
          · exact lit_mem_litsL _ _ _ (by omega)
          · exact lit_mem_litsL _ _ _ (by omega)
        exact hl (hlow l (hv l this))
      · rfl
  · obtain ⟨k1, k2, k3, k4⟩ := hW.bin a b ((hbinI a b).mp hab)
    exact ⟨(hbinI b a).mpr k1, k2, k3, k4⟩
  · obtain ⟨g1, g2, _, _, _, _, g7⟩ := hW.live r hr
    exact ⟨g1, g2, g7⟩
  · obtain ⟨g1, _, _, _, _, _, _⟩ := hW.live r hr
    exact nonFalse_of_invS hs hp (hS.invS _ (Or.inl ⟨r, hr, rfl⟩)) (by show 2 ≤ (t.arena.litsL r).length; rw [length_litsL]; omega)
  · obtain ⟨x, hx, hxt, _⟩ := root_of_binary hS hl0 ht ((hbinI a b).mp hab) hfb
    simp at hx
    rcases hx with rfl | rfl
    · exact hxt
    · exact absurd hfb (fun hf => (hs.core.valCons x).2 ⟨hxt, hf⟩)
  · exact hS.act.of_mem (by rw [e4]) rfl rfl rfl rfl rfl (by rw [e5]) rfl
      (fun c hc' x hx => Or.inl ⟨c, hInDB c hc', hx⟩)
  · refine IMono.cont ⟨IrrMono.mk' (fun d hd => Or.inr ?_) (fun l hl => hl), IMap.of_flg rfl⟩
      (core_congr (t := ({ t with watches := W, flags := F, stats := u.stats } : Solver)) (v := t) rfl rfl hs.core)
    rcases hd with ⟨r, hr, hrr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact ⟨t.clauseL r, Or.inl ⟨r, hr, hrr, rfl⟩, fun x hx => hx⟩
    · exact ⟨[a, b], Or.inr ⟨a, b, (hbinI a b).mpr hab, rfl⟩, fun _ h => h⟩

end Solver
end LeanKissat
