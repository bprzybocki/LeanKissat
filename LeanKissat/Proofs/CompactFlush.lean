import LeanKissat.Proofs.CompactLits

/-!
# The compacting flush of the watch lists (`flush_all_watched_clauses` with `compact = true`)

For `start = 0`: the binary watches are filtered as in the non-compacting flush (plus the check
that the other literal is mapped) and mapped by `mapLiteral`; the watch list is moved to the
mapped literal.
-/

namespace LeanKissat
namespace Solver

/-- A loop over `[:n]` that may stop early: `P j` before index `j`, `Q` at the end. -/
theorem forIn_range_idx_done {β : Type} (P : Nat → β → Prop) (Q : β → Prop) (n : Nat)
    (f : Nat → β → Id (ForInStep β))
    (hf : ∀ j b, j < n → P j b → (∃ c, f j b = ForInStep.yield c ∧ P (j + 1) c) ∨
      (∃ c, f j b = ForInStep.done c ∧ Q c))
    (hn : ∀ b, P n b → Q b) (b : β) (hb : P 0 b) : Q (forIn [:n] b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have key : ∀ (m a : Nat) (b : β), a + m = n → P a b → Q (forIn (List.range' a m) b f) := by
    intro m
    induction m with
    | zero => intro a b h hb; simp only [Nat.add_zero] at h; subst h; exact hn b hb
    | succ m ih =>
      intro a b h hb
      rw [List.range'_succ, List.forIn_cons]
      rcases hf a b (by omega) hb with ⟨c, hc, hP⟩ | ⟨c, hc, hQ⟩
      · rw [hc]; exact ih (a + 1) c (by omega) hP
      · rw [hc]; exact hQ
  exact key _ 0 b (by simp [Std.Legacy.Range.size]) hb

/-- The fixed value of `lit` as computed inline by the compacting flush. -/
theorem litFx_eq (s : Solver) (lit : Lit) :
    (if (s.value lit != 0 && s.level' lit == 0) = true then s.value lit else 0) = s.fixedValue lit := by
  unfold fixedValue
  by_cases h1 : s.value lit = 0
  · simp [h1]
  · by_cases h2 : s.level' lit = 0 <;> simp [h1, h2]

/-- Entries kept by the compacting flush (`start = 0`: no large watch is kept). -/
def keepM (s : Solver) (lf : Value) : WEntry → Bool
  | .bin o => !(vTrue lf || vTrue (s.fixedValue o) || s.mapLiteral o == INVALID_LIT)
  | .large _ _ => false

/-- An entry with its literals renamed. -/
def renE (m : Lit → Lit) : WEntry → WEntry
  | .bin o => .bin (m o)
  | .large b r => .large (m b) r

/-- The words written by the compacting flush of `lit`. -/
def flushedMapWords (s : Solver) (lit : Lit) : List UInt32 :=
  encodeWatches (((s.entries lit).filter (keepM s (s.fixedValue lit))).map (renE s.mapLiteral))

/-- Where the compacting flush puts the kept watches of `lit`. -/
def fdst (s : Solver) (lit : Lit) : Lit :=
  if s.mapLiteral lit == INVALID_LIT then lit else if s.fixedValue lit != 0 then lit
  else if s.mapLiteral lit < lit then s.mapLiteral lit else lit

theorem keepM_congr {s t : Solver} (ha : t.asg = s.asg) (hm : t.mapLiteral = s.mapLiteral) (lf : Value) :
    keepM t lf = keepM s lf := by
  funext e; cases e <;> simp [keepM, fixedValue_congr ha, hm]

/-- The effect of the compacting flush of `lit`. -/
def FLOut (s : Solver) (lit : Lit) (t : Solver) : Prop :=
  stripW t = stripW s ∧ t.watches.size = s.watches.size ∧
  (∀ l, (t.watchesOf l).data.toList =
    if l = fdst s lit then flushedMapWords s lit else if l = lit then [] else (s.watchesOf l).data.toList) ∧
  actF t.flags = actF s.flags ∧ fxS t.flags = fxS s.flags

/-- Equal up to the flags other than `active`, `fixed` and `eliminated`, and the statistics. -/
def SFl (x y : Solver) : Prop := strip x = strip y ∧ actF x.flags = actF y.flags ∧ fxS x.flags = fxS y.flags

theorem watchesOf_modify' (s : Solver) (lit l : Lit) (f : WVec → WVec) (h : lit.toNat < s.watches.size) :
    (s.modifyWatches lit f).watchesOf l = if l = lit then f (s.watchesOf lit) else s.watchesOf l := by
  rw [watchesOf_modify]; by_cases e : l = lit
  · rw [ite_eq_left ⟨e, h⟩, ite_eq_left e]
  · rw [ite_eq_right (fun h' => e h'.1), ite_eq_right e]

theorem flushMap_post (s : Solver) (lit : Lit) (hl : lit.toNat < s.watches.size) (st : Solver × WVec × Nat)
    (h : SFl st.1 (s.modifyWatches lit (fun _ => WVec.empty)) ∧
      st.2.1.data.toList = encodeWatches (((s.entries lit).filter (keepM s (s.fixedValue lit))).map (renE s.mapLiteral))) :
    FLOut s lit (if (s.mapLiteral lit == INVALID_LIT) = true then st.1.modifyWatches lit fun _ => st.2.1
      else if ((if (s.value lit != 0 && s.level' lit == 0) = true then s.value lit else 0) != 0) = true then
        st.1.modifyWatches lit fun _ => st.2.1
      else if s.mapLiteral lit < lit then st.1.modifyWatches (s.mapLiteral lit) fun _ => st.2.1
      else st.1.modifyWatches lit fun _ => st.2.1) := by
  obtain ⟨⟨hs, hfa, hfx⟩, hout⟩ := h
  have hws : st.1.watches = (s.modifyWatches lit (fun _ => WVec.empty)).watches := by
    have := congrArg Solver.watches hs; exact this
  have hsz : st.1.watches.size = s.watches.size := by rw [hws, modifyWatches_size]
  have hwo : ∀ x, st.1.watchesOf x = (s.modifyWatches lit (fun _ => WVec.empty)).watchesOf x := by
    intro x; simp [watchesOf, hws]
  have hst : stripW st.1 = stripW s := by
    have := stripW_of_strip hs
    exact this.trans (show stripW (s.modifyWatches lit (fun _ => WVec.empty)) = stripW s from rfl)
  rw [litFx_eq]
  have key : ∀ d : Lit, (d = lit ∨ d.toNat < lit.toNat) → d = fdst s lit →
      FLOut s lit (st.1.modifyWatches d fun _ => st.2.1) := by
    intro d hd hdf
    have hdl : d.toNat < st.1.watches.size := by
      rw [hsz]; rcases hd with e | e
      · rw [e]; exact hl
      · omega
    refine ⟨(show stripW (st.1.modifyWatches d fun _ => st.2.1) = stripW st.1 from rfl).trans hst,
      by rw [modifyWatches_size, hsz], fun l => ?_, hfa, hfx⟩
    rw [watchesOf_modify' _ _ _ _ hdl, ← hdf]
    by_cases e1 : l = d
    · rw [ite_eq_left e1, ite_eq_left e1, hout]; rfl
    · rw [ite_eq_right e1, ite_eq_right e1, hwo, watchesOf_modify' _ _ _ _ hl]
      by_cases e2 : l = lit
      · rw [ite_eq_left e2, ite_eq_left e2]; rfl
      · rw [ite_eq_right e2, ite_eq_right e2]
  have hf1 : ∀ h : (s.mapLiteral lit == INVALID_LIT) = true, lit = fdst s lit := by
    intro h; unfold fdst; rw [ite_eq_left h]
  split
  · exact key lit (Or.inl rfl) (hf1 (by assumption))
  · rename_i h1
    split
    · rename_i h2; apply key lit (Or.inl rfl); unfold fdst; rw [ite_eq_right h1, ite_eq_left h2]
    · rename_i h2
      split
      · rename_i h3
        apply key _ (Or.inr (by rw [UInt32.lt_iff_toNat_lt] at h3; exact h3))
        unfold fdst; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      · rename_i h3
        apply key lit (Or.inl rfl); unfold fdst; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- The loop of the compacting flush of `lit` (`start = 0`). -/
theorem fwm_loop (s : Solver) (lit : Lit) (ws : WVec) :
    ∀ (R D : List WEntry) (s' : Solver) (out : WVec) (p : Nat),
      SFl s' (s.modifyWatches lit (fun _ => WVec.empty)) →
      ws.data.toList.drop p = encodeWatches R → s.entries lit = D ++ R → (∀ e ∈ R, e.WF) →
      out.data.toList = encodeWatches ((D.filter (keepM s (s.fixedValue lit))).map (renE s.mapLiteral)) →
      SFl (fwmLoop lit (s.fixedValue lit) 0 ws p s' out).1 (s.modifyWatches lit (fun _ => WVec.empty)) ∧
      (fwmLoop lit (s.fixedValue lit) 0 ws p s' out).2.data.toList =
        encodeWatches (((s.entries lit).filter (keepM s (s.fixedValue lit))).map (renE s.mapLiteral)) := by
  intro R
  induction R with
  | nil =>
    intro D s' out p hs hd hED _ hout
    have hp : ¬ p < ws.size := by
      intro hp
      have : ws.data.toList.drop p = [] := by simpa [encodeWatches] using hd
      rw [List.drop_eq_nil_iff, Array.length_toList] at this; simp [WVec.size] at hp; omega
    rw [fwmLoop, dite_eq_right_iff.mpr (fun h => absurd h hp)]
    simp only [List.append_nil] at hED; rw [hED]; exact ⟨hs, hout⟩
  | cons e R ih =>
    intro D s' out p hs hd hED hRwf hout
    have hpl : p < ws.data.toList.length := by
      have : ws.data.toList.drop p ≠ [] := by
        rw [hd]; cases e <;> simp [encodeWatches, WEntry.words]
      rw [Ne, List.drop_eq_nil_iff] at this; omega
    have hp : p < ws.size := by simpa [WVec.size] using hpl
    have hw : ws.get! p = ws.data.toList[p] := wvec_get!_eq ws p hpl
    have hwfe := hRwf e (List.mem_cons_self ..)
    have hRwf' : ∀ e ∈ R, e.WF := fun e he => hRwf e (List.mem_cons_of_mem _ he)
    have hED' : s.entries lit = (D ++ [e]) ++ R := by rw [hED]; simp
    have hasg : s'.asg = s.asg := by have := congrArg Solver.asg hs.1; exact this
    have hmap : s'.mapLiteral = s.mapLiteral := by
      funext x; unfold mapLiteral
      have e1 : s'.exportMap = s.exportMap := by have := congrArg Solver.exportMap hs.1; exact this
      have e2 : s'.importBits = s.importBits := by have := congrArg Solver.importBits hs.1; exact this
      have e3 : s'.importLit = s.importLit := by have := congrArg Solver.importLit hs.1; exact this
      rw [e1, e2, e3]
    rw [fwmLoop, dite_eq_left_iff.mpr (fun h => absurd hp h)]
    cases e with
    | bin o =>
      have hd' : ws.data.toList.drop p = binaryWatch o :: encodeWatches R := by
        rw [hd]; simp [encodeWatches, WEntry.words]
      obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
      have hwo : ws.get! p = binaryWatch o := by rw [hw]; exact h1
      have hb : watchIsBinary (ws.get! p) = true := by rw [hwo]; exact binary_is_binary o hwfe
      have ho : watchLit (ws.get! p) = o := by rw [hwo]; exact watchLit_binary o hwfe
      simp only [hb, ite_true, ho]
      rw [litFx_eq, hmap, fixedValue_congr hasg o]
      by_cases hk : (vTrue (s.fixedValue lit) || vTrue (s.fixedValue o) || s.mapLiteral o == INVALID_LIT) = true
      · rw [ite_eq_left hk]
        have hkf : keepM s (s.fixedValue lit) (.bin o) = false := by simp only [keepM]; simp [hk]
        have hout' : out.data.toList =
            encodeWatches (((D ++ [WEntry.bin o]).filter (keepM s (s.fixedValue lit))).map (renE s.mapLiteral)) := by
          rw [hout, List.filter_append]; simp [hkf]
        apply ih (D ++ [.bin o]) _ out (p + 1) _ h2 hED' hRwf' hout'
        split
        · exact ⟨by rw [strip_deleteBinary]; exact hs.1, by rw [actF_deleteBinary]; exact hs.2.1,
            by rw [fxS_deleteBinary]; exact hs.2.2⟩
        · exact hs
      · rw [ite_eq_right hk]
        have hkt : keepM s (s.fixedValue lit) (.bin o) = true := by simp only [keepM]; simpa using hk
        apply ih (D ++ [.bin o]) s' _ (p + 1) hs h2 hED' hRwf'
        rw [wvec_push_toList, hout, List.filter_append]
        simp [hkt, encodeWatches, WEntry.words, renE]
    | large b rr =>
      have hd' : ws.data.toList.drop p = blockingWatch b :: (largeWatch rr :: encodeWatches R) := by
        rw [hd]; simp [encodeWatches, WEntry.words]
      obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
      obtain ⟨_, _, h4⟩ := drop_cons_getElem _ _ _ _ h2
      have hwo : ws.get! p = blockingWatch b := by rw [hw]; exact h1
      have hb : watchIsBinary (ws.get! p) = false := by rw [hwo]; exact blocking_not_binary b hwfe.1
      have hkf : keepM s (s.fixedValue lit) (.large b rr) = false := rfl
      have hout' : out.data.toList =
          encodeWatches (((D ++ [WEntry.large b rr]).filter (keepM s (s.fixedValue lit))).map (renE s.mapLiteral)) := by
        rw [hout, List.filter_append]; simp [hkf]
      simp only [hb, Bool.false_eq_true, ite_false, show ∀ x : UInt32, ¬ (x < 0) from fun x => by simp,
        decide_false, Bool.and_false]
      exact ih (D ++ [.large b rr]) s' out (p + 2) hs h4 hED' hRwf' hout'

/-- The compacting flush of the watch list of `lit` (`start = 0`). -/
theorem flushLitMap_spec (s : Solver) (lit : Lit) (hw : WordsOK (s.watchesOf lit).data.toList)
    (hl : lit.toNat < s.watches.size) : FLOut s lit (s.flushWatchedClausesByLiteralMap lit 0) := by
  have hE : s.entries lit = parseWatches (s.watchesOf lit).data.toList := rfl
  have hL := fwm_loop s lit (s.watchesOf lit) (parseWatches (s.watchesOf lit).data.toList) []
    (s.modifyWatches lit (fun _ => WVec.empty)) WVec.empty 0 ⟨rfl, rfl, rfl⟩
    (by rw [List.drop_zero]; exact (encode_parse _ hw).symm) (by simp [hE]) (parse_wf _)
    (by simp [encodeWatches, WVec.empty])
  unfold flushWatchedClausesByLiteralMap
  dsimp only
  rw [litFx_eq] at *
  generalize fwmLoop lit (s.fixedValue lit) 0 (s.watchesOf lit) 0 (s.modifyWatches lit fun _ => WVec.empty)
    WVec.empty = r at hL ⊢
  have := flushMap_post s lit hl (r.1, r.2, 0) hL
  rw [litFx_eq] at this
  exact this

theorem flushedMapWords_congr {s t : Solver} (ha : t.asg = s.asg) (hm : t.mapLiteral = s.mapLiteral) (lit : Lit)
    (hw : (t.watchesOf lit).data.toList = (s.watchesOf lit).data.toList) :
    flushedMapWords t lit = flushedMapWords s lit := by
  unfold flushedMapWords entries
  rw [hw, keepM_congr ha hm, fixedValue_congr ha, hm]

theorem fdst_congr {s t : Solver} (ha : t.asg = s.asg) (hm : t.mapLiteral = s.mapLiteral) (lit : Lit) :
    fdst t lit = fdst s lit := by
  unfold fdst; rw [hm, fixedValue_congr ha]

theorem mapLiteral_congr {s t : Solver} (h1 : t.exportMap = s.exportMap) (h2 : t.importBits = s.importBits)
    (h3 : t.importLit = s.importLit) : t.mapLiteral = s.mapLiteral := by
  funext x; unfold mapLiteral; rw [h1, h2, h3]

theorem stripW_mapLiteral {s t : Solver} (h : stripW t = stripW s) : t.mapLiteral = s.mapLiteral :=
  mapLiteral_congr (by have := congrArg Solver.exportMap h; exact this)
    (by have := congrArg Solver.importBits h; exact this) (by have := congrArg Solver.importLit h; exact this)

theorem stripW_asg {s t : Solver} (h : stripW t = stripW s) : t.asg = s.asg := by
  have := congrArg Solver.asg h; exact this

open Classical in

/-- The invariant of the loop of `flushAllWatchedClausesMap` after processing the literals `pr`. -/
def FAInv (u : Solver) (mv pr : Lit → Prop) (s : Solver) : Prop :=
  stripW s = stripW u ∧ s.watches.size = u.watches.size ∧
  (∀ L, pr L → mv L → (s.watchesOf (u.mapLiteral L)).data.toList = flushedMapWords u L) ∧
  (∀ l, (∀ L, pr L → mv L → u.mapLiteral L ≠ l) →
    (s.watchesOf l).data.toList = if pr l then [] else (u.watchesOf l).data.toList) ∧
  actF s.flags = actF u.flags ∧ fxS s.flags = fxS u.flags

open Classical in
/-- The hypotheses of the compacting flush: `mv` are the literals whose watches are moved. -/
structure FAHyp (u : Solver) (mv : Lit → Prop) : Prop where
  dst : ∀ L, (IDX L).toNat < u.vars.toNat → fdst u L = if mv L then u.mapLiteral L else L
  le : ∀ L, mv L → (u.mapLiteral L).toNat ≤ L.toNat
  inj : ∀ L L', mv L → mv L' → u.mapLiteral L = u.mapLiteral L' → L = L'
  idx : ∀ L, mv L → (IDX L).toNat < u.vars.toNat
  empty : ∀ L, (IDX L).toNat < u.vars.toNat → ¬ mv L → flushedMapWords u L = []
  words : ∀ l, WordsOK (u.watchesOf l).data.toList
  wsz : 2 * u.vars.toNat ≤ u.watches.size
  small : u.vars.toNat < 2 ^ 30

theorem IDX_le_of_le {a b : Lit} (h : a.toNat ≤ b.toNat) : (IDX a).toNat ≤ (IDX b).toNat := by
  rw [IDX_toNat, IDX_toNat]; omega

open Classical in
/-- One literal of the compacting flush loop. -/
theorem FAInv.step {u : Solver} {mv : Lit → Prop} (H : FAHyp u mv) {pr : Lit → Prop} {s : Solver}
    (hI : FAInv u mv pr s) (lit : Lit) (hlit : (IDX lit).toNat < u.vars.toNat) (hnp : ¬ pr lit)
    (hfree : ∀ L, pr L → mv L → u.mapLiteral L ≠ lit) :
    FAInv u mv (fun L => pr L ∨ L = lit) (s.flushWatchedClausesByLiteralMap lit 0) := by
  obtain ⟨hs, hsz, hA, hB, hF1, hF2⟩ := hI
  have hwl : (s.watchesOf lit).data.toList = (u.watchesOf lit).data.toList := by
    rw [hB lit hfree, ite_eq_right hnp]
  have hll : lit.toNat < s.watches.size := by
    rw [hsz]; have := H.wsz; rw [IDX_toNat] at hlit; omega
  have hW : WordsOK (s.watchesOf lit).data.toList := by rw [hwl]; exact H.words lit
  obtain ⟨f1, f2, f3, f4, f5⟩ := flushLitMap_spec s lit hW hll
  have hsa := stripW_asg hs
  have hsm := stripW_mapLiteral hs
  have eW : flushedMapWords s lit = flushedMapWords u lit := flushedMapWords_congr hsa hsm lit hwl
  have eD : fdst s lit = if mv lit then u.mapLiteral lit else lit := by
    rw [fdst_congr hsa hsm, H.dst lit hlit]
  rw [eW, eD] at f3
  refine ⟨f1.trans hs, f2.trans hsz, fun L hL hmv => ?_, fun l hl => ?_, f4.trans hF1, f5.trans hF2⟩
  · rw [f3]
    rcases hL with hL | rfl
    · by_cases e1 : u.mapLiteral L = (if mv lit then u.mapLiteral lit else lit)
      · exfalso
        by_cases hm : mv lit
        · rw [ite_eq_left hm] at e1
          have := H.inj L lit hmv hm e1; subst this; exact hnp hL
        · rw [ite_eq_right hm] at e1; exact hfree L hL hmv e1
      · rw [ite_eq_right e1, ite_eq_right (hfree L hL hmv)]; exact hA L hL hmv
    · rw [ite_eq_left hmv, ite_eq_left (by rfl)]
  · rw [f3]
    by_cases e1 : l = (if mv lit then u.mapLiteral lit else lit)
    · rw [ite_eq_left e1]
      by_cases hm : mv lit
      · rw [ite_eq_left hm] at e1; exact absurd e1.symm (hl lit (Or.inr rfl) hm)
      · rw [ite_eq_right hm] at e1; subst e1
        rw [H.empty l hlit hm, ite_eq_left (Or.inr rfl)]
    · rw [ite_eq_right e1]
      by_cases e2 : l = lit
      · subst e2; rw [ite_eq_left rfl, ite_eq_left (Or.inr rfl)]
      · rw [ite_eq_right e2, hB l (fun L hL hmv => hl L (Or.inl hL) hmv)]
        by_cases e3 : pr l
        · rw [ite_eq_left e3, ite_eq_left (Or.inl e3)]
        · rw [ite_eq_right e3, ite_eq_right (fun h => h.elim e3 e2)]

open Classical in
/-- The compacting flush of all watch lists (`start = 0`). -/
theorem flushAllMap_spec {u : Solver} {mv : Lit → Prop} (H : FAHyp u mv) :
    FAInv u mv (fun L => (IDX L).toNat < u.vars.toNat) (u.flushAllWatchedClausesMap 0) := by
  unfold flushAllWatchedClausesMap
  dsimp only [Id.run]
  refine id_bind_inv (Q := FAInv u mv (fun L => (IDX L).toNat < u.vars.toNat)) ?_ (fun _ h => h)
  refine forIn_range_yield (fun i s => FAInv u mv (fun L => (IDX L).toNat < i) s) _ _ (fun i s hi hs => ?_) _ ?_
  · refine ⟨_, rfl, ?_⟩
    have hn := H.small
    have hL : (IDX (LIT (UInt32.ofNat i))).toNat = i := by
      rw [IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
      exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    have hLn : (LIT (UInt32.ofNat i)).toNat = 2 * i := LIT_ofNat_toNat i (by omega)
    have hNn : (NOT (LIT (UInt32.ofNat i))).toNat = 2 * i + 1 := NOT_LIT_ofNat_toNat i (by omega)
    have h1 := hs.step H (LIT (UInt32.ofNat i)) (by rw [hL]; exact hi) (by simp [hL])
      (fun L hL' hmv e => by
        have := H.le L hmv; rw [e, hLn] at this; rw [IDX_toNat] at hL'; omega)
    have h2 := h1.step H (NOT (LIT (UInt32.ofNat i))) (by rw [IDX_NOT, hL]; exact hi)
      (by
        intro h; rcases h with h | h
        · rw [IDX_NOT, hL] at h; omega
        · have := congrArg UInt32.toNat h; rw [hLn, hNn] at this; omega)
      (fun L hL' hmv e => by
        have := H.le L hmv; rw [e, hNn] at this
        rcases hL' with hL' | rfl
        · rw [IDX_toNat] at hL'; omega
        · rw [hLn] at this; omega)
    have ePr : (fun L => ((IDX L).toNat < i ∨ L = LIT (UInt32.ofNat i)) ∨ L = NOT (LIT (UInt32.ofNat i))) =
        (fun L => (IDX L).toNat < i + 1) := by
      funext L; apply propext; constructor
      · rintro ((h | rfl) | rfl)
        · omega
        · rw [hL]; omega
        · rw [IDX_NOT, hL]; omega
      · intro h
        rcases Nat.lt_or_ge (IDX L).toNat i with h' | h'
        · exact Or.inl (Or.inl h')
        · have he : IDX L = IDX (LIT (UInt32.ofNat i)) := by
            apply UInt32.toNat_inj.mp; rw [hL]; omega
          rcases (IDX_eq_iff _ _).mp he with e | e
          · exact Or.inl (Or.inr e)
          · exact Or.inr e
    rw [← ePr]; exact h2
  · refine ⟨rfl, rfl, fun L hL => by omega, fun l _ => by rw [ite_eq_right (by omega)], rfl, rfl⟩

end Solver
end LeanKissat
