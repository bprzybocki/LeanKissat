import LeanKissat.Proofs.ElimFwdCand
import LeanKissat.Proofs.ElimG

/-!
# Forward subsumption: duplicated binary clauses (`remove_all_duplicated_binary_clauses`)

In the watches of a literal whose variable is active and scheduled for subsumption, the repeated
binary watches with such an other literal are dropped (`dupBinLoop_spec`); after all variables the
counts are symmetric again. A literal with both `(l ∨ y)` and `(l ∨ ¬y)` is a unit.
-/

namespace LeanKissat
namespace Solver

section Dup
variable {Φ : (Nat → Bool) → Prop}

/-- The variable `v` has the `subsume` flag. -/
def subF (f : U32Vec) (v : Nat) : Bool := (f.get! v &&& VarFlags.subsume) != 0

/-- The variable `v` is active and scheduled for subsumption. -/
def ASf (f : U32Vec) (v : Nat) : Bool := actF f v && subF f v

theorem subF_set_or (f : U32Vec) (i : Nat) (b : UInt32) (hb : b &&& VarFlags.subsume = 0) :
    subF (f.set! i (f.get! i ||| b)) = subF f := by
  funext v
  unfold subF
  rw [U32Vec.get!_set!]
  split
  · rename_i h; rw [h.1]
    generalize f.get! v = w
    have e : (w ||| b) &&& VarFlags.subsume = w &&& VarFlags.subsume := by
      revert hb; unfold VarFlags.subsume; intro hb; bv_k
    rw [e]
  · rfl

theorem subF_markRemovedLiteral (s : Solver) (lit : Lit) :
    subF (s.markRemovedLiteral lit).flags = subF s.flags := by
  unfold markRemovedLiteral
  dsimp only
  split
  · rfl
  split
  · show subF (s.setVarFlag (IDX lit) VarFlags.eliminate true).flags = _
    simp only [setVarFlag, ite_true, varFlags]
    exact subF_set_or _ _ _ (by decide)
  · rfl

/-- Other flags with the same `active`, `fixed`, `eliminated` and `subsume` bits. -/
def FSS (t' t : Solver) : Prop :=
  ∃ f st, t' = { t with flags := f, stats := st } ∧ actF f = actF t.flags ∧ fxS f = fxS t.flags ∧
    subF f = subF t.flags

theorem FSS.refl (t : Solver) : FSS t t := ⟨t.flags, t.stats, rfl, rfl, rfl, rfl⟩

theorem FSS.trans {a b c : Solver} (h1 : FSS a b) (h2 : FSS b c) : FSS a c := by
  obtain ⟨f, st, rfl, e1, e2, e3⟩ := h1
  obtain ⟨f', st', rfl, e1', e2', e3'⟩ := h2
  exact ⟨f, st, rfl, e1.trans e1', e2.trans e2', e3.trans e3'⟩

theorem deleteBinary_fss (s : Solver) (a b : Lit) : FSS (s.deleteBinary a b) s := by
  obtain ⟨f, st, e, h1, h2⟩ := deleteBinary_fs s a b
  refine ⟨f, st, e, h1, h2, ?_⟩
  have : f = (s.deleteBinary a b).flags := by rw [e]
  rw [this]
  unfold deleteBinary
  have hd : ∀ t : Solver, (t.decClause false true).flags = t.flags := fun t => rfl
  rw [hd, subF_markRemovedLiteral, subF_markRemovedLiteral]

theorem cond_ASf (f : U32Vec) (v : Nat) :
    (f.get! v &&& VarFlags.active == 0 || f.get! v &&& VarFlags.subsume == 0) = !ASf f v := by
  unfold ASf actF subF
  simp only [bne]
  cases (f.get! v &&& VarFlags.active == 0) <;> cases (f.get! v &&& VarFlags.subsume == 0) <;> rfl

theorem FSS.asf {s s' : Solver} (h : FSS s' s) : ASf s'.flags = ASf s.flags := by
  obtain ⟨f, st, rfl, e1, -, e3⟩ := h
  funext v; unfold ASf; show (actF f v && subF f v) = _; rw [e1, e3]

/-- The invariant of `dupBinLoop` from `s0` on the watches `ws` of `lit`. -/
structure DBI (s0 : Solver) (lit : Lit) (ws : WVec) (m0 : ByteArray) (units0 : Array Lit) (p : Nat)
    (out : Array UInt32) (marks : ByteArray) (units : Array Lit) (s : Solver) : Prop where
  fss : FSS s s0
  sub : out.toList.Sublist (ws.data.toList.take p)
  cnt : ∀ y, (out.toList.map watchLit).count y = if ASf s0.flags (IDX y).toNat then
      (if y ∈ (ws.data.toList.take p).map watchLit then 1 else 0) else ((ws.data.toList.take p).map watchLit).count y
  msz : marks.size = m0.size
  mk1 : ∀ j, marks.get! j ≠ 0 → ∃ y, j = y.toNat ∧ ASf s0.flags (IDX y).toNat ∧ y ∈ (ws.data.toList.take p).map watchLit
  mk2 : ∀ y, ASf s0.flags (IDX y).toNat = true → y ∈ (ws.data.toList.take p).map watchLit → marks.get! y.toNat ≠ 0
  units : ∀ u ∈ units.toList, u ∈ units0.toList ∨ (u = lit ∧ ∃ y, DBin s0 lit y ∧ DBin s0 lit (NOT y))

theorem take_succ_map (ws : WVec) {p : Nat} (hp : p < ws.size) :
    (ws.data.toList.take (p + 1)).map watchLit = (ws.data.toList.take p).map watchLit ++ [watchLit ws[p]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hp), Option.toList_some,
    List.map_append, wvec_list_get ws hp]; rfl

theorem dupBinLoop_spec {s0 : Solver} {lit : Lit} {ws : WVec} (hws : ws = s0.watchesOf lit) {m0 : ByteArray}
    {units0 : Array Lit} (hval : ∀ w ∈ ws.data.toList, (watchLit w).toNat < m0.size)
    (hbin : ∀ w ∈ ws.data.toList, watchIsBinary w = true) :
    ∀ (p : Nat) (out : Array UInt32) (marks : ByteArray) (units : Array Lit) (s : Solver), p ≤ ws.size →
      DBI s0 lit ws m0 units0 p out marks units s →
      DBI s0 lit ws m0 units0 ws.size (dupBinLoop lit ws p out marks units s).1
        (dupBinLoop lit ws p out marks units s).2.1 (dupBinLoop lit ws p out marks units s).2.2.1
        (dupBinLoop lit ws p out marks units s).2.2.2 := by
  intro p out marks units s
  fun_induction dupBinLoop lit ws p out marks units s with
  | case1 p out marks units s hp w o f hf ih =>
    intro hle hI
    have hAS : ASf s0.flags (IDX o).toNat = false := by
      have := cond_ASf s.flags (IDX o).toNat
      simp only [f, varFlags] at hf
      rw [this, hI.fss.asf] at hf; simpa using hf
    apply ih (by omega)
    refine ⟨hI.fss, ?_, fun y => ?_, hI.msz, fun j hj => ?_, fun y hy hm => ?_, hI.units⟩
    · rw [Array.toList_push, List.take_add_one, List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hp),
        Option.toList_some, wvec_list_get ws hp]
      exact hI.sub.append (List.Sublist.refl _)
    · have hAS' : ASf s0.flags (IDX (watchLit ws[p])).toNat = false := hAS
      show ((out.push ws[p]).toList.map watchLit).count y = _
      rw [take_succ_map ws hp, Array.toList_push, List.map_append, List.count_append, List.count_append, hI.cnt y]
      by_cases e : watchLit ws[p] = y
      · rw [← e, hAS']; simp
      · have e' : ¬ y = watchLit ws[p] := fun h => e h.symm
        by_cases ha : ASf s0.flags (IDX y).toNat = true
        · simp [ha, List.mem_append, e', e]
        · simp [ha, e]
    · obtain ⟨y, rfl, h1, h2⟩ := hI.mk1 j hj
      exact ⟨y, rfl, h1, by rw [take_succ_map ws hp]; exact List.mem_append_left _ h2⟩
    · rw [take_succ_map ws hp] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hI.mk2 y hy hm
      · simp at hm
        have h' : ASf s0.flags (IDX (watchLit ws[p])).toNat = false := hAS
        rw [hm, h'] at hy; simp at hy
  | case2 p out marks units s hp w o f hf hm s' ih =>
    intro hle hI
    have hAS : ASf s0.flags (IDX (watchLit ws[p])).toNat = true := by
      have := cond_ASf s.flags (IDX o).toNat
      simp only [f, varFlags] at hf
      rw [this, hI.fss.asf] at hf; simpa using hf
    have hmk : marks.get! (watchLit ws[p]).toNat ≠ 0 := by simpa [o, w] using hm
    have hin : watchLit ws[p] ∈ (ws.data.toList.take p).map watchLit := by
      obtain ⟨y, e, -, h2⟩ := hI.mk1 _ hmk
      rw [UInt32.toNat_inj.mp e]; exact h2
    have hfs : FSS s' s0 := by
      show FSS (if lit < o then s.deleteBinary lit o else s) s0
      split
      · exact (deleteBinary_fss s lit o).trans hI.fss
      · exact hI.fss
    apply ih (by omega)
    refine ⟨hfs, hI.sub.trans (List.take_sublist_take_left (by omega)), fun y => ?_, hI.msz, fun j hj => ?_,
      fun y hy hm' => ?_, hI.units⟩
    · rw [take_succ_map ws hp, hI.cnt y]
      by_cases e : watchLit ws[p] = y
      · have hin' : watchLit ws[p] ∈ List.take p (ws.data.toList.map watchLit) := by rw [← List.map_take]; exact hin
        rw [← e, hAS]; simp [hin']
      · have e' : ¬ y = watchLit ws[p] := fun h => e h.symm
        by_cases ha : ASf s0.flags (IDX y).toNat = true
        · simp [ha, List.mem_append, e']
        · simp [ha, List.count_append, e]
    · obtain ⟨y, rfl, h1, h2⟩ := hI.mk1 j hj
      exact ⟨y, rfl, h1, by rw [take_succ_map ws hp]; exact List.mem_append_left _ h2⟩
    · rw [take_succ_map ws hp] at hm'
      rcases List.mem_append.mp hm' with hm' | hm'
      · exact hI.mk2 y hy hm'
      · simp at hm'; rw [hm']; exact hmk
  | case3 p out marks units s hp w o f hf hm units' ih =>
    intro hle hI
    have hAS : ASf s0.flags (IDX (watchLit ws[p])).toNat = true := by
      have := cond_ASf s.flags (IDX o).toNat
      simp only [f, varFlags] at hf
      rw [this, hI.fss.asf] at hf; simpa using hf
    have hmk : marks.get! (watchLit ws[p]).toNat = 0 := by simpa [o, w] using hm
    have hnin : watchLit ws[p] ∉ (ws.data.toList.take p).map watchLit := fun h => hI.mk2 _ hAS h hmk
    have hos : (watchLit ws[p]).toNat < marks.size := by rw [hI.msz]; exact hval _ (wvec_mem hp)
    have hwmem : ∀ z, z ∈ (ws.data.toList.take p).map watchLit → DBin s0 lit z := by
      intro z hz
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hz
      have hw'' : w' ∈ ws.data.toList := List.mem_of_mem_take hw'
      exact ⟨w', by rw [← hws]; exact hw'', hbin w' hw'', rfl⟩
    apply ih (by omega)
    refine ⟨hI.fss, ?_, fun y => ?_, by rw [ByteArray.size_set!]; exact hI.msz, fun j hj => ?_, fun y hy hm' => ?_, ?_⟩
    · rw [Array.toList_push, List.take_add_one, List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hp),
        Option.toList_some, wvec_list_get ws hp]
      exact hI.sub.append (List.Sublist.refl _)
    · show ((out.push ws[p]).toList.map watchLit).count y = _
      rw [take_succ_map ws hp, Array.toList_push, List.map_append, List.count_append, List.count_append, hI.cnt y]
      by_cases e : watchLit ws[p] = y
      · have hnin' : watchLit ws[p] ∉ List.take p (ws.data.toList.map watchLit) := by
          rw [← List.map_take]; exact hnin
        rw [← e, hAS]; simp [hnin']
      · have e' : ¬ y = watchLit ws[p] := fun h => e h.symm
        by_cases ha : ASf s0.flags (IDX y).toNat = true
        · simp [ha, List.mem_append, e', e]
        · simp [ha, e]
    · rw [ByteArray.get!_set!] at hj
      split at hj
      · rename_i hjj
        exact ⟨watchLit ws[p], hjj.1.symm, hAS, by rw [take_succ_map ws hp]; simp⟩
      · obtain ⟨y, rfl, h1, h2⟩ := hI.mk1 j hj
        exact ⟨y, rfl, h1, by rw [take_succ_map ws hp]; exact List.mem_append_left _ h2⟩
    · rw [ByteArray.get!_set!]
      rw [take_succ_map ws hp] at hm'
      by_cases e : y = watchLit ws[p]
      · rw [ite_eq_left ⟨by rw [e], hos⟩]; decide
      · rcases List.mem_append.mp hm' with hm' | hm'
        · split
          · decide
          · exact hI.mk2 y hy hm'
        · simp at hm'; exact absurd hm' e
    · intro u
      show u ∈ (if h : (marks.get! (NOT o).toNat != 0) = true then units.push lit else units).toList → _
      split
      · rename_i hn
        intro hu
        rw [Array.toList_push] at hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hI.units u hu
        · simp at hu; subst hu
          have hn' : marks.get! (NOT (watchLit ws[p])).toNat ≠ 0 := by simpa [o, w] using hn
          obtain ⟨y, e, -, h2⟩ := hI.mk1 _ hn'
          have hy : y = NOT (watchLit ws[p]) := (UInt32.toNat_inj.mp e).symm
          refine Or.inr ⟨rfl, watchLit ws[p], ⟨ws[p], by rw [← hws]; exact wvec_mem hp, hbin _ (wvec_mem hp), rfl⟩, ?_⟩
          rw [← hy]; exact hwmem y h2
      · exact hI.units u
  | case4 p out marks units s hp =>
    intro hle hI
    have : p = ws.size := by omega
    subst this; exact hI

/-! ### The watches of one literal -/

/-- The outcome of `remove_duplicated_binaries_with_literal` on `lit` from `s`. -/
structure RDOut (s : Solver) (lit : Lit) (units0 : Array Lit) (R : Array Lit × Solver) : Prop where
  shape : ∃ W F st, R.2 = { s with watches := W, flags := F, stats := st } ∧ actF F = actF s.flags ∧
    fxS F = fxS s.flags ∧ subF F = subF s.flags
  wsize : R.2.watches.size = s.watches.size
  other : ∀ l, l ≠ lit → R.2.watchesOf l = s.watchesOf l
  sub : (R.2.watchesOf lit).data.toList.Sublist (s.watchesOf lit).data.toList
  cnt : ∀ y, ((R.2.watchesOf lit).data.toList.map watchLit).count y = if ASf s.flags (IDX y).toNat then
      (if y ∈ (s.watchesOf lit).data.toList.map watchLit then 1 else 0)
    else ((s.watchesOf lit).data.toList.map watchLit).count y
  units : ∀ u ∈ R.1.toList, u ∈ units0.toList ∨ (u = lit ∧ ∃ y, DBin s lit y ∧ DBin s lit (NOT y))

theorem removeDup_spec (s : Solver) (lit : Lit) (units0 : Array Lit) (hm0 : ∀ j, s.marks.get! j = 0)
    (hlt : lit.toNat < s.watches.size)
    (hbin : ∀ w ∈ (s.watchesOf lit).data.toList, watchIsBinary w = true)
    (hval : ∀ w ∈ (s.watchesOf lit).data.toList, (watchLit w).toNat < s.marks.size) :
    RDOut s lit units0 (s.removeDuplicatedBinaries lit units0) := by
  unfold removeDuplicatedBinaries
  dsimp only
  generalize hws : s.watchesOf lit = ws at hbin hval ⊢
  have hws' : ws = ({ s with marks := ByteArray.empty } : Solver).watchesOf lit := hws.symm
  have DB := dupBinLoop_spec (s0 := { s with marks := ByteArray.empty }) (m0 := s.marks) (units0 := units0) hws' hval hbin
    0 #[] s.marks units0 { s with marks := ByteArray.empty } (Nat.zero_le _)
    ⟨FSS.refl _, by simp, fun y => by simp, rfl, fun j hj => absurd (hm0 j) hj, fun y _ hy => by simp at hy,
      fun u hu => Or.inl hu⟩
  generalize dupBinLoop lit ws 0 #[] s.marks units0 { s with marks := ByteArray.empty } = R at DB ⊢
  obtain ⟨out, marks, units, s1⟩ := R
  obtain ⟨⟨F, st, hs1, hfa, hfx, hfs⟩, hsub, hcnt, hmsz, hmk1, -, hun⟩ := DB
  dsimp only at hs1 hsub hcnt hmsz hmk1 hun ⊢
  rw [List.take_of_length_le (by simp; exact Nat.le_refl _)] at hsub hcnt hmk1
  -- the marks are clean again
  have hM : out.foldl (fun m w => m.set! (watchLit w).toNat 0) marks = s.marks := by
    rw [← Array.foldl_toList]
    have e : out.toList.foldl (fun m w => m.set! (watchLit w).toNat 0) marks =
        (out.toList.map watchLit).foldl (fun m l => m.set! l.toNat 0) marks := by rw [List.foldl_map]
    rw [e]
    obtain ⟨h1, h2⟩ := foldl_unmark (out.toList.map watchLit) marks
    apply byteArray_ext (by rw [h1, hmsz])
    intro j
    rw [h2 j, hm0 j]
    split
    · rfl
    · rename_i hj
      apply Classical.byContradiction
      intro hne
      obtain ⟨y, rfl, h1y, h2y⟩ := hmk1 j hne
      apply hj
      have hc := hcnt y
      rw [ite_eq_left h1y, ite_eq_left h2y] at hc
      exact List.mem_map_of_mem (List.count_pos_iff.mp (by omega))
  rw [hM, hs1]
  -- the watches of `lit`
  have hshape : ∀ W : Array WVec, ({ ({ ({ s with marks := ByteArray.empty } : Solver) with flags := F, stats := st } :
      Solver) with marks := s.marks, watches := W } : Solver) = { s with watches := W, flags := F, stats := st } :=
    fun W => rfl
  have hun' : ∀ u ∈ units.toList, u ∈ units0.toList ∨ (u = lit ∧ ∃ y, DBin s lit y ∧ DBin s lit (NOT y)) := hun
  split
  · rename_i heq
    have hol : out.toList = ws.data.toList :=
      hsub.eq_of_length (by simp at heq ⊢; rw [heq]; rfl)
    refine ⟨⟨s.watches, F, st, hshape s.watches, hfa, hfx, hfs⟩, rfl, fun l _ => rfl, ?_, fun y => ?_, hun'⟩
    · show (s.watchesOf lit).data.toList.Sublist _; rw [hws]; exact List.Sublist.refl _
    · show ((s.watchesOf lit).data.toList.map watchLit).count y = _
      have := hcnt y
      rw [hol] at this
      rw [hws]; exact this
  · have hlt' : lit.toNat < ({ s with watches := s.watches, flags := F, stats := st } : Solver).watches.size := hlt
    have hW : ∀ l, (({ ({ ({ s with marks := ByteArray.empty } : Solver) with flags := F, stats := st } : Solver) with
        marks := s.marks } : Solver).modifyWatches lit (fun _ => ⟨out⟩)).watchesOf l =
        if l = lit then ⟨out⟩ else s.watchesOf l := fun l =>
      modifyWatches_watchesOf ({ s with watches := s.watches, flags := F, stats := st } : Solver) lit _ hlt' l
    refine ⟨⟨_, F, st, rfl, hfa, hfx, hfs⟩, by simp [modifyWatches], fun l hl => by rw [hW, ite_eq_right hl],
      ?_, fun y => ?_, hun'⟩
    · rw [hW, ite_eq_left rfl, hws]; exact hsub
    · rw [hW, ite_eq_left rfl, hws]; exact hcnt y

/-! ### All variables -/

/-- The end of `remove_all_duplicated_binary_clauses`. -/
def dupEnd (p : Array Lit × Solver) : Solver :=
  let (units, s) := p
  if units.size == 0 then s else
  let s := dupUnitsLoop units 0 s
  if !s.inconsistent then s.flushUnitsWhileConnectedG else s

theorem removeAllDup_eq (s : Solver) :
    s.removeAllDuplicatedBinaryClausesG = dupEnd ((List.range s.vars.toNat).foldl dupStep (#[], s)) := rfl

/-- The invariant of the variable loop after the variables `D`. -/
structure DOI (s0 : Solver) (D : List Nat) (p : Array Lit × Solver) : Prop where
  shape : ∃ W F st, p.2 = { s0 with watches := W, flags := F, stats := st } ∧ actF F = actF s0.flags ∧
    fxS F = fxS s0.flags ∧ subF F = subF s0.flags ∧ W.size = s0.watches.size
  eq : ∀ l, ¬ ((IDX l).toNat ∈ D ∧ ASf s0.flags (IDX l).toNat = true) → p.2.watchesOf l = s0.watchesOf l
  done : ∀ l, (IDX l).toNat ∈ D → ASf s0.flags (IDX l).toNat = true →
    (p.2.watchesOf l).data.toList.Sublist (s0.watchesOf l).data.toList ∧
    ∀ y, ((p.2.watchesOf l).data.toList.map watchLit).count y = if ASf s0.flags (IDX y).toNat then
      (if y ∈ (s0.watchesOf l).data.toList.map watchLit then 1 else 0)
    else ((s0.watchesOf l).data.toList.map watchLit).count y
  units : ∀ u ∈ p.1.toList, ASf s0.flags (IDX u).toNat = true ∧ ∃ y, DBin s0 u y ∧ DBin s0 u (NOT y)

theorem asf_of_shape {F f : U32Vec} (h1 : actF F = actF f) (h2 : subF F = subF f) : ASf F = ASf f := by
  funext v; unfold ASf; rw [h1, h2]

theorem dbin_of_eq {s t : Solver} {l : Lit} (h : t.watchesOf l = s.watchesOf l) (y : Lit) : DBin t l y ↔ DBin s l y := by
  unfold DBin; rw [h]

theorem dupStep_spec {S : Solver → Prop} {P : Nat} {s0 : Solver} (D0 : DI Φ S P false s0)
    (hB : ∀ (l : Lit), ∀ w ∈ (s0.watchesOf l).data.toList, watchIsBinary w = true) (hm0 : ∀ j, s0.marks.get! j = 0)
    (D : List Nat) (i : Nat) (hi : i < s0.vars.toNat) (hiD : i ∉ D) (p : Array Lit × Solver) (hI : DOI s0 D p) :
    DOI s0 (D ++ [i]) (dupStep p i) := by
  have hv30 : s0.vars.toNat < 2 ^ 30 := D0.shd.inv.ws.varsBound
  have hWs := D0.watchesSize
  have hmsz : 2 * s0.vars.toNat ≤ s0.marks.size := by
    have := D0.shd.marks.2; rw [show (dsh s0).marks = zm s0.marks from rfl, zm_size] at this; exact this
  have hval0 : ∀ (l : Lit), ∀ w ∈ (s0.watchesOf l).data.toList, (watchLit w).toNat < s0.marks.size := by
    intro l w hw
    have := (D0.dbin ⟨w, hw, hB l w hw, rfl⟩).2.2.1
    have := validLit_lt this; omega
  obtain ⟨units, t⟩ := p
  obtain ⟨⟨W, F, st, ht, hfa, hfx, hfs, hWsz⟩, heq, hdone, hun⟩ := hI
  dsimp only at ht heq hdone hun
  have hasf : ASf t.flags = ASf s0.flags := by rw [ht]; exact asf_of_shape hfa hfs
  have hidx : (IDX (LIT (UInt32.ofNat i))).toNat = i := by
    rw [IDX_LIT' _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega),
      UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
  have hcond : (t.varFlags (UInt32.ofNat i) &&& VarFlags.active == 0 ||
      t.varFlags (UInt32.ofNat i) &&& VarFlags.subsume == 0) = !ASf s0.flags i := by
    have := cond_ASf t.flags (UInt32.ofNat i).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)] at this
    simp only [varFlags]; rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega), this, hasf]
  have hlitI : ∀ l, (IDX l).toNat = i → l = LIT (UInt32.ofNat i) ∨ l = NOT (LIT (UInt32.ofNat i)) := by
    intro l hl
    exact (IDX_eq_iff l _).mp (UInt32.toNat_inj.mp (by rw [hl, hidx]))
  unfold dupStep
  dsimp only
  rw [hcond]
  split
  · rename_i hn
    have hAS : ASf s0.flags i = false := by simpa using hn
    refine ⟨⟨W, F, st, ht, hfa, hfx, hfs, hWsz⟩, fun l hl => heq l (fun h => hl ⟨List.mem_append_left _ h.1, h.2⟩),
      fun l hl ha => ?_, hun⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact hdone l hl ha
    · simp at hl; rw [hl, hAS] at ha; simp at ha
  · rename_i hn
    have hAS : ASf s0.flags i = true := by simpa using hn
    generalize hlit : LIT (UInt32.ofNat i) = lit at hlitI hidx
    have hlv : lit.toNat < 2 * s0.vars.toNat := by
      have := IDX_toNat lit; rw [hidx] at this; omega
    have hnlv : (NOT lit).toNat < 2 * s0.vars.toNat := by
      have := IDX_toNat (NOT lit); rw [IDX_NOT, hidx] at this; omega
    have htw : t.watches.size = s0.watches.size := by rw [ht]; exact hWsz
    have hl0 : t.watchesOf lit = s0.watchesOf lit := heq lit (fun h => hiD (by rw [← hidx]; exact h.1))
    have hn0 : t.watchesOf (NOT lit) = s0.watchesOf (NOT lit) :=
      heq (NOT lit) (fun h => hiD (by rw [← hidx, ← IDX_NOT]; exact h.1))
    have htm : t.marks = s0.marks := by rw [ht]
    have RD1 := removeDup_spec t lit units (by rw [htm]; exact hm0) (by rw [htw]; omega)
      (by rw [hl0]; exact hB lit) (by rw [hl0, htm]; exact hval0 lit)
    generalize t.removeDuplicatedBinaries lit units = R1 at RD1 ⊢
    obtain ⟨units1, t1⟩ := R1
    obtain ⟨⟨W1, F1, st1, ht1, hfa1, hfx1, hfs1⟩, hws1, hoth1, hsub1, hcnt1, hun1⟩ := RD1
    dsimp only at ht1 hws1 hoth1 hsub1 hcnt1 hun1 ⊢
    have hne : NOT lit ≠ lit := NOT_ne' lit
    have hn1 : t1.watchesOf (NOT lit) = s0.watchesOf (NOT lit) := by rw [hoth1 _ hne, hn0]
    have ht1m : t1.marks = s0.marks := by rw [ht1, htm]
    have hasf1 : ASf t1.flags = ASf s0.flags := by rw [ht1]; show ASf F1 = _; rw [asf_of_shape hfa1 hfs1, hasf]
    have RD2 := removeDup_spec t1 (NOT lit) units1 (by rw [ht1m]; exact hm0)
      (by rw [hws1, htw]; omega) (by rw [hn1]; exact hB _) (by rw [hn1, ht1m]; exact hval0 _)
    generalize t1.removeDuplicatedBinaries (NOT lit) units1 = R2 at RD2 ⊢
    obtain ⟨units2, t2⟩ := R2
    obtain ⟨⟨W2, F2, st2, ht2, hfa2, hfx2, hfs2⟩, hws2, hoth2, hsub2, hcnt2, hun2⟩ := RD2
    dsimp only at ht2 hws2 hoth2 hsub2 hcnt2 hun2 ⊢
    have hasft : ASf t.flags = ASf s0.flags := hasf
    refine ⟨⟨W2, F2, st2, ?_, ?_, ?_, ?_, ?_⟩, fun l hl => ?_, fun l hl ha => ?_, fun u hu => ?_⟩
    · rw [ht2, ht1, ht]
    · rw [hfa2, ht1]; show actF F1 = _; rw [hfa1, ht]; exact hfa
    · rw [hfx2, ht1]; show fxS F1 = _; rw [hfx1, ht]; exact hfx
    · rw [hfs2, ht1]; show subF F1 = _; rw [hfs1, ht]; exact hfs
    · have : t2.watches.size = s0.watches.size := by rw [hws2, hws1, htw]
      rw [ht2] at this; exact this
    · have hli : (IDX l).toNat ≠ i := fun e => hl ⟨List.mem_append_right _ (by simp [e]), by rw [e]; exact hAS⟩
      have h1 : l ≠ lit := fun e => hli (by rw [e]; exact hidx)
      have h2 : l ≠ NOT lit := fun e => hli (by rw [e, IDX_NOT]; exact hidx)
      rw [hoth2 l h2, hoth1 l h1]
      exact heq l (fun h => hl ⟨List.mem_append_left _ h.1, h.2⟩)
    · by_cases hli : (IDX l).toNat = i
      · rcases hlitI l hli with rfl | rfl
        · rw [hoth2 _ (Ne.symm hne)]
          rw [hl0] at hsub1 hcnt1
          rw [hasft] at hcnt1
          exact ⟨hsub1, hcnt1⟩
        · rw [hn1] at hsub2 hcnt2
          rw [hasf1] at hcnt2
          exact ⟨hsub2, hcnt2⟩
      · have h1 : l ≠ lit := fun e => hli (by rw [e]; exact hidx)
        have h2 : l ≠ NOT lit := fun e => hli (by rw [e, IDX_NOT]; exact hidx)
        rw [hoth2 l h2, hoth1 l h1]
        exact hdone l ((List.mem_append.mp hl).resolve_right (by simp; exact hli)) ha
    · rcases hun2 u hu with hu1 | ⟨rfl, y, hy1, hy2⟩
      · rcases hun1 u hu1 with hu0 | ⟨rfl, y, hy1, hy2⟩
        · exact hun u hu0
        · refine ⟨by rw [hidx]; exact hAS, y, (dbin_of_eq hl0 y).mp hy1, (dbin_of_eq hl0 _).mp hy2⟩
      · refine ⟨by rw [IDX_NOT, hidx]; exact hAS, y, (dbin_of_eq hn1 y).mp hy1, (dbin_of_eq hn1 _).mp hy2⟩

theorem dupFold_spec {S : Solver → Prop} {P : Nat} {s0 : Solver} (D0 : DI Φ S P false s0)
    (hB : ∀ (l : Lit), ∀ w ∈ (s0.watchesOf l).data.toList, watchIsBinary w = true) (hm0 : ∀ j, s0.marks.get! j = 0) :
    ∀ (L D : List Nat) (p : Array Lit × Solver), L.Nodup → (∀ i ∈ L, i < s0.vars.toNat ∧ i ∉ D) →
      DOI s0 D p → DOI s0 (D ++ L) (L.foldl dupStep p) := by
  intro L
  induction L with
  | nil => intro D p _ _ h; simpa using h
  | cons i L ih =>
    intro D p hnd hL hI
    obtain ⟨hi, hiD⟩ := hL i (by simp)
    have h1 := dupStep_spec D0 hB hm0 D i hi hiD p hI
    have := ih (D ++ [i]) (dupStep p i) (List.nodup_cons.mp hnd).2 (fun j hj => ⟨(hL j (by simp [hj])).1, by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact (hL j (by simp [hj])).2 hm
      · simp at hm; subst hm; exact (List.nodup_cons.mp hnd).1 hj⟩) h1
    simpa using this

/-- All watches are binary. -/
def AllBinW (s : Solver) : Prop := ∀ (l : Lit), ∀ w ∈ (s.watchesOf l).data.toList, watchIsBinary w = true

theorem count_pos_mem {L : List Lit} {y : Lit} : 0 < L.count y ↔ y ∈ L := List.count_pos_iff

/-- The watches after the variable loop. -/
theorem dupFold_di {S : Solver → Prop} {P : Nat} {s0 : Solver} (D0 : DI Φ S P false s0) (hB : AllBinW s0)
    (hm0 : ∀ j, s0.marks.get! j = 0) :
    DI Φ S P false ((List.range s0.vars.toNat).foldl dupStep (#[], s0)).2 ∧
    FKey ((List.range s0.vars.toNat).foldl dupStep (#[], s0)).2 = FKey s0 ∧
    AllBinW ((List.range s0.vars.toNat).foldl dupStep (#[], s0)).2 ∧
    (∀ v, nvF ((List.range s0.vars.toNat).foldl dupStep (#[], s0)).2.flags
      ((List.range s0.vars.toNat).foldl dupStep (#[], s0)).2.asg v = nvF s0.flags s0.asg v) ∧
    ∀ u ∈ ((List.range s0.vars.toNat).foldl dupStep (#[], s0)).1.toList,
      ASf s0.flags (IDX u).toNat = true ∧ ∃ y, DBin s0 u y ∧ DBin s0 u (NOT y) := by
  have hI0 : DOI s0 [] (#[], s0) :=
    ⟨⟨s0.watches, s0.flags, s0.stats, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ h => by simp at h,
      fun u hu => by simp at hu⟩
  have H := dupFold_spec D0 hB hm0 (List.range s0.vars.toNat) [] (#[], s0) List.nodup_range
    (fun i hi => ⟨List.mem_range.mp hi, by simp⟩) hI0
  simp only [List.nil_append] at H
  generalize (List.range s0.vars.toNat).foldl dupStep (#[], s0) = R at H ⊢
  obtain ⟨units, t⟩ := R
  obtain ⟨⟨W, F, st, ht, hfa, hfx, hfs, hWsz⟩, heq, hdone, hun⟩ := H
  dsimp only at ht heq hdone hun ⊢
  have hv30 : s0.vars.toNat < 2 ^ 30 := D0.shd.inv.ws.varsBound
  -- the lists of `t`
  have hsubL : ∀ l, (t.watchesOf l).data.toList.Sublist (s0.watchesOf l).data.toList := by
    intro l
    by_cases h : (IDX l).toNat ∈ List.range s0.vars.toNat ∧ ASf s0.flags (IDX l).toNat = true
    · exact (hdone l h.1 h.2).1
    · rw [heq l h]; exact List.Sublist.refl _
  have hbinT : AllBinW t := fun l w hw => hB l w ((hsubL l).subset hw)
  have hcnt : ∀ a b, ((t.watchesOf a).data.toList.map watchLit).count b =
      if ASf s0.flags (IDX a).toNat ∧ ASf s0.flags (IDX b).toNat then
        (if 0 < ((s0.watchesOf a).data.toList.map watchLit).count b then 1 else 0)
      else ((s0.watchesOf a).data.toList.map watchLit).count b := by
    intro a b
    by_cases h : (IDX a).toNat ∈ List.range s0.vars.toNat ∧ ASf s0.flags (IDX a).toNat = true
    · rw [(hdone a h.1 h.2).2 b]
      by_cases hb : ASf s0.flags (IDX b).toNat = true
      · simp only [hb, h.2, and_self, ite_true, count_pos_mem]
      · rw [ite_eq_right hb, ite_eq_right (fun h' => hb h'.2)]
    · rw [heq a h]
      by_cases ha : ASf s0.flags (IDX a).toNat = true
      · -- the list of an out-of-range literal is empty
        have hai : ¬ (IDX a).toNat < s0.vars.toNat := fun h' => h ⟨List.mem_range.mpr h', ha⟩
        have hnil : (s0.watchesOf a).data.toList = [] := D0.hiw a (by have := IDX_toNat a; omega)
        rw [hnil]; simp
      · rw [ite_eq_right (fun h' => ha h'.1)]
  have hfilt : ∀ l, (t.watchesOf l).data.toList.filter watchIsBinary = (t.watchesOf l).data.toList :=
    fun l => List.filter_eq_self.mpr (fun w hw => hbinT l w hw)
  have hfilt0 : ∀ l, (s0.watchesOf l).data.toList.filter watchIsBinary = (s0.watchesOf l).data.toList :=
    fun l => List.filter_eq_self.mpr (fun w hw => hB l w hw)
  have hsym : ∀ a b, ((s0.watchesOf a).data.toList.map watchLit).count b =
      ((s0.watchesOf b).data.toList.map watchLit).count a := by
    intro a b
    have := D0.bcnt_symm a b
    unfold bcnt at this; rw [hfilt0, hfilt0] at this; exact this
  have hW : ∀ l, ({ s0 with watches := W } : Solver).watchesOf l = t.watchesOf l := fun l => by rw [ht]; rfl
  have hDB : ∀ a b, DBin s0 a b → DBin ({ s0 with watches := W } : Solver) a b := by
    intro a b ⟨w, hw, hb, e⟩
    have hpos : 0 < ((s0.watchesOf a).data.toList.map watchLit).count b :=
      count_pos_mem.mpr (List.mem_map.mpr ⟨w, hw, e⟩)
    have hc := hcnt a b
    have hpos' : 0 < ((t.watchesOf a).data.toList.map watchLit).count b := by
      rw [hc]; split
      · simp
      · exact hpos
    obtain ⟨w', hw', e'⟩ := List.mem_map.mp (count_pos_mem.mp hpos')
    exact ⟨w', by rw [hW]; exact hw', hbinT a w' hw', e'⟩
  have DW : DI Φ S P false ({ s0 with watches := W } : Solver) := by
    refine D0.binChange W hWsz (fun a b ⟨w, hw, hb, e⟩ => ⟨w, (hsubL a).subset (by rw [← hW]; exact hw), hb, e⟩)
      (fun a b => ?_) (fun l _ w hw hb => ?_) (fun l hl => ?_) (fun e => by simp at e) ?_
    · have e1 : W[a.toNat]! = t.watchesOf a := hW a
      have e2 : W[b.toNat]! = t.watchesOf b := hW b
      rw [e1, e2, hfilt, hfilt, hcnt, hcnt, hsym a b]
      by_cases h1 : ASf s0.flags (IDX a).toNat = true <;> by_cases h2 : ASf s0.flags (IDX b).toNat = true <;> simp [h1, h2]
    · rw [hW] at hw; rw [hbinT l w hw] at hb; simp at hb
    · rw [hW]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro w hw
      have := (hsubL l).subset hw
      rw [D0.hiw l hl] at this; simp at this
    · refine D0.cov.trans (TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y hy⟩) rfl rfl rfl)
      rcases hd with ⟨x, hx, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
      · exact hτ.irr _ (Or.inl ⟨x, hx, hred, rfl⟩)
      · exact hτ.irr [a, b] (Or.inr ⟨a, b, (bv_bin _ a b).mpr (hDB a b ((bv_bin s0 a b).mp hab)), rfl⟩)
  have DT := DW.flagsStats F st hfa hfx
  subst ht
  exact ⟨DT, rfl, hbinT, fun v => by unfold nvF; show (!actF F v && _) = _; rw [hfa], hun⟩

/-! ### The units -/

/-- The outcome of the duplicated binary clauses: refuted, or the invariant with all watches binary. -/
structure DupOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (s0 t : Solver) : Prop where
  unsat : t.inconsistent = true → ¬ ∃ β, Φ β
  di : t.inconsistent = false → DI Φ S P false t
  key : t.inconsistent = false → FKey t = FKey s0
  bin : t.inconsistent = false → AllBinW t

theorem dupUnitsLoop_spec {S : Solver → Prop} {P : Nat} {s0 : Solver} (units : Array Lit) :
    ∀ (i : Nat) (t : Solver), DI Φ S P false t → FKey t = FKey s0 → AllBinW t →
      (∀ u ∈ units.toList, Implied Φ [u] ∧ t.ValidLit u ∧ nvF t.flags t.asg (IDX u).toNat = false) →
      DupOut Φ S P s0 (dupUnitsLoop units i t) := by
  intro i t
  fun_induction dupUnitsLoop units i t with
  | case1 i t hi u v hp ih => exact ih
  | case2 i t hi u v hp hn =>
    intro D _ _ hU
    have hu : units[i]! ∈ units.toList := by rw [getElem!_pos units i hi]; simp
    have hf : t.IsFalse u := (vNeg_value D.core u).mp hn
    have himp : Implied Φ [] := D.implied_filter (hU u hu).1 (fun y hy => by
      simp at hy; subst hy; exact Or.inr hf)
    exact ⟨fun _ ⟨β, hβ⟩ => by obtain ⟨x, hx, -⟩ := himp β hβ; simp at hx, fun e => by simp at e,
      fun e => by simp at e, fun e => by simp at e⟩
  | case3 i t hi u v hp hn ih =>
    intro D hk hb hU
    have hu : units[i]! ∈ units.toList := by rw [getElem!_pos units i hi]; simp
    obtain ⟨hui, huv, hun⟩ := hU u hu
    have hnt : ¬ t.IsTrue u := fun h => hp ((vPos_value D.core u).mpr h)
    have hnf : ¬ t.IsFalse u := fun h => hn ((vNeg_value D.core u).mpr h)
    have D1 := D.unit huv ⟨hnt, hnf⟩ hun hui
    obtain ⟨f1, f2, -, -⟩ := learnedUnit_fields t u
    have hsz := D.core.sizes
    unfold Sizes at hsz
    have hu1 : u.toNat < t.asg.values.size := by have := validLit_lt huv; omega
    have hu2 : (NOT u).toNat < t.asg.values.size := by have := validLit_lt (validLit_not huv); omega
    apply ih D1 ((assign_fkey _ _ _ _ _ _).trans hk)
      (fun l w hw => hb l w (by unfold watchesOf at hw ⊢; rw [f2] at hw; exact hw))
    intro y hy
    obtain ⟨y1, y2, y3⟩ := hU y hy
    exact ⟨y1, by unfold ValidLit at y2 ⊢; rw [show (t.learnedUnit u).vars = t.vars from
      (learnedUnit_frame (s := t) u).2.1]; exact y2, assign_nv _ _ _ _ _ _ hu1 hu2 _ y3⟩
  | case4 i t hi =>
    intro D hk hb _
    exact ⟨fun e => by rw [D.incons] at e; simp at e, fun _ => D, fun _ => hk, fun _ => hb⟩

/-- The state and the units after the scan of the duplicated binary clauses. -/
theorem dupFold_out {S : Solver → Prop} {P : Nat} {s0 : Solver} (D0 : DI Φ S P false s0) (hB : AllBinW s0)
    (hm0 : ∀ j, s0.marks.get! j = 0) {units : Array Lit} {t : Solver}
    (hp : (List.range s0.vars.toNat).foldl dupStep (#[], s0) = (units, t)) :
    DI Φ S P false t ∧ FKey t = FKey s0 ∧ AllBinW t ∧
      ∀ u ∈ units.toList, Implied Φ [u] ∧ t.ValidLit u ∧ nvF t.flags t.asg (IDX u).toNat = false := by
  obtain ⟨D1, K1, B1, N1, U1⟩ := dupFold_di D0 hB hm0
  rw [hp] at D1 K1 B1 N1 U1
  dsimp only at D1 K1 B1 N1 U1
  have hv : t.vars = s0.vars := by
    have := K1; simp only [FKey, Prod.mk.injEq] at this; exact this.2.2.2.2.2.2.2.1
  have hU : ∀ u ∈ units.toList, Implied Φ [u] ∧ t.ValidLit u ∧ nvF t.flags t.asg (IDX u).toNat = false := by
    intro u hu
    obtain ⟨ha, y, hy1, hy2⟩ := U1 u hu
    obtain ⟨-, hvu, -, -, i1, -⟩ := D0.dbin hy1
    obtain ⟨-, -, -, -, i2, -⟩ := D0.dbin hy2
    refine ⟨Implied.resolve (r := y) (K := [u])
      (i1.perm (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx.symm))
      (i2.perm (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx.symm)),
      by unfold ValidLit; rw [hv]; exact hvu, ?_⟩
    rw [N1]; unfold nvF; unfold ASf at ha; simp only [Bool.and_eq_true] at ha; rw [ha.1]; rfl
  exact ⟨D1, K1, B1, hU⟩

/-- `remove_all_duplicated_binary_clauses` from a dense state with only binary watches. -/
theorem removeAllDup_spec {S : Solver → Prop} {P : Nat} {s0 : Solver} (D0 : DI Φ S P false s0) (hB : AllBinW s0)
    (hm0 : ∀ j, s0.marks.get! j = 0) : DupOut Φ S P s0 s0.removeAllDuplicatedBinaryClausesG := by
  rw [removeAllDup_eq]
  generalize hp : (List.range s0.vars.toNat).foldl dupStep (#[], s0) = R
  obtain ⟨units, t⟩ := R
  obtain ⟨D1, K1, B1, hU⟩ := dupFold_out D0 hB hm0 hp
  unfold dupEnd
  dsimp only
  split
  · exact ⟨fun e => by rw [D1.incons] at e; simp at e, fun _ => D1, fun _ => K1, fun _ => B1⟩
  · have DU := dupUnitsLoop_spec (s0 := s0) units 0 t D1 K1 B1 hU
    generalize dupUnitsLoop units 0 t = u at DU ⊢
    split
    · rename_i hc
      have hc' : u.inconsistent = false := by simpa using hc
      have D2 := DU.di hc'
      obtain ⟨FL, FU⟩ := flushUnits_spec D2
      refine ⟨FU, fun e => ?_, fun _ => (flush_fkey u).trans (DU.key hc'), fun _ l w hw => ?_⟩
      · obtain ⟨⟨P', DF, hP⟩, -, -⟩ := FL e; rw [hP rfl] at DF; exact DF
      · exact DU.bin hc' l w (flush_subw D2 l w hw)
    · rename_i hc
      have hc' : u.inconsistent = true := by simpa using hc
      exact ⟨DU.unsat, fun e => by rw [hc'] at e; simp at e, fun e => by rw [hc'] at e; simp at e,
        fun e => by rw [hc'] at e; simp at e⟩

end Dup

end Solver
end LeanKissat
