import LeanKissat.Proofs.ElimGenOuter
import LeanKissat.Proofs.ProbeTransitive

/-!
# Changing the binary clauses in dense mode

`DI.binChange`: new watch lists with fewer binary clauses (in a symmetric way) keep the invariant of
dense mode, given the coverage.
-/

namespace LeanKissat
namespace Solver

section Bin
variable {Φ : (Nat → Bool) → Prop}

theorem count_bin_map (L : List UInt32) (b : Lit) :
    (((L.filter watchIsBinary).map (fun w => WEntry.bin (watchLit w)))).count (.bin b) =
      ((L.filter watchIsBinary).map watchLit).count b := by
  rw [show (fun w => WEntry.bin (watchLit w)) = WEntry.bin ∘ watchLit from rfl, ← List.map_map,
    count_map_bin]

/-- New watch lists with a part of the binary clauses (in both directions) keep the invariant of
  dense mode, given the facts on the occurrences and the coverage. -/
theorem DI.binChange {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) (W : Array WVec)
    (hsz : W.size = t.watches.size)
    (hB : ∀ a b, DBin { t with watches := W } a b → DBin t a b)
    (hC : ∀ a b : Lit, (((W[a.toNat]!).data.toList.filter watchIsBinary).map watchLit).count b =
      (((W[b.toNat]!).data.toList.filter watchIsBinary).map watchLit).count a)
    (hocc : ∀ (l : Lit), l.toNat < 2 * t.vars.toNat →
      ∀ w ∈ (({ t with watches := W } : Solver).watchesOf l).data.toList, watchIsBinary w = false →
        watchRef w ∈ t.refsL ∧ t.arena.redundant (watchRef w) = false ∧
        (t.arena.garbage (watchRef w) = false → l ∈ t.clauseL (watchRef w)))
    (hiw : ∀ (l : Lit), 2 * t.vars.toNat ≤ l.toNat → (({ t with watches := W } : Solver).watchesOf l).data.toList = [])
    (hconn : conn = true → ∀ r, t.LiveRef r → t.arena.redundant r = false → ∀ x ∈ t.clauseL r,
      largeWatch r ∈ (({ t with watches := W } : Solver).watchesOf x).data.toList)
    (hcov : CovP S (bv { t with watches := W })) :
    DI Φ S P conn { t with watches := W } := by
  have hd : dsh { t with watches := W } = { dsh t with watches := W.map binOnly } := rfl
  have hWE : ∀ l : Lit, parseWatches ((W.map binOnly)[l.toNat]!).data.toList =
      ((W[l.toNat]!).data.toList.filter watchIsBinary).map (fun w => .bin (watchLit w)) := by
    intro l
    rw [watches_map_get _ _ _ binOnly_empty, binOnly_data, parse_filter]
  have hWS : ({ dsh t with watches := W.map binOnly } : Solver).WatchStruct := by
    apply WatchStruct.of_watches h.shd.inv.ws
    · intro l; rw [watches_map_get _ _ _ binOnly_empty, binOnly_data]; exact wordsOK_filter _
    · show (W.map binOnly).size = (t.watches.map binOnly).size
      simp [hsz]
    · intro l
      rw [hWE]
      show _ = ((dsh t).entries l).filter _
      rw [dsh_entries]
      rw [List.filter_eq_nil_iff.mpr (fun e he => by obtain ⟨w, -, rfl⟩ := List.mem_map.mp he; simp [isBinE]),
        List.filter_eq_nil_iff.mpr (fun e he => by obtain ⟨w, -, rfl⟩ := List.mem_map.mp he; simp [isBinE])]
    · intro a b hab
      rw [hWE] at hab
      have h1 : DBin { t with watches := W } a b := by
        obtain ⟨w, hw, he⟩ := List.mem_map.mp hab
        obtain ⟨hw1, hw2⟩ := List.mem_filter.mp hw
        cases he
        exact ⟨w, hw1, hw2, rfl⟩
      exact (dsh_bin t a b).mpr (hB a b h1)
    · intro a b
      rw [hWE, hWE, count_bin_map, count_bin_map]
      exact hC a b
  have hshd : SearchInv Φ (dsh { t with watches := W }) := by
    rw [hd]
    apply SearchInv.of_watches _ h.shd hWS (by show (W.map binOnly).size = (t.watches.map binOnly).size; simp [hsz])
    rintro c (⟨r, hr, -⟩ | ⟨a, b, hab, rfl⟩)
    · exact absurd hr (sh_noLive (s := t) h.lay r)
    · refine Or.inr ⟨a, b, ?_, rfl⟩
      have hab' : WEntry.bin b ∈ parseWatches ((W.map binOnly)[a.toNat]!).data.toList := hab
      rw [hWE] at hab'
      have h1 : DBin { t with watches := W } a b := by
        obtain ⟨w, hw, he⟩ := List.mem_map.mp hab'
        obtain ⟨hw1, hw2⟩ := List.mem_filter.mp hw
        cases he
        exact ⟨w, hw1, hw2, rfl⟩
      exact (dsh_bin t a b).mpr (hB a b h1)
  exact ⟨hshd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, hocc, hiw, h.live, h.db, h.act, h.ract, hconn,
    h.good, h.red, hcov, h.li, h.fr, h.taut, fun a b hab => h.btaut a b (hB a b hab), h.rclr⟩

/-- The number of binary watches of `y` in a watch list. -/
def bcnt (L : List UInt32) (y : Lit) : Nat := ((L.filter watchIsBinary).map watchLit).count y

theorem bcnt_append (L M : List UInt32) (y : Lit) : bcnt (L ++ M) y = bcnt L y + bcnt M y := by
  unfold bcnt; simp [List.filter_append, List.map_append, List.count_append]

theorem bcnt_bw {b : Lit} (hb : b.toNat < 2 ^ 31) (y : Lit) :
    bcnt [binaryWatch b] y = if b = y then 1 else 0 := by
  unfold bcnt
  rw [List.filter_cons_of_pos (binary_is_binary b hb)]
  simp only [List.filter_nil, List.map_cons, List.map_nil, watchLit_binary b hb, List.count_singleton]
  by_cases e : b = y
  · subst e; simp
  · simp [e]

theorem DI.bcnt_symm {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P conn t sb) (a b : Lit) :
    bcnt (t.watchesOf a).data.toList b = bcnt (t.watchesOf b).data.toList a := by
  have := h.shd.inv.ws.binCnt a b
  rw [dsh_entries, dsh_entries, count_bin_map, count_bin_map] at this
  exact this

/-- Removing the binary clause `(a ∨ b)` (one watch in each list) keeps the invariant of dense
  mode, given the coverage. -/
theorem DI.elimBin {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {a b : Lit}
    (W : Array WVec) (hsz : W.size = t.watches.size) {A B A' B' : List UInt32}
    (hva : t.ValidLit a) (hvb : t.ValidLit b) (hab : a ≠ b)
    (ha : (t.watchesOf a).data.toList = A ++ binaryWatch b :: B) (hb : (t.watchesOf b).data.toList = A' ++ binaryWatch a :: B')
    (hWa : (W[a.toNat]!).data.toList = A ++ B) (hWb : (W[b.toNat]!).data.toList = A' ++ B')
    (hW : ∀ l : Lit, l ≠ a → l ≠ b → W[l.toNat]! = t.watches[l.toNat]!)
    (hcov : CovP S (bv { t with watches := W })) : DI Φ S P conn { t with watches := W } := by
  have hv30 : t.vars.toNat < 2 ^ 30 := h.shd.inv.ws.varsBound
  have ha31 : a.toNat < 2 ^ 31 := by have := validLit_lt hva; omega
  have hb31 : b.toNat < 2 ^ 31 := by have := validLit_lt hvb; omega
  have hwl : ∀ l : Lit, (({ t with watches := W } : Solver).watchesOf l).data.toList =
      if l = a then A ++ B else if l = b then A' ++ B' else (t.watchesOf l).data.toList := by
    intro l
    show (W[l.toNat]!).data.toList = _
    by_cases e1 : l = a
    · subst e1; rw [ite_eq_left rfl, hWa]
    · rw [ite_eq_right e1]
      by_cases e2 : l = b
      · subst e2; rw [ite_eq_left rfl, hWb]
      · rw [ite_eq_right e2, hW l e1 e2]; rfl
  have hsub : ∀ l w, w ∈ (({ t with watches := W } : Solver).watchesOf l).data.toList → w ∈ (t.watchesOf l).data.toList := by
    intro l w hw
    rw [hwl] at hw
    split at hw
    · rename_i e; subst e; rw [ha]; simp at hw ⊢
      rcases hw with hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inr hw)
    · split at hw
      · rename_i _ e; subst e; rw [hb]; simp at hw ⊢
        rcases hw with hw | hw
        · exact Or.inl hw
        · exact Or.inr (Or.inr hw)
      · exact hw
  have hlarge : ∀ l w, watchIsBinary w = false → w ∈ (t.watchesOf l).data.toList →
      w ∈ (({ t with watches := W } : Solver).watchesOf l).data.toList := by
    intro l w hwb hw
    rw [hwl]
    split
    · rename_i e; subst e; rw [ha] at hw; simp at hw ⊢
      rcases hw with hw | hw | hw
      · exact Or.inl hw
      · subst hw; rw [binary_is_binary b hb31] at hwb; simp at hwb
      · exact Or.inr hw
    · split
      · rename_i _ e; subst e; rw [hb] at hw; simp at hw ⊢
        rcases hw with hw | hw | hw
        · exact Or.inl hw
        · subst hw; rw [binary_is_binary _ ha31] at hwb; simp at hwb
        · exact Or.inr hw
      · exact hw
  have hcnt : ∀ x y : Lit, bcnt (({ t with watches := W } : Solver).watchesOf x).data.toList y + (if x = a ∧ y = b then 1 else 0) +
      (if x = b ∧ y = a then 1 else 0) = bcnt (t.watchesOf x).data.toList y := by
    intro x y
    rw [hwl]
    by_cases e1 : x = a
    · subst e1
      rw [ite_eq_left rfl, ha, bcnt_append, bcnt_append, show binaryWatch b :: B = [binaryWatch b] ++ B from rfl,
        bcnt_append, bcnt_bw hb31]
      by_cases e2 : y = b
      · subst e2; simp [hab, Ne.symm hab]; omega
      · have e3 : ¬ (x = b ∧ y = x) := fun h' => hab h'.1
        simp [e2, e3, Ne.symm e2]
    · rw [ite_eq_right e1]
      by_cases e2 : x = b
      · subst e2
        rw [ite_eq_left rfl, hb, bcnt_append, bcnt_append, show binaryWatch a :: B' = [binaryWatch a] ++ B' from rfl,
          bcnt_append, bcnt_bw ha31]
        by_cases e3 : y = a
        · subst e3; simp [hab]; omega
        · simp [e3, Ne.symm e3, e1]
      · rw [ite_eq_right e2]; simp [e1, e2]
  apply h.binChange W hsz
  · intro x y ⟨w, hw, hwb, he⟩
    exact ⟨w, hsub x w hw, hwb, he⟩
  · intro x y
    have h1 := hcnt x y
    have h2 := hcnt y x
    have h3 := h.bcnt_symm x y
    show bcnt (({ t with watches := W } : Solver).watchesOf x).data.toList y =
      bcnt (({ t with watches := W } : Solver).watchesOf y).data.toList x
    by_cases e1 : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := e1
      simp [Ne.symm hab, hab] at h1 h2
      omega
    · by_cases e2 : x = b ∧ y = a
      · obtain ⟨rfl, rfl⟩ := e2
        simp [Ne.symm hab, hab] at h1 h2
        omega
      · have e1' : ¬ (y = b ∧ x = a) := fun h' => e1 ⟨h'.2, h'.1⟩
        have e2' : ¬ (y = a ∧ x = b) := fun h' => e2 ⟨h'.2, h'.1⟩
        simp only [e1, e2, e1', e2', ite_false, Nat.add_zero] at h1 h2
        omega
  · intro l hl w hw hwb
    exact h.occ l hl w (hsub l w hw) hwb
  · intro l hl
    rw [hwl]
    have e1 : l ≠ a := by intro e; rw [e] at hl; have := validLit_lt hva; omega
    have e2 : l ≠ b := by intro e; rw [e] at hl; have := validLit_lt hvb; omega
    rw [ite_eq_right e1, ite_eq_right e2]; exact h.hiw l hl
  · intro hc r hr hred x hx
    exact hlarge x _ (largeWatch_not_binary r) (h.conn hc r hr hred x hx)
  · exact hcov

/-- Removing a binary clause satisfied by a root literal. -/
theorem DI.elimBinSat {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {a b : Lit}
    (W : Array WVec) (hsz : W.size = t.watches.size) {A B A' B' : List UInt32}
    (hva : t.ValidLit a) (hvb : t.ValidLit b) (hab : a ≠ b)
    (ha : (t.watchesOf a).data.toList = A ++ binaryWatch b :: B) (hb : (t.watchesOf b).data.toList = A' ++ binaryWatch a :: B')
    (hWa : (W[a.toNat]!).data.toList = A ++ B) (hWb : (W[b.toNat]!).data.toList = A' ++ B')
    (hW : ∀ l : Lit, l ≠ a → l ≠ b → W[l.toNat]! = t.watches[l.toNat]!)
    (hsat : t.IsTrue a ∨ t.IsTrue b) : DI Φ S P conn { t with watches := W } := by
  apply h.elimBin W hsz hva hvb hab ha hb hWa hWb hW
  have hv30 : t.vars.toNat < 2 ^ 30 := h.shd.inv.ws.varsBound
  have ha31 : a.toNat < 2 ^ 31 := by have := validLit_lt hva; omega
  have hb31 : b.toNat < 2 ^ 31 := by have := validLit_lt hvb; omega
  refine h.cov.trans (TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y hy⟩) rfl rfl rfl)
  rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨x, y, hxy, rfl⟩
  · exact hτ.irr _ (Or.inl ⟨r, hr, hred, rfl⟩)
  · have hxy' : DBin t x y := (bv_bin t x y).mp hxy
    have hroot : ∀ z, t.IsTrue z → τ z = true := fun z hz => hτ.roots z ⟨hz, h.lvl0 hz⟩
    -- the clause is kept or it is the removed one
    by_cases hk : DBin { t with watches := W } x y
    · exact hτ.irr _ (Or.inr ⟨x, y, (bv_bin _ x y).mpr hk, rfl⟩)
    · obtain ⟨w, hw, hwb, he⟩ := hxy'
      have hrem : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        by_cases e1 : x = a
        · subst e1
          rw [ha] at hw
          simp only [List.mem_append, List.mem_cons] at hw
          rcases hw with hw | hw | hw
          · exact absurd ⟨w, by show w ∈ (W[x.toNat]!).data.toList; rw [hWa]; simp [hw], hwb, he⟩ hk
          · subst hw; rw [watchLit_binary b hb31] at he; exact Or.inl ⟨rfl, he.symm⟩
          · exact absurd ⟨w, by show w ∈ (W[x.toNat]!).data.toList; rw [hWa]; simp [hw], hwb, he⟩ hk
        · by_cases e2 : x = b
          · subst e2
            rw [hb] at hw
            simp only [List.mem_append, List.mem_cons] at hw
            rcases hw with hw | hw | hw
            · exact absurd ⟨w, by show w ∈ (W[x.toNat]!).data.toList; rw [hWb]; simp [hw], hwb, he⟩ hk
            · subst hw; rw [watchLit_binary a ha31] at he; exact Or.inr ⟨rfl, he.symm⟩
            · exact absurd ⟨w, by show w ∈ (W[x.toNat]!).data.toList; rw [hWb]; simp [hw], hwb, he⟩ hk
          · exact absurd ⟨w, by show w ∈ (W[x.toNat]!).data.toList; rw [hW x e1 e2]; exact hw, hwb, he⟩ hk
      rcases hrem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hsat with hs | hs
        · exact ⟨x, by simp, hroot x hs⟩
        · exact ⟨y, by simp, hroot y hs⟩
      · rcases hsat with hs | hs
        · exact ⟨y, by simp, hroot y hs⟩
        · exact ⟨x, by simp, hroot x hs⟩

/-! ### Shapes -/

theorem markRemovedLiteral_shape (s : Solver) (l : Lit) :
    s.markRemovedLiteral l = { s with flags := (s.markRemovedLiteral l).flags, stats := (s.markRemovedLiteral l).stats } := by
  unfold markRemovedLiteral
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- `t'` is `t` with other flags (the same `active`, `fixed` and `eliminated` bits) and statistics. -/
def FSOnly (t' t : Solver) : Prop :=
  ∃ f st, t' = { t with flags := f, stats := st } ∧ actF f = actF t.flags ∧ fxS f = fxS t.flags

theorem FSOnly.trans {a b c : Solver} (h1 : FSOnly a b) (h2 : FSOnly b c) : FSOnly a c := by
  obtain ⟨f, st, rfl, e1, e2⟩ := h1
  obtain ⟨f', st', rfl, e1', e2'⟩ := h2
  exact ⟨f, st, rfl, e1.trans e1', e2.trans e2'⟩

theorem markRemovedLiteral_fs (s : Solver) (l : Lit) : FSOnly (s.markRemovedLiteral l) s :=
  ⟨_, _, markRemovedLiteral_shape s l, actF_markRemovedLiteral s l, fxS_markRemovedLiteral s l⟩

theorem decClause_fs (s : Solver) (red bin : Bool) : FSOnly (s.decClause red bin) s := by
  refine ⟨s.flags, (s.decClause red bin).stats, ?_, rfl, rfl⟩
  unfold decClause; split
  · rfl
  · split <;> rfl

theorem deleteBinary_fs (s : Solver) (a b : Lit) : FSOnly (s.deleteBinary a b) s :=
  (decClause_fs _ false true).trans ((markRemovedLiteral_fs _ b).trans (markRemovedLiteral_fs s a))

theorem eliminateBinary_shape (s : Solver) (a b : Lit) :
    ∃ F St H, s.eliminateBinary a b =
      { s with watches := s.watches.modify b.toNat (removeFromVector · (binaryWatch a)), flags := F, stats := St,
               schedule := H } ∧ actF F = actF s.flags ∧ fxS F = fxS s.flags := by
  unfold eliminateBinary
  generalize hu : s.disconnectBinary b a = u
  have hu' : u = { s with watches := s.watches.modify b.toNat (removeFromVector · (binaryWatch a)) } := by
    rw [← hu]; rfl
  obtain ⟨f, st, d1, d2, d3⟩ := deleteBinary_fs u a b
  obtain ⟨hp, hS⟩ := updateAfterRemovingVariable_sched (u.deleteBinary a b) (IDX b)
  refine ⟨f, st, hp, ?_, ?_, ?_⟩
  · rw [hS, d1, hu']
  · rw [d2, hu']
  · rw [d3, hu']

end Bin

end Solver
end LeanKissat
