import LeanKissat.Proofs.SubstRound
import LeanKissat.Proofs.Walk

/-!
# `substitute_binaries`

After the loop the binary clauses are substituted and the large watches dropped; the units are
assigned and propagated over the substituted binary clauses (`units_B`), so that only
representatives get assigned; the deleted binary clauses only change flags and statistics.
-/

namespace LeanKissat
namespace Solver

section SB
variable {Φ : (Nat → Bool) → Prop}

theorem markRemovedLiteral_arena (s : Solver) (x : Lit) (A : Arena) :
    ({ s with arena := A } : Solver).markRemovedLiteral x = { s.markRemovedLiteral x with arena := A } := by
  unfold markRemovedLiteral
  simp only [show ({ s with arena := A } : Solver).varFlags = s.varFlags from rfl]
  split
  · rfl
  · split <;> rfl

theorem deleteBinary_arena (s : Solver) (a b : Lit) (A : Arena) :
    ({ s with arena := A } : Solver).deleteBinary a b = { s.deleteBinary a b with arena := A } := by
  unfold deleteBinary
  dsimp only
  rw [markRemovedLiteral_arena s a A, markRemovedLiteral_arena (s.markRemovedLiteral a) b A]
  unfold decClause
  simp only [ite_true]

theorem deleteBinary_sfr (s : Solver) (a b : Lit) : SFr (s.deleteBinary a b) s := by
  have h := strip_deleteBinary s a b
  have ha : (s.deleteBinary a b).arena = s.arena := by have := congrArg Solver.arena h; exact this
  have hw : (s.deleteBinary a b).watches = s.watches := by have := congrArg Solver.watches h; exact this
  exact sfr_of_stripX (stripX_of_strip h) ha hw (actF_deleteBinary s a b) (fxS_deleteBinary s a b)

/-- The deletions of `substitute_binaries`. -/
def dbFold (L : List (Lit × Lit)) (s : Solver) : Solver := L.foldl (fun s (p : Lit × Lit) => s.deleteBinary p.1 p.2) s

theorem dbFold_sfr : ∀ (L : List (Lit × Lit)) (s : Solver), SFr (dbFold L s) s := by
  intro L
  induction L with
  | nil => intro s; exact SFr.refl s
  | cons p L ih => intro s; exact (ih (s.deleteBinary p.1 p.2)).trans (deleteBinary_sfr s p.1 p.2)

theorem dbFold_arena : ∀ (L : List (Lit × Lit)) (s : Solver) (A : Arena),
    dbFold L { s with arena := A } = { dbFold L s with arena := A } := by
  intro L
  induction L with
  | nil => intro s A; rfl
  | cons p L ih =>
    intro s A
    show dbFold L (({ s with arena := A } : Solver).deleteBinary p.1 p.2) = { dbFold L (s.deleteBinary p.1 p.2) with arena := A }
    rw [deleteBinary_arena, ih]

theorem dbFold_sh (L : List (Lit × Lit)) (s : Solver) : dbFold L (sh s) = sh (dbFold L s) := by
  unfold sh
  rw [dbFold_arena, (dbFold_sfr L s).same.arena]

theorem dbFold_oor : ∀ (L : List (Lit × Lit)) (s : Solver), (dbFold L s).outOfResources = s.outOfResources := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons p L ih =>
    intro s
    show (dbFold L (s.deleteBinary p.1 p.2)).outOfResources = _
    rw [ih]; have := congrArg Solver.outOfResources (strip_deleteBinary s p.1 p.2); exact this

theorem dbFold_eq (deleted : Array (Lit × Lit)) (s : Solver) :
    deleted.foldl (fun s (lit, other) => s.deleteBinary lit other) s = dbFold deleted.toList s := by
  rw [← Array.foldl_toList]; rfl

theorem sh_of_arena {x : Solver} {A : Arena} (h : x.arena = A) : sh x = { x with arena := gAll A } := by
  rw [← h]; rfl

theorem sbW_zero (repr : Array UInt32) (W0 : Lit → List UInt32) (m : Lit) : sbW repr W0 0 m = W0 m := by
  unfold sbW; rw [ite_eq_right (Nat.not_lt_zero _)]

theorem mem_kun {repr : Array UInt32} {l : Lit} {W : List UInt32} {u : Lit} :
    u ∈ kun repr l W ↔ ∃ o ∈ binW W, rpA repr o = rpA repr l ∧ l < o ∧ u = rpA repr l := by
  unfold kun; rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, h⟩
    split at h
    · rename_i hc; simp at h; exact ⟨o, ho, hc.1, hc.2, h.symm⟩
    · simp at h
  · rintro ⟨o, ho, h1, h2, rfl⟩
    exact ⟨o, ho, by rw [ite_eq_left ⟨h1, h2⟩]⟩

theorem sb_allBinP {repr : Array UInt32} {n : Nat} {s0 X : Solver} (h : SBW repr n s0 X) (hn : n < 2 ^ 31)
    (hW : ∀ l, WordsOK (s0.watchesOf l).data.toList)
    (hB : ∀ a b, s0.BinWatched a b → a.toNat < n ∧ b.toNat < n)
    (hlt : ∀ l : Lit, l.toNat < n → (rpA repr l).toNat < n)
    (hidem : ∀ l : Lit, l.toNat < n → rpA repr (rpA repr l) = rpA repr l) :
    AllBinP X n (fun x => x.toNat < n ∧ rpA repr x = x) := by
  have hO : ∀ l : Lit, l.toNat < n → ∀ o ∈ binW (s0.watchesOf l).data.toList, o.toNat < n := by
    intro l _ o ho
    rw [← binOthers_parse _ (hW l), mem_binOthers] at ho
    exact (hB l o ho).2
  intro i hi w hw
  have hm : (UInt32.ofNat i).toNat < n := ofNat_lit_lt hn hi
  have e := h (UInt32.ofNat i)
  have hw' : w ∈ (X.watchesOf (UInt32.ofNat i)).data.toList := by
    show w ∈ (X.watches[(UInt32.ofNat i).toNat]!).data.toList
    rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; exact hw
  rw [e, sbW_eq _ _ _ hm, List.mem_map] at hw'
  obtain ⟨x, hx, rfl⟩ := hw'
  obtain ⟨l, hl, -, hx⟩ := mem_sbO.mp hx
  obtain ⟨o, ho, hk⟩ := mem_kO.mp hx
  obtain ⟨-, k2, -⟩ := keepO_rev hk
  have hon : o.toNat < n := hO _ (ofNat_lit_lt hn hl) o ho
  have hxn : x.toNat < n := by rw [← k2]; exact hlt o hon
  refine ⟨binary_is_binary x (by omega), ?_⟩
  rw [watchLit_binary x (by omega)]
  exact ⟨hxn, by rw [← k2]; exact hidem o hon⟩

/-- The large clauses of a state: well-formed, implied and of variables that are not
  never-activated. -/
structure LargeOK (Φ : (Nat → Bool) → Prop) (s : Solver) : Prop where
  live : ∀ r, s.LiveRef r → 3 ≤ (s.arena.size r).toNat ∧ (s.clauseL r).Nodup ∧ ∀ x ∈ s.clauseL r, s.ValidLit x
  db : ∀ r, s.LiveRef r → Implied Φ (s.clauseL r)
  act : ∀ r, s.LiveRef r → ∀ x ∈ s.clauseL r, nvF s.flags s.asg (IDX x).toNat = false
  xl : XL s

theorem LargeOK.of_searchInv {s : Solver} (h : SearchInv Φ s) : LargeOK Φ s := by
  refine ⟨fun r hr => ?_, fun r hr => h.inv.db _ (Or.inl ⟨r, hr, rfl⟩),
    fun r hr x hx => h.act.db _ (Or.inl ⟨r, hr, rfl⟩) x hx ((h.inv.ws.live r hr).2.2.2.2.2.2 x hx), XL.of_xinv h.x⟩
  obtain ⟨a1, a2, -, -, -, -, a7⟩ := h.inv.ws.live r hr
  exact ⟨a1, a2, a7⟩

theorem LargeOK.of_bst {s : Solver} (h : BSt Φ s) : LargeOK Φ s := ⟨h.live, h.db, h.act, h.xl⟩

theorem LargeOK.mono {s t : Solver} (h : LargeOK Φ s) (ha : t.arena = s.arena) (hv : t.vars = s.vars)
    (hN : NSame s.flags s.asg t.flags t.asg s.vars.toNat) (hk : LKey t = LKey s) : LargeOK Φ t := by
  have hlive : ∀ r, t.LiveRef r ↔ s.LiveRef r := fun r => by unfold LiveRef refsL; rw [ha]
  have hcl : ∀ r, t.clauseL r = s.clauseL r := fun r => by unfold clauseL; rw [ha]
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr x hx => ?_, h.xl.congr ha hk⟩
  · obtain ⟨a1, a2, a3⟩ := h.live r ((hlive r).mp hr)
    refine ⟨by rw [ha]; exact a1, by rw [hcl]; exact a2, fun x hx => ?_⟩
    rw [hcl] at hx; have := a3 x hx; unfold ValidLit at this ⊢; rw [hv]; exact this
  · rw [hcl]; exact h.db r ((hlive r).mp hr)
  · rw [hcl] at hx
    have hv' := (h.live r ((hlive r).mp hr)).2.2 x hx
    rw [hN _ hv']; exact h.act r ((hlive r).mp hr) x hx

theorem getElem!_of_mem {a : Array Lit} {u : Lit} (h : u ∈ a.toList) : ∃ j < a.size, a[j]! = u := by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
  refine ⟨j, by simpa using hj, ?_⟩
  rw [getElem!_pos a j (by simpa using hj)]; simpa using e

/-- `substitute_binaries` from a state with the search invariants (`A` its arena) or with binary
  watches only (`A` the arena without large clauses). -/
theorem sb_spec {s1 : Solver} {A : Arena} {repr : Array UInt32}
    (hY : SearchInv Φ { s1 with arena := A }) (hrefY : A.chain 0 A.sizeWards = s1.arena.chain 0 s1.arena.sizeWards)
    (hlay : s1.arena.Layout) (hl0 : s1.level = 0) (hp : s1.propagate = s1.trailL.length)
    (hR : RepOK Φ s1 (2 * s1.vars.toNat) repr) (hinc : s1.inconsistent = false)
    (hG : ∀ l b r, WEntry.large b r ∈ s1.entries l → ¬ l.toNat < 2 * s1.vars.toNat →
      r ∈ s1.refsL ∧ s1.arena.garbage r = true)
    (hL : LargeOK Φ s1) :
    ((s1.substituteBinariesG repr).inconsistent = true → (¬ ∃ β, Φ β) ∧ (s1.substituteBinariesG repr).level = 0) ∧
    ((s1.substituteBinariesG repr).inconsistent = false →
      BSt Φ (s1.substituteBinariesG repr) ∧ (s1.substituteBinariesG repr).arena = s1.arena ∧
      (s1.substituteBinariesG repr).vars = s1.vars ∧ (s1.substituteBinariesG repr).outOfResources = s1.outOfResources ∧
      (∀ a b, (s1.substituteBinariesG repr).BinWatched a b ↔ a.toNat < 2 * s1.vars.toNat ∧
        ∃ l o, s1.BinWatched l o ∧ rpA repr l = a ∧ keepO repr l o = some b) ∧
      (∀ l o, s1.BinWatched l o → rpA repr o = rpA repr l → (s1.substituteBinariesG repr).RootTrue (rpA repr l)) ∧
      (∀ x, s1.RootTrue x → (s1.substituteBinariesG repr).RootTrue x) ∧
      AsgExt (fun x => x.toNat < 2 * s1.vars.toNat ∧ rpA repr x = x) s1.asg (s1.substituteBinariesG repr).asg ∧
      NSame s1.flags s1.asg (s1.substituteBinariesG repr).flags (s1.substituteBinariesG repr).asg s1.vars.toNat ∧
      IMap (s1.substituteBinariesG repr) s1 ∧ (s1.substituteBinariesG repr).exportMap = s1.exportMap) := by
  have hws := hY.inv.ws
  have hn31 : 2 * s1.vars.toNat < 2 ^ 31 := by have := hws.varsBound; simp only at this; omega
  have hev : (2 * s1.vars.toNat) % 2 = 0 := by omega
  have hW : ∀ l, WordsOK (s1.watchesOf l).data.toList := hws.words
  have hBY : ∀ a b, s1.BinWatched a b → s1.BinWatched b a ∧ a.toNat < 2 * s1.vars.toNat ∧
      b.toNat < 2 * s1.vars.toNat := by
    intro a b hab
    obtain ⟨h1, h2, h3, -⟩ := hws.bin a b hab
    exact ⟨h1, validLit_lt h2, validLit_lt h3⟩
  have hB : ∀ a b, s1.BinWatched a b → a.toNat < 2 * s1.vars.toNat ∧ b.toNat < 2 * s1.vars.toNat :=
    fun a b h => (hBY a b h).2
  unfold substituteBinariesG
  rw [ite_eq_right (by simp [hinc])]
  dsimp only
  obtain ⟨L1, L2, L3, L4⟩ := sbLoop_spec repr (2 * s1.vars.toNat) hn31 s1 hR.lt hR.le hws.watchesSize 0 s1 #[] #[]
    (Nat.zero_le _) rfl rfl (fun m => (sbW_zero repr (fun l => (s1.watchesOf l).data.toList) m).symm)
  generalize sbLoop repr (2 * s1.vars.toNat) 0 s1 #[] #[] = L at L1 L2 L3 L4
  obtain ⟨X, units, deleted⟩ := L
  simp only at L1 L2 L3 L4 ⊢
  obtain ⟨W, rfl⟩ : ∃ W, X = { s1 with watches := W } := ⟨_, L1⟩
  have hSBW : SBW repr (2 * s1.vars.toNat) s1 { s1 with watches := W } := L3
  have hsz : W.size = s1.watches.size := L2
  have hSI := sb_searchInv hY hl0 hp hlay hrefY rfl hR hsz hSBW
  -- the units
  have hunits : ∀ u ∈ units.toList, ∃ l o, s1.BinWatched l o ∧ rpA repr o = rpA repr l ∧ l < o ∧
      u = rpA repr l := by
    intro u hu
    rw [L4] at hu
    simp only [List.nil_append, List.mem_flatMap] at hu
    obtain ⟨l, -, hu⟩ := hu
    obtain ⟨o, ho, h1, h2, rfl⟩ := mem_kun.mp hu
    refine ⟨UInt32.ofNat l, o, ?_, h1, h2, rfl⟩
    rw [← binOthers_parse _ (hW _), mem_binOthers] at ho; exact ho
  have hUP : ∀ u ∈ units.toList, Implied Φ [u] ∧ u.toNat < 2 * s1.vars.toNat ∧
      nvF s1.flags s1.asg (IDX u).toNat = false ∧ rpA repr u = u := by
    intro u hu
    obtain ⟨l, o, hlo, he, -, rfl⟩ := hunits u hu
    obtain ⟨hl, ho⟩ := hB l o hlo
    have hI := hY.inv.db [l, o] (Or.inr ⟨l, o, hlo, rfl⟩)
    have h2 := implied_equiv hI (hR.equiv l hl) (show Equiv Φ o (rpA repr l) by rw [← he]; exact hR.equiv o ho)
    refine ⟨fun β hβ => ?_, hR.lt l hl, ?_, hR.idem l hl⟩
    · obtain ⟨x, hx, hv⟩ := h2 β hβ
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
      subst hx; exact ⟨_, by simp, hv⟩
    · by_cases e : rpA repr l = l
      · rw [e]; exact hY.act.db [l, o] (Or.inr ⟨l, o, hlo, rfl⟩) l (by simp) (hws.bin l o hlo).2.1
      · exact hR.nv l hl e
  have hU : UnitsOK' Φ (sh { s1 with watches := W }) units units.size := by
    intro j hj
    have hm : units[j]! ∈ units.toList := by rw [getElem!_pos units j hj]; exact Array.getElem_mem_toList hj
    obtain ⟨u1, u2, u3, -⟩ := hUP _ hm
    exact ⟨u1, by unfold ValidLit; rw [IDX_toNat]; simp only [sh]; omega, u3⟩
  have hk : ∀ j < units.size, units[j]!.toNat < 2 * s1.vars.toNat := by
    intro j hj
    have hm : units[j]! ∈ units.toList := by rw [getElem!_pos units j hj]; exact Array.getElem_mem_toList hj
    exact (hUP _ hm).2.1
  have hb : AllBin ({ s1 with watches := W } : Solver) (2 * s1.vars.toNat) := sb_allBin hSBW hn31 hW hB hR.lt
  obtain ⟨A1, A2, A3, A4, A5, A6⟩ := units_B (s := { s1 with watches := W }) hSI hb hl0 hp units units.size hU hk
  have hT := substituteUnitsLoop_trace units (n := 2 * s1.vars.toNat) hev
    (P := fun x => x.toNat < 2 * s1.vars.toNat ∧ rpA repr x = x) (fun _ h => h.1) units.size
    { s1 with watches := W } (sb_allBinP hSBW hn31 hW hB hR.lt hR.idem)
    (trailV_of (Y := sh { s1 with watches := W }) hSI.inv) hSI.inv.ws.delayed
    (fun j hj => by
      have hm : units[j]! ∈ units.toList := by rw [getElem!_pos units j hj]; exact Array.getElem_mem_toList hj
      exact ⟨(hUP _ hm).2.1, (hUP _ hm).2.2.2⟩) hl0
  unfold substituteUnitsG
  rw [dbFold_eq]
  generalize hX2 : substituteUnitsLoopG units units.size { s1 with watches := W } = X2 at A1 A2 A3 A4 A5 A6 hT
  have hF := dbFold_sfr deleted.toList X2
  have hoor3 := dbFold_oor deleted.toList X2
  have hshF : sh (dbFold deleted.toList X2) = dbFold deleted.toList (sh X2) := by
    exact (dbFold_sh _ _).symm
  have hFs : SFr (sh (dbFold deleted.toList X2)) (sh X2) := by rw [hshF]; exact dbFold_sfr _ _
  generalize dbFold deleted.toList X2 = X3 at hF hshF hFs hoor3
  have hinc3 : X3.inconsistent = X2.inconsistent := Flg.inconsistent hF.flg
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · rw [hinc3] at hi
    exact ⟨(A5 hi).1, by rw [hF.same.level]; exact (A5 hi).2⟩
  rw [hinc3] at hi
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := A6 hi
  obtain ⟨t1, t2, t3⟩ := hT hi
  have ea : X3.arena = s1.arena := by rw [hF.same.arena, A1]
  have ev : X3.vars = s1.vars := by rw [hF.same.vars, w5]
  have eas : X3.asg = X2.asg := hF.same.asg
  have eW : X3.watches = X2.watches := hF.same.watches
  have hk3 : LKey X3 = LKey s1 := by rw [hF.li, ← hX2, substituteUnitsLoop_lkey]
  have hN3 : NSame s1.flags s1.asg X3.flags X3.asg s1.vars.toNat := by
    intro v hv; unfold nvF; rw [hF.act, eas]; exact w7 v hv
  have hbins : ∀ a b, X3.BinWatched a b ↔ ({ s1 with watches := W } : Solver).BinWatched a b := by
    intro a b
    have : X3.BinWatched a b ↔ X2.BinWatched a b := by unfold BinWatched entries watchesOf; rw [eW]
    exact this.trans (w8 a b)
  have hroot : ∀ x, X2.RootTrue x → X3.RootTrue x := fun x h => by
    unfold RootTrue IsTrue lvl at h ⊢; rw [eas]; exact h
  refine ⟨⟨hFs.searchInv w1, by rw [ea]; exact hlay, by rw [hF.same.level]; exact w4,
    by rw [hF.same.propagate, w2]; unfold trailL; rw [eas], ?_, fun l b r hm => ?_, ?_, ?_, ?_, ?_⟩,
    ea, ev, by rw [hoor3, w6], fun a b => (hbins a b).trans (sb_binWatched hSBW hn31 hW hB hR.lt a b),
    fun l o hlo he => ?_, fun x hx => hroot x (w3.mono.roots x hx), by rw [eas]; exact t2, hN3,
    ⟨by rw [Flg.importLit hF.flg]; exact w3.imap.1, by rw [Flg.importBits hF.flg]; exact w3.imap.2.1,
      by rw [Flg.extend hF.flg]; exact w3.imap.2.2⟩, by rw [Flg.exportMap hF.flg, w10]⟩
  · intro i hi'; rw [eW]; rw [ev] at hi' ⊢; exact A2 i hi'
  · by_cases hlt : l.toNat < 2 * X3.vars.toNat
    · have hb3 : AllBin X3 (2 * X3.vars.toNat) := by intro i hi'; rw [eW]; rw [ev] at hi' ⊢; exact A2 i hi'
      obtain ⟨o, ho⟩ := AllBin.entries hb3 hlt _ hm; cases ho
    · rw [ev] at hlt
      have e1 : X3.entries l = ({ s1 with watches := W } : Solver).entries l := by
        unfold entries watchesOf; rw [eW, t3 _ (by omega)]
      rw [e1, sb_entries_ge hSBW hlt] at hm
      obtain ⟨g1, g2⟩ := hG l b r hm hlt
      exact ⟨by unfold refsL; rw [ea]; exact g1, by rw [ea]; exact g2⟩
  · exact (hL.mono ea ev hN3 hk3).live
  · exact (hL.mono ea ev hN3 hk3).db
  · exact (hL.mono ea ev hN3 hk3).act
  · exact (hL.mono ea ev hN3 hk3).xl
  · -- the unit of a binary clause with equal representatives
    have hmem : rpA repr l ∈ units.toList := by
      rw [L4]
      simp only [List.nil_append, List.mem_flatMap, List.mem_range']
      obtain ⟨hl, ho⟩ := hB l o hlo
      have hne : l ≠ o := (hws.bin l o hlo).2.2.2
      rcases Nat.lt_or_gt_of_ne (fun e => hne (UInt32.toNat_inj.mp e)) with hlt | hlt
      · refine ⟨l.toNat, ⟨l.toNat, by omega, by omega⟩, ?_⟩
        rw [show UInt32.ofNat l.toNat = l by simp]
        exact mem_kun.mpr ⟨o, by rw [← binOthers_parse _ (hW _), mem_binOthers]; exact hlo, he,
          UInt32.lt_iff_toNat_lt.mpr hlt, rfl⟩
      · refine ⟨o.toNat, ⟨o.toNat, by omega, by omega⟩, ?_⟩
        rw [show UInt32.ofNat o.toNat = o by simp]
        exact mem_kun.mpr ⟨l, by rw [← binOthers_parse _ (hW _), mem_binOthers]; exact (hBY l o hlo).1, he.symm,
          UInt32.lt_iff_toNat_lt.mpr hlt, he.symm⟩
    obtain ⟨j, hj, e⟩ := getElem!_of_mem hmem
    rw [← e]; exact hroot _ (w9 j hj)

end SB

end Solver
end LeanKissat
