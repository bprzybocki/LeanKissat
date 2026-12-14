import LeanKissat.Proofs.ElimResolve

/-!
# Adding the resolvents in dense mode

`DI.addLarge`: a new irredundant large clause (allocated and connected, `new_large_clause` in dense
mode) keeps the invariant of dense mode; `DI.addBin`: a new binary clause (`new_binary_clause`).
-/

namespace LeanKissat
namespace Solver

section Add
variable {Φ : (Nat → Bool) → Prop}

/-- Replacing the arena of a state without live clauses and large watches by another arena without
  live clauses and with more clauses. -/
theorem SearchInv.of_arena {Y : Solver} (hY : SearchInv Φ Y) (hl0 : Y.level = 0)
    (hnoL : ∀ l b r, WEntry.large b r ∉ Y.entries l) (A : Arena) (hlay : A.Layout)
    (hnl : ∀ r, ¬ ({ Y with arena := A } : Solver).LiveRef r)
    (hrefs : ∀ r ∈ Y.refsL, r ∈ ({ Y with arena := A } : Solver).refsL) :
    SearchInv Φ { Y with arena := A } := by
  have hW := hY.inv.ws
  refine searchInv_bin' hY hl0 rfl hlay hnl ?_ (fun l => hW.words l) (fun l b r hm => absurd hm (hnoL l b r))
    (fun a b hab => hW.bin a b hab) (Nat.le_refl _) (fun a b => hW.binCnt a b)
    (fun a b hab => hY.inv.db [a, b] (Or.inr ⟨a, b, hab, rfl⟩))
    (fun a b hab => ?_) (fun a b hab => hY.invS [a, b] (Or.inr ⟨a, b, hab, rfl⟩)) (fun l hl => hW.high l hl)
    (hY.x.fr.bnd.imp id (hrefs _)) (fun a b hab => hY.x.btaut a b hab)
  · intro i hi hne; exact hrefs _ (hY.ll i hi hne)
  · have hd := hY.act.db [a, b] (Or.inr ⟨a, b, hab, rfl⟩)
    obtain ⟨-, k2, k3, -⟩ := hW.bin a b hab
    exact ⟨hd a (by simp) k2, hd b (by simp) k3⟩

/-- Setting `last_irredundant` keeps the search invariants with the database facts. -/
theorem SearchInv.setLi {s : Solver} (hs : SearchInv Φ s) (b : Ref) (hx : XInv { s with lastIrredundant := b }) :
    SearchInv Φ { s with lastIrredundant := b } := by
  have hsame : Same { s with lastIrredundant := b } s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hsame.sinv hs.inv, fun c hc => hs.invS c hc, fun i b hb => hs.clean i b hb, hs.clauseEmpty,
    hs.incons, hs.watching, hs.imp.congr rfl rfl rfl rfl, hs.marks, hs.ll,
    hs.act.of_dec rfl rfl rfl (fun _ => Iff.rfl) (DecStep.of_eq rfl rfl rfl) rfl rfl, hx, hs.levelsEmpty, hs.shrinkEmpty, hs.anaEmpty, hs.cap⟩

theorem dsh_noLarge (t : Solver) (l b : Lit) (r : Ref) : WEntry.large b r ∉ (dsh t).entries l := by
  rw [dsh_entries]; intro hm
  obtain ⟨w, -, e⟩ := List.mem_map.mp hm; cases e

theorem gAll_noLive {a : Arena} (hl : a.Layout) (s : Solver) (ha : s.arena = gAll a) (r : Ref) : ¬ s.LiveRef r := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, hch, hg⟩ := gAll_spec a hl
  have : r ∈ a.chain 0 a.sizeWards := by
    have := h1; unfold refsL at this; rw [ha, hch] at this; exact this
  rw [ha, hg r this] at h2; simp at h2

theorem ref_lt_sizeWards {a : Arena} (hl : a.Layout) {x : Ref} (hx : x ∈ a.chain 0 a.sizeWards) :
    x.toNat < a.sizeWards := by
  have h1 := hl.mem_bounds hx
  have h2 := Arena.wardsOfClause_pos (a.ext x)
  omega

/-- The allocation of a new irredundant clause in dense mode (not yet connected). -/
theorem DI.alloc {S : Solver → Prop} {P : Nat} {t : Solver} (h : DI Φ S P false t)
    {lits : U32Vec} (h3 : 3 ≤ lits.size) (hnd : lits.view.Nodup) (hv : ∀ x ∈ lits.view, t.ValidLit x)
    (himp : Implied Φ lits.view) (htaut : NoTaut lits.view)
    (hgood : DGoodL t P lits.view)
    (hact : ∀ x ∈ lits.view, nvF t.flags t.asg (IDX x).toNat = false)
    {r : Ref} {b : Arena} (ha : t.arena.allocate false 0 lits = (some r, b)) :
    DI Φ S P false { t with arena := b, lastIrredundant := r } ∧
    ({ t with arena := b, lastIrredundant := r } : Solver).LiveRef r ∧
    b.redundant r = false ∧ ({ t with arena := b, lastIrredundant := r } : Solver).clauseL r = lits.view ∧
    (∀ x, ({ t with arena := b, lastIrredundant := r } : Solver).LiveRef x ↔ t.LiveRef x ∨ x = r) ∧
    (∀ x ∈ t.refsL, b.litsL x = t.arena.litsL x ∧ b.redundant x = t.arena.redundant x ∧
      b.garbage x = t.arena.garbage x) ∧
    b.chain 0 b.sizeWards = t.refsL ++ [r] := by
  have hlay := h.lay
  have hW := h.shd.inv.ws
  have hn32 : lits.size < 2 ^ 32 := by
    have := nodup_valid_length hW lits.view hnd (fun x hx => hv x hx); simpa using this
  obtain ⟨hA, hlayb, hch⟩ := Arena.allocate_layout hlay ha hn32
  have hold : ∀ x ∈ t.refsL, b.litsL x = t.arena.litsL x ∧ b.redundant x = t.arena.redundant x ∧
      b.garbage x = t.arena.garbage x := fun x hx =>
    ⟨hA.litsL_old hlay hx, redundant_of_word0 (hA.oldReads hlay hx).1, garbage_of_word0 (hA.oldReads hlay hx).1⟩
  have hgr : b.garbage r = false := hA.newFlags.2
  have hrr : b.redundant r = false := by
    unfold Arena.redundant Arena.flag; rw [hA.word0]; decide
  have hsz : (b.size r).toNat = lits.size := by rw [hA.size, UInt32.toNat_ofNat_of_lt' hn32]
  generalize hX : ({ t with arena := b, lastIrredundant := r } : Solver) = X
  have eXa : X.arena = b := by rw [← hX]
  have eXr : X.refsL = t.refsL ++ [r] := by unfold refsL; rw [eXa]; exact hch
  have hrnot : r ∉ t.refsL := fun hm => hA.ref_not_old hlay hm rfl
  have hlive : ∀ x, X.LiveRef x ↔ t.LiveRef x ∨ x = r := by
    intro x
    unfold LiveRef
    rw [eXr, eXa, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨hx | rfl, hg⟩
      · exact Or.inl ⟨hx, by rw [← (hold x hx).2.2]; exact hg⟩
      · exact Or.inr rfl
    · rintro (⟨hx, hg⟩ | rfl)
      · exact ⟨Or.inl hx, by rw [(hold x hx).2.2]; exact hg⟩
      · exact ⟨Or.inr rfl, hgr⟩
  have hclr : X.clauseL r = lits.view := by rw [clauseL_eq_litsL, eXa]; exact hA.litsL_new hn32
  have hclo : ∀ x ∈ t.refsL, X.clauseL x = t.clauseL x := fun x hx => by
    rw [clauseL_eq_litsL, clauseL_eq_litsL, eXa]; exact (hold x hx).1
  have hredo : ∀ x ∈ t.refsL, X.arena.redundant x = t.arena.redundant x := fun x hx => by
    rw [eXa]; exact (hold x hx).2.1
  have hgo : ∀ x ∈ t.refsL, X.arena.garbage x = t.arena.garbage x := fun x hx => by
    rw [eXa]; exact (hold x hx).2.2
  have eXw : X.watches = t.watches := by rw [← hX]
  have eXasg : X.asg = t.asg := by rw [← hX]
  have eXv : X.vars = t.vars := by rw [← hX]
  have eXf : X.flags = t.flags := by rw [← hX]
  have eXo : ∀ l, X.watchesOf l = t.watchesOf l := fun l => by unfold watchesOf; rw [eXw]
  have eXT : ∀ y, X.IsTrue y ↔ t.IsTrue y := fun y => by unfold IsTrue; rw [eXasg]
  have eXF : ∀ y, X.IsFalse y ↔ t.IsFalse y := fun y => by unfold IsFalse; rw [eXasg]
  have eXtr : X.trailL = t.trailL := by unfold trailL; rw [eXasg]
  have eXD : ∀ a c, DBin X a c ↔ DBin t a c := fun a c => by unfold DBin; rw [eXo]
  have hr31 : r.toNat < 2 ^ 31 := ref_lt_of_mem hlayb (by rw [hch]; simp)
  have hmem0 : ∃ y, y ∈ lits.view := ⟨lits.get! 0, U32Vec.get!_mem_view _ _ (by omega)⟩
  -- the shadow
  have hshd : SearchInv Φ (dsh X) := by
    have hY : SearchInv Φ ({ dsh t with lastIrredundant := r } : Solver) :=
      h.shd.setLi r (XInv.of_noLive h.shd.x rfl (gAll_noLive h.lay _ rfl) h.shd.x.fr.bnd)
    have hgl := gAll_spec b hlayb
    have hT := SearchInv.of_arena hY h.level (fun l c x => dsh_noLarge t l c x) (gAll b) hgl.2.1
      (gAll_noLive hlayb _ rfl) (fun x hx => by
        have hx' : x ∈ t.refsL := by
          have := hx; unfold refsL dsh at this; dsimp only at this
          rw [(gAll_spec t.arena hlay).2.2.1] at this; exact this
        show x ∈ (gAll b).chain 0 (gAll b).sizeWards
        rw [hgl.2.2.1, hch]; exact List.mem_append_left _ hx')
    have e : dsh X = { ({ dsh t with lastIrredundant := r } : Solver) with arena := gAll b } := by
      rw [← hX]; rfl
    rw [e]; exact hT
  refine ⟨⟨hshd, by rw [eXa]; exact hlayb, by rw [← hX]; exact h.level, by rw [← hX]; exact h.incons,
    by rw [← hX]; exact h.dense, by rw [← hX]; exact h.p0, fun e => absurd e (by simp), ?_, ?_, ?_, ?_, ?_, ?_,
    fun e => absurd e (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (hlive r).mpr (Or.inr rfl), hrr, hclr, hlive, hold, hch⟩
  · -- occ
    intro l hl w hw hb
    rw [eXv] at hl; rw [eXo] at hw
    obtain ⟨k1, k2, k3⟩ := h.occ l hl w hw hb
    refine ⟨by rw [eXr]; exact List.mem_append_left _ k1, by rw [hredo _ k1]; exact k2, fun hg => ?_⟩
    rw [hgo _ k1] at hg; rw [hclo _ k1]; exact k3 hg
  · intro l hl; rw [eXv] at hl; rw [eXo]; exact h.hiw l hl
  · -- live
    intro x hx
    rcases (hlive x).mp hx with hx | rfl
    · obtain ⟨l1, l2, l3⟩ := h.live x hx
      have hs : X.arena.size x = t.arena.size x := by rw [eXa]; exact (hA.oldReads hlay hx.1).2.1
      refine ⟨by rw [hs]; exact l1, by rw [hclo x hx.1]; exact l2, fun y hy => ?_⟩
      rw [hclo x hx.1] at hy; unfold ValidLit; rw [eXv]; exact l3 y hy
    · refine ⟨by rw [eXa, hsz]; exact h3, by rw [hclr]; exact hnd, fun y hy => ?_⟩
      rw [hclr] at hy; unfold ValidLit; rw [eXv]; exact hv y hy
  · -- db
    intro x hx
    rcases (hlive x).mp hx with hx | rfl
    · rw [hclo x hx.1]; exact h.db x hx
    · rw [hclr]; exact himp
  · -- act
    intro x hx hred y hy
    rw [eXf, eXasg]
    rcases (hlive x).mp hx with hx | rfl
    · rw [hclo x hx.1] at hy; rw [hredo x hx.1] at hred; exact h.act x hx hred y hy
    · rw [hclr] at hy; exact hact y hy
  · -- ract
    intro x hx y hy
    rw [eXf, eXasg]
    rcases (hlive x).mp hx with hx | rfl
    · rw [hclo x hx.1] at hy; exact h.ract x hx y hy
    · rw [hclr] at hy; exact Or.inl (hact y hy)
  · -- good
    intro x hx hred
    rcases (hlive x).mp hx with hx | rfl
    · rw [hredo x hx.1] at hred
      exact (h.good x hx hred).transfer (hclo x hx.1) eXT eXF eXtr
    · rcases hgood with ⟨y, hy, hyt⟩ | ⟨y, hy, z, hz, hyz, hny, hnz⟩ | ⟨y, hy, p, hp, hpe⟩
      · exact Or.inl ⟨y, by rw [hclr]; exact hy, (eXT y).mpr hyt⟩
      · exact Or.inr (Or.inl ⟨y, by rw [hclr]; exact hy, z, by rw [hclr]; exact hz, hyz,
          fun e => hny ((eXF y).mp e), fun e => hnz ((eXF z).mp e)⟩)
      · exact Or.inr (Or.inr ⟨y, by rw [hclr]; exact hy, p, hp, by rw [eXtr]; exact hpe⟩)
  · -- red
    intro x hx hred
    rcases (hlive x).mp hx with hx | rfl
    · rw [hredo x hx.1] at hred
      have hs3 := (h.live x hx).1
      have hl01 : ∀ i, i < (t.arena.size x).toNat → X.arena.lit x i = t.arena.lit x i := fun i hi => by
        rw [eXa]; exact (hA.oldReads hlay hx.1).2.2.2 i hi
      have hFF : ∀ y, FF X y ↔ FF t y := fun y => by unfold FF; rw [eXF, eXtr]
      rcases h.red x hx hred with ⟨y, hy, hyt⟩ | hn
      · exact Or.inl ⟨y, by rw [hclo x hx.1]; exact hy, (eXT y).mpr hyt⟩
      · refine Or.inr ?_
        rw [hl01 0 (by omega), hl01 1 (by omega), hFF, hFF]; exact hn
    · rw [eXa, hrr] at hred; exact absurd hred (by simp)
  · -- cov
    refine h.cov.trans (TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => hτ.irr d ?_, fun y hy => hτ.roots y ?_⟩)
      (by rw [← hX]; rfl) (by rw [← hX]; rfl) (by rw [← hX]; rfl))
    · rcases hd with ⟨x, hx, hred, rfl⟩ | ⟨a, c, hac, rfl⟩
      · refine Or.inl ⟨x, (hlive x).mpr (Or.inl hx), ?_, ?_⟩
        · show X.arena.redundant x = false; rw [hredo x hx.1]; exact hred
        · show t.clauseL x = X.clauseL x; rw [hclo x hx.1]
      · refine Or.inr ⟨a, c, ?_, rfl⟩
        have : (bv X) = { bv t with arena := X.arena, lastIrredundant := X.lastIrredundant } := by
          rw [← hX]; rfl
        rw [this]; exact hac
    · have e1 : (bv X).asg = (bv t).asg := by show X.asg = t.asg; exact eXasg
      unfold RootTrue IsTrue lvl at hy ⊢; rw [e1]; exact hy
  · -- li
    intro x hx hred
    have hli : X.lastIrredundant = r := by rw [← hX]
    rw [hli]
    refine Or.inl ⟨fun e => by rw [e] at hr31; exact absurd hr31 (by decide), ?_⟩
    rcases (hlive x).mp hx with hx | rfl
    · have := ref_lt_sizeWards hlay hx.1
      rw [← hA.ref] at this
      exact UInt32.le_iff_toNat_le.mpr (by omega)
    · exact UInt32.le_refl _
  · -- fr: the new clause is irredundant
    intro x hx hred
    rw [show X.firstReducible = t.firstReducible by rw [← hX]]
    rcases (hlive x).mp hx with hx | rfl
    · exact h.fr x hx (by rw [← hredo x hx.1]; exact hred)
    · rw [eXa, hrr] at hred; exact absurd hred (by simp)
  · -- taut
    intro x hx
    rcases (hlive x).mp hx with hx | rfl
    · rw [hclo x hx.1]; exact h.taut x hx
    · rw [hclr]; exact htaut
  · intro a c hac; exact h.btaut a c ((eXD a c).mp hac)
  · -- no reason bit: the old clauses keep theirs, the new one has none
    intro x hx
    rw [eXa]
    rcases (hlive x).mp hx with hx | rfl
    · unfold Arena.reason Arena.flag; rw [(hA.oldReads hlay hx.1).1]; exact h.rclr x hx
    · exact hA.newReason


/-! ### Connecting the new clause -/

/-- The occurrence of `ref` pushed on the list of its literal `i`. -/
def cwStep (a : Arena) (ref : Ref) (W : Array WVec) (i : Nat) : Array WVec :=
  W.modify (a.lit ref i).toNat (·.push (largeWatch ref))

theorem connectClause_eq (s : Solver) (ref : Ref) :
    s.connectClause ref =
      { s with watches := (List.range (s.arena.size ref).toNat).foldl (cwStep s.arena ref) s.watches } := by
  have H := forIn_range_all (β := Solver)
    (fun j t => t = { s with watches := (List.range j).foldl (cwStep s.arena ref) s.watches })
    (s.arena.size ref).toNat (fun i u => ForInStep.yield (u.connectLiteral (u.arena.lit ref i) ref))
    (fun j t _ ht => ⟨_, rfl, by rw [ht, List.range_succ, List.foldl_append]; rfl⟩) s rfl
  unfold connectClause
  exact H

theorem newLargeClause_dense (s : Solver) (lits : U32Vec) {b : Arena} {r : Ref}
    (h : s.arena.allocate false 0 lits = (some r, b)) (hw : s.watching = false) :
    s.newLargeClause false false 0 lits =
      (r, ({ ((({ s with arena := b } : Solver).connectClause r).markAddedLiterals lits.toArray) with
        lastIrredundant := r } : Solver).incClause false false false) := by
  unfold newLargeClause
  simp only [h]
  simp only [hw, Bool.false_eq_true, ite_false]

theorem DI.withConn {S : Solver → Prop} {P : Nat} {t : Solver} (h : DI Φ S P false t) (hP : P = t.propagate)
    (hc : ∀ r, t.LiveRef r → t.arena.redundant r = false → ∀ x ∈ t.clauseL r,
      largeWatch r ∈ (t.watchesOf x).data.toList) : DI Φ S P true t :=
  ⟨h.shd, h.lay, h.level, h.incons, h.dense, h.p0, fun _ => hP, h.occ, h.hiw, h.live, h.db, h.act, h.ract,
    fun _ => hc, h.good, h.red, h.cov, h.li, h.fr, h.taut, h.btaut, h.rclr⟩

/-- A new irredundant large clause in dense mode (`new_large_clause` with `watching = false`)
  keeps the invariant of dense mode. -/
theorem DI.addLarge {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t)
    {lits : U32Vec} (h3 : 3 ≤ lits.size) (hnd : lits.view.Nodup) (hv : ∀ x ∈ lits.view, t.ValidLit x)
    (himp : Implied Φ lits.view) (htaut : NoTaut lits.view)
    (hgood : DGoodL t P lits.view)
    (hact : ∀ x ∈ lits.view, nvF t.flags t.asg (IDX x).toNat = false)
    {r : Ref} {b : Arena} (ha : t.arena.allocate false 0 lits = (some r, b)) :
    DI Φ S P conn (t.newLargeClause false false 0 lits).2 ∧
    (∃ W F St, (t.newLargeClause false false 0 lits).2 =
      { t with arena := b, watches := W, flags := F, stats := St, lastIrredundant := r }) ∧
    (t.newLargeClause false false 0 lits).2.LiveRef r ∧ b.redundant r = false ∧
    (t.newLargeClause false false 0 lits).2.clauseL r = lits.view ∧
    (∀ x ∈ t.refsL, b.litsL x = t.arena.litsL x ∧ b.redundant x = t.arena.redundant x ∧
      b.garbage x = t.arena.garbage x) ∧
    b.chain 0 b.sizeWards = t.refsL ++ [r] ∧
    (∀ (l : Lit) w, w ∈ ((t.newLargeClause false false 0 lits).2.watchesOf l).data.toList ↔
      w ∈ (t.watchesOf l).data.toList ∨ (w = largeWatch r ∧ l ∈ lits.view)) ∧
    actF (t.newLargeClause false false 0 lits).2.flags = actF t.flags ∧
    fxS (t.newLargeClause false false 0 lits).2.flags = fxS t.flags := by
  obtain ⟨A1, A2, A3, A4, A5, A6, A7⟩ := DI.alloc h.forget h3 hnd hv himp htaut hgood hact ha
  generalize hX : ({ t with arena := b, lastIrredundant := r } : Solver) = X at A1 A2 A4 A5
  obtain ⟨C1, C2, C3⟩ := A1.connect A2 (by rw [← hX]; exact A3)
  have eXc : ∀ l, X.watchesOf l = t.watchesOf l := fun l => by rw [← hX]; rfl
  have hm : ∀ (l : Lit) w, w ∈ ((X.connectClause r).watchesOf l).data.toList ↔
      w ∈ (t.watchesOf l).data.toList ∨ (w = largeWatch r ∧ l ∈ lits.view) := by
    intro l w; rw [C3, eXc, A4]
  -- the shape of the new state
  have hw : t.watching = false := h.dense
  rw [newLargeClause_dense t lits ha hw]
  dsimp only
  generalize hU : ({ t with arena := b } : Solver).connectClause r = U
  have hUw : U.watches = (X.connectClause r).watches := by
    rw [← hU, connectClause_eq, connectClause_eq]; dsimp only; rw [← hX]
  have hU' : U = { t with arena := b, watches := U.watches } := by
    rw [← hU, connectClause_eq]
  have hM := strip_markAddedLiterals U lits.toArray
  obtain ⟨fa, fx, -⟩ := markAddedLiterals_flags U lits.toArray
  generalize hMd : U.markAddedLiterals lits.toArray = M at hM fa fx
  have hMs : M = { U with flags := M.flags, stats := M.stats } := by
    calc M = { strip M with flags := M.flags, stats := M.stats } := rfl
      _ = { strip U with flags := M.flags, stats := M.stats } := by rw [hM]
      _ = _ := rfl
  have hfin : ({ M with lastIrredundant := r } : Solver).incClause false false false =
      { (X.connectClause r) with
        flags := M.flags, stats := (({ M with lastIrredundant := r } : Solver).incClause false false false).stats } := by
    rw [C2, ← hUw, ← hX]
    conv => lhs; rw [hMs, hU']
    rfl
  have hUf : U.flags = t.flags := by rw [hU']
  have D1 : DI Φ S P false (X.connectClause r) := C1
  have D2 : DI Φ S P conn (X.connectClause r) := by
    cases conn
    · exact D1
    · refine D1.withConn (by rw [C2]; show P = X.propagate; rw [← hX]; exact h.pconn rfl) ?_
      intro y hy hred z hz
      have hy' : X.LiveRef y := by
        have := hy; unfold LiveRef refsL at this ⊢; rw [C2] at this; exact this
      have hcl : (X.connectClause r).clauseL y = X.clauseL y := by unfold clauseL; rw [C2]
      have hrd : X.arena.redundant y = false := by rw [C2] at hred; exact hred
      rw [hcl] at hz
      rcases (A5 y).mp hy' with hy'' | rfl
      · have hy3 : X.clauseL y = t.clauseL y := by
          rw [clauseL_eq_litsL, clauseL_eq_litsL, ← hX]; exact (A6 y hy''.1).1
        have hr3 : t.arena.redundant y = false := by
          rw [← (A6 y hy''.1).2.1]; have := hrd; rw [← hX] at this; exact this
        rw [hy3] at hz
        exact (C3 z _).mpr (Or.inl (by rw [eXc]; exact h.conn rfl y hy'' hr3 z hz))
      · exact (C3 z _).mpr (Or.inr ⟨rfl, hz⟩)
  have D3 := D2.flagsStats M.flags (({ M with lastIrredundant := r } : Solver).incClause false false false).stats
    (by rw [fa, hUf, C2, ← hX]) (by rw [fx, hUf, C2, ← hX])
  rw [hfin]
  have eL : ∀ y, ({ (X.connectClause r) with
      flags := M.flags, stats := (({ M with lastIrredundant := r } : Solver).incClause false false false).stats } : Solver).LiveRef y ↔
      X.LiveRef y := fun y => by unfold LiveRef refsL; rw [C2]
  refine ⟨D3, ⟨_, _, _, by rw [C2, ← hX]⟩, (eL r).mpr A2, A3, ?_, A6, A7, fun l w => hm l w,
    by show actF M.flags = _; rw [fa, hUf], by show fxS M.flags = _; rw [fx, hUf]⟩
  · show (X.connectClause r).clauseL r = _
    unfold clauseL; rw [C2]; exact A4


/-! ### A new binary clause -/

theorem watchBinary_lists {t : Solver} {a b : Lit} (ha : a.toNat < t.watches.size) (hb : b.toNat < t.watches.size)
    (hab : a ≠ b) (l : Lit) :
    ((t.watchBinary a b).watchesOf l).data.toList = (t.watchesOf l).data.toList ++
      (if l = a then [binaryWatch b] else []) ++ (if l = b then [binaryWatch a] else []) := by
  unfold watchBinary watchOther
  have hb' : b.toNat < (t.modifyWatches a (·.push (binaryWatch b))).watches.size := by
    rw [modifyWatches_size]; exact hb
  rw [modifyWatches_watchesOf _ b _ hb' l]
  simp only [modifyWatches_watchesOf _ a _ ha]
  by_cases e1 : l = a
  · subst e1; simp [hab, WVec.push]
  · by_cases e2 : l = b
    · subst e2; simp [e1, WVec.push]
    · simp [e1, e2]

/-- Watching a new binary clause `(a ∨ b)` of unassigned literals keeps the invariant of dense mode. -/
theorem DI.watchBin {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {a b : Lit}
    (hva : t.ValidLit a) (hvb : t.ValidLit b) (hab : a ≠ b) (hnt : b ≠ NOT a) (himp : Implied Φ [a, b])
    (hfa : ¬ t.IsFalse a) (hfb : ¬ t.IsFalse b)
    (hna : nvF t.flags t.asg (IDX a).toNat = false) (hnb : nvF t.flags t.asg (IDX b).toNat = false) :
    DI Φ S P conn (t.watchBinary a b) ∧ (t.watchBinary a b) = { t with watches := (t.watchBinary a b).watches } ∧
    (∀ x y, DBin (t.watchBinary a b) x y ↔ DBin t x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
    (∀ l, l ≠ a → l ≠ b → (t.watchBinary a b).watchesOf l = t.watchesOf l) := by
  have hWs := h.watchesSize
  have hv30 : t.vars.toNat < 2 ^ 30 := h.shd.inv.ws.varsBound
  have ha31 : a.toNat < 2 ^ 31 := by have := validLit_lt hva; omega
  have hb31 : b.toNat < 2 ^ 31 := by have := validLit_lt hvb; omega
  have hal : a.toNat < t.watches.size := by have := validLit_lt hva; omega
  have hbl : b.toNat < t.watches.size := by have := validLit_lt hvb; omega
  have hL := watchBinary_lists hal hbl hab
  have hshape : t.watchBinary a b = { t with watches := (t.watchBinary a b).watches } := rfl
  generalize hT : t.watchBinary a b = T at hL hshape
  have hother : ∀ l, l ≠ a → l ≠ b → T.watchesOf l = t.watchesOf l := by
    intro l e1 e2
    have := hL l; simp only [e1, e2, ite_false, List.append_nil] at this
    have hs : T.watchesOf l = ⟨(T.watchesOf l).data⟩ := rfl
    rw [hs, show (T.watchesOf l).data = (t.watchesOf l).data from Array.ext' this]
  have hDB : ∀ x y, DBin T x y ↔ DBin t x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y
    unfold DBin
    rw [hL]
    simp only [List.mem_append]
    constructor
    · rintro ⟨w, (hw | hw) | hw, hb, he⟩
      · exact Or.inl ⟨w, hw, hb, he⟩
      · split at hw
        · rename_i e; simp at hw; subst hw; rw [watchLit_binary b hb31] at he; exact Or.inr (Or.inl ⟨e, he.symm⟩)
        · simp at hw
      · split at hw
        · rename_i e; simp at hw; subst hw; rw [watchLit_binary a ha31] at he; exact Or.inr (Or.inr ⟨e, he.symm⟩)
        · simp at hw
    · rintro (⟨w, hw, hb, he⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨w, Or.inl (Or.inl hw), hb, he⟩
      · exact ⟨binaryWatch y, Or.inl (Or.inr (by simp)), binary_is_binary y hb31, watchLit_binary y hb31⟩
      · exact ⟨binaryWatch y, Or.inr (by simp), binary_is_binary y ha31, watchLit_binary y ha31⟩
  have hsub : ∀ l w, watchIsBinary w = false → (w ∈ (T.watchesOf l).data.toList ↔ w ∈ (t.watchesOf l).data.toList) := by
    intro l w hw
    rw [hL]; simp only [List.mem_append]
    constructor
    · rintro ((h1 | h1) | h1)
      · exact h1
      · split at h1
        · simp at h1; subst h1; rw [binary_is_binary b hb31] at hw; simp at hw
        · simp at h1
      · split at h1
        · simp at h1; subst h1; rw [binary_is_binary a ha31] at hw; simp at hw
        · simp at h1
    · intro h1; exact Or.inl (Or.inl h1)
  have hcnt : ∀ x y : Lit, bcnt (T.watchesOf x).data.toList y =
      bcnt (t.watchesOf x).data.toList y + (if x = a ∧ y = b then 1 else 0) + (if x = b ∧ y = a then 1 else 0) := by
    intro x y
    rw [hL, bcnt_append, bcnt_append]
    congr 1
    · congr 1
      by_cases e : x = a
      · rw [ite_eq_left e, bcnt_bw hb31]; by_cases e' : b = y <;> simp [e, e', eq_comm]
      · simp [e, bcnt]
    · by_cases e : x = b
      · rw [ite_eq_left e, bcnt_bw ha31]; by_cases e' : a = y <;> simp [e, e', eq_comm]
      · simp [e, bcnt]
  have hsym : ∀ x y : Lit, bcnt (T.watchesOf x).data.toList y = bcnt (T.watchesOf y).data.toList x := by
    intro x y
    rw [hcnt, hcnt, h.bcnt_symm x y]
    by_cases e1 : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := e1; simp [hab, Ne.symm hab]
    · by_cases e2 : x = b ∧ y = a
      · obtain ⟨rfl, rfl⟩ := e2; simp [hab, Ne.symm hab]
      · have e1' : ¬ (y = b ∧ x = a) := fun h' => e1 ⟨h'.2, h'.1⟩
        have e2' : ¬ (y = a ∧ x = b) := fun h' => e2 ⟨h'.2, h'.1⟩
        simp only [e1, e2, e1', e2', ite_false]
  have eTa : T.arena = t.arena := by rw [hshape]
  have eTasg : T.asg = t.asg := by rw [hshape]
  have eTv : T.vars = t.vars := by rw [hshape]
  have eTf : T.flags = t.flags := by rw [hshape]
  -- the shadow
  have hshd : SearchInv Φ (dsh T) := by
    have hdT : ∀ x y, (dsh T).BinWatched x y ↔ (dsh t).BinWatched x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      intro x y; rw [dsh_bin, dsh_bin, hDB]
    have hY := h.shd
    have hVT : ∀ x, t.ValidLit x → (dsh T).ValidLit x := fun x hx => by
      unfold ValidLit at hx ⊢; rw [show (dsh T).vars = t.vars from eTv]; exact hx
    have hIT : ∀ c, (dsh t).InvSAt (dsh t).propagate c → (dsh T).InvSAt (dsh T).propagate c := fun c hc => by
      have ep : (dsh T).propagate = (dsh t).propagate := by rw [hshape]; rfl
      rw [ep, invSAt_congr (s := dsh t) (by show T.asg = t.asg; exact eTasg) (by rw [hshape]; rfl)]; exact hc
    refine searchInv_bin hY h.level (by rw [hshape]; rfl) (by show (gAll T.arena).Layout; rw [eTa]; exact hY.inv.layout)
      (gAll_noLive (a := t.arena) h.lay (dsh T) (by show gAll T.arena = gAll t.arena; rw [eTa]))
      (by show (gAll T.arena).chain 0 (gAll T.arena).sizeWards = (gAll t.arena).chain 0 (gAll t.arena).sizeWards; rw [eTa])
      (fun l => by rw [dsh_watchesOf, binOnly_data]; exact wordsOK_filter _)
      (fun l c r hm => absurd hm (dsh_noLarge T l c r)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun x y hxy => by
        rcases (hdT x y).mp hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hY.x.btaut x y h1
        · exact hnt
        · intro e; apply hnt; rw [e, NOT_NOT])
    · intro x y hxy
      rcases (hdT x y).mp hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨k1, k2, k3, k4⟩ := hY.inv.ws.bin x y h1
        exact ⟨(hdT y x).mpr (Or.inl k1), hVT _ k2, hVT _ k3, k4⟩
      · exact ⟨(hdT _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), hVT _ hva, hVT _ hvb, hab⟩
      · exact ⟨(hdT _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hVT _ hvb, hVT _ hva, Ne.symm hab⟩
    · show (t.watches.map binOnly).size ≤ (T.watches.map binOnly).size
      have : T.watches.size = t.watches.size := by
        rw [← hT]; unfold watchBinary watchOther; rw [modifyWatches_size, modifyWatches_size]
      exact Nat.le_of_eq (by rw [Array.size_map, Array.size_map, this])
    · intro x y
      rw [dsh_entries, dsh_entries, count_bin_map, count_bin_map]
      exact hsym x y
    · intro x y hxy
      rcases (hdT x y).mp hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hY.inv.db [x, y] (Or.inr ⟨x, y, h1, rfl⟩)
      · exact himp
      · exact himp.perm (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
    · intro x y hxy
      show nvF T.flags T.asg _ = false ∧ nvF T.flags T.asg _ = false
      rw [eTf, eTasg]
      rcases (hdT x y).mp hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hd := hY.act.db [x, y] (Or.inr ⟨x, y, h1, rfl⟩)
        obtain ⟨-, k2, k3, -⟩ := hY.inv.ws.bin x y h1
        exact ⟨hd x (by simp) k2, hd y (by simp) k3⟩
      · exact ⟨hna, hnb⟩
      · exact ⟨hnb, hna⟩
    · intro x y hxy
      rcases (hdT x y).mp hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hIT _ (hY.invS [x, y] (Or.inr ⟨x, y, h1, rfl⟩))
      · refine ⟨fun w0 w1 rest he k0 k1 f0 _ => ?_, fun x' y' rest he k f _ => ?_,
          fun _ _ _ _ he => by simp at he⟩
        · simp only [List.cons.injEq] at he; obtain ⟨e1, -, -⟩ := he; rw [← e1] at f0
          exact absurd (by have := f0.1; unfold IsFalse at this ⊢; rw [← eTasg]; exact this) hfa
        · simp only [List.cons.injEq] at he; obtain ⟨-, e2, -⟩ := he; rw [← e2] at f
          exact absurd (by have := f.1; unfold IsFalse at this ⊢; rw [← eTasg]; exact this) hfb
      · refine ⟨fun w0 w1 rest he k0 k1 f0 _ => ?_, fun x' y' rest he k f _ => ?_,
          fun _ _ _ _ he => by simp at he⟩
        · simp only [List.cons.injEq] at he; obtain ⟨e1, -, -⟩ := he; rw [← e1] at f0
          exact absurd (by have := f0.1; unfold IsFalse at this ⊢; rw [← eTasg]; exact this) hfb
        · simp only [List.cons.injEq] at he; obtain ⟨-, e2, -⟩ := he; rw [← e2] at f
          exact absurd (by have := f.1; unfold IsFalse at this ⊢; rw [← eTasg]; exact this) hfa
    · intro l hl
      have e1 : l ≠ a := by intro e; rw [e] at hl; have := validLit_lt hva; rw [show (dsh T).vars = t.vars from eTv] at hl; omega
      have e2 : l ≠ b := by intro e; rw [e] at hl; have := validLit_lt hvb; rw [show (dsh T).vars = t.vars from eTv] at hl; omega
      rw [dsh_entries, hother l e1 e2, ← dsh_entries]
      exact hY.inv.ws.high l (by rw [show (dsh T).vars = t.vars from eTv] at hl; exact hl)
  refine ⟨?_, hshape, hDB, hother⟩
  rw [hshape]
  refine ⟨by rw [← hshape]; exact hshd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, fun l hl w hw hb => ?_,
    fun l hl => ?_, h.live, h.db, h.act, h.ract, fun hc r hr hred x hx => ?_, h.good, h.red, ?_, h.li, h.fr, h.taut,
    fun x y hxy => ?_, h.rclr⟩
  · have hw' : w ∈ (T.watchesOf l).data.toList := hw
    exact h.occ l hl w ((hsub l w hb).mp hw') hb
  · have hl' : 2 * t.vars.toNat ≤ l.toNat := hl
    have e1 : l ≠ a := by intro e; rw [e] at hl'; have := validLit_lt hva; omega
    have e2 : l ≠ b := by intro e; rw [e] at hl'; have := validLit_lt hvb; omega
    show (T.watchesOf l).data.toList = []
    rw [hother l e1 e2]; exact h.hiw l hl'
  · show largeWatch r ∈ (T.watchesOf x).data.toList
    exact (hsub x _ (largeWatch_not_binary r)).mpr (h.conn hc r hr hred x hx)
  · refine h.cov.trans (TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => hτ.irr d ?_, fun y hy => hτ.roots y hy⟩) rfl rfl rfl)
    rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · exact Or.inl ⟨r, hr, hred, rfl⟩
    · refine Or.inr ⟨x, y, ?_, rfl⟩
      rw [bv_bin] at hxy ⊢
      exact (hDB x y).mpr (Or.inl hxy)
  · have hxy' : DBin T x y := hxy
    rcases (hDB x y).mp hxy' with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.btaut x y h1
    · exact hnt
    · intro e; apply hnt; rw [e, NOT_NOT]


/-- A new binary clause `(a ∨ b)` of unassigned literals (`new_binary_clause`) keeps the invariant of
  dense mode. -/
theorem DI.addBin {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {a b : Lit}
    (hva : t.ValidLit a) (hvb : t.ValidLit b) (hab : a ≠ b) (hnt : b ≠ NOT a) (himp : Implied Φ [a, b])
    (hfa : ¬ t.IsFalse a) (hfb : ¬ t.IsFalse b)
    (hna : nvF t.flags t.asg (IDX a).toNat = false) (hnb : nvF t.flags t.asg (IDX b).toNat = false) :
    DI Φ S P conn (t.newBinaryClauseAux false true a b) ∧
    (∃ W F St, t.newBinaryClauseAux false true a b = { t with watches := W, flags := F, stats := St }) ∧
    (∀ x y, DBin (t.newBinaryClauseAux false true a b) x y ↔ DBin t x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
    (∀ l, l ≠ a → l ≠ b → (t.newBinaryClauseAux false true a b).watchesOf l = t.watchesOf l) := by
  obtain ⟨D1, hs1, hB, hO⟩ := h.watchBin hva hvb hab hnt himp hfa hfb hna hnb
  have e : t.newBinaryClauseAux false true a b = { t.watchBinary a b with
      flags := (t.newBinaryClauseAux false true a b).flags, stats := (t.newBinaryClauseAux false true a b).stats } := by
    unfold newBinaryClauseAux; rfl
  have fa : actF (t.newBinaryClauseAux false true a b).flags = actF (t.watchBinary a b).flags := by
    rw [actF_newBinaryClauseAux]; rfl
  have fx : fxS (t.newBinaryClauseAux false true a b).flags = fxS (t.watchBinary a b).flags := by
    rw [fxS_newBinaryClauseAux]; rfl
  generalize t.newBinaryClauseAux false true a b = N at e fa fx ⊢
  generalize hwb : t.watchBinary a b = B at D1 hs1 hB hO e fa fx
  have D2 := D1.flagsStats N.flags N.stats fa fx
  rw [← e] at D2
  refine ⟨D2, ⟨B.watches, N.flags, N.stats, ?_⟩, fun x y => ?_, fun l h1 h2 => ?_⟩
  · rw [e]; conv => lhs; rw [hs1]
  · have : DBin N x y ↔ DBin B x y := by rw [e]; exact Iff.rfl
    rw [this, hB]
  · rw [e]; exact hO l h1 h2

end Add

end Solver
end LeanKissat
