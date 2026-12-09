import LeanKissat.Proofs.PropWatch
import LeanKissat.Proofs.Justify

/-!
# Reasons and root implications across a propagation round
-/

namespace LeanKissat
namespace Solver
open Arena

theorem le_asgAssignmentLevel (arena : Arena) (aLevel : U32Vec) (lit : Lit) (ref : Ref)
    (i n : Nat) (res : UInt32) :
    res ≤ asgAssignmentLevel arena aLevel lit ref i n res ∧
    ∀ k, i ≤ k → k < n → arena.lit ref k ≠ lit →
      aLevel.get! (IDX (arena.lit ref k)).toNat ≤ asgAssignmentLevel arena aLevel lit ref i n res := by
  fun_induction asgAssignmentLevel arena aLevel lit ref i n res with
  | case1 i res hi other l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hres : res ≤ (if res < l then l else res) := by
      split
      · rename_i h; exact UInt32.le_of_lt h
      · exact UInt32.le_refl _
    have hl : l ≤ (if res < l then l else res) := by
      split
      · exact UInt32.le_refl _
      · rename_i h; exact UInt32.not_lt.mp h
    refine ⟨UInt32.le_trans hres ih1, ?_⟩
    intro k hk1 hk2 hne
    by_cases e : k = i
    · subst e
      have : l = aLevel.get! (IDX other).toNat := by simp [l, other, hne]
      rw [← this]; exact UInt32.le_trans hl ih1
    · exact ih2 k (by omega) hk2 hne
  | case2 i res hi =>
    exact ⟨UInt32.le_refl _, fun k hk1 hk2 => absurd hk2 (by omega)⟩

/-- The assignment level is the start value or the level of another literal of the clause. -/
theorem asgAssignmentLevel_attained (arena : Arena) (aLevel : U32Vec) (lit : Lit) (ref : Ref)
    (i n : Nat) (res : UInt32) :
    asgAssignmentLevel arena aLevel lit ref i n res = res ∨
    ∃ k, i ≤ k ∧ k < n ∧ arena.lit ref k ≠ lit ∧
      aLevel.get! (IDX (arena.lit ref k)).toNat = asgAssignmentLevel arena aLevel lit ref i n res := by
  fun_induction asgAssignmentLevel arena aLevel lit ref i n res with
  | case1 i res hi other l ih =>
    simp only [dite_eq_ite] at ih
    rcases ih with e | ⟨k, hk1, hk2, hk3, hk4⟩
    · rw [e]
      by_cases hlt : res < l
      · rw [ite_eq_left hlt]
        have hne : arena.lit ref i ≠ lit := by
          intro he
          have : l = 0 := by simp [l, other, he]
          rw [this] at hlt; exact absurd hlt (by simp [UInt32.lt_iff_toNat_lt])
        right
        exact ⟨i, Nat.le_refl _, hi, hne, by simp [l, other, hne]⟩
      · rw [ite_eq_right hlt]; left; rfl
    · right; exact ⟨k, by omega, hk2, hk3, hk4⟩
  | case2 i res hi => left; rfl

/-- The fixed justification context of a round. -/
structure JCtx (Φ : (Nat → Bool) → Prop) (s0 : Solver) : Prop where
  reasons : s0.ReasonOK
  roots : RootImplied Φ s0
  db : DBImplied Φ s0
  sizes : s0.ReasonSizes
  binImp : BinImplied Φ s0
  dec : s0.DecOK
  tpos : s0.TPos

def JustInv (Φ : (Nat → Bool) → Prop) (s0 : Solver) (st : PS) : Prop :=
  (V s0 st).ReasonOK ∧ RootImplied Φ (V s0 st) ∧ (V s0 st).ReasonSizes ∧ BinImplied Φ (V s0 st) ∧
    (V s0 st).DecOK ∧ (V s0 st).TPos

theorem JustInv.init {Φ : (Nat → Bool) → Prop} {s0 : Solver} (h : JCtx Φ s0) (cold : Solver) :
    JustInv Φ s0 (PS.init s0 cold) := ⟨h.reasons, h.roots, h.sizes, h.binImp, h.dec, h.tpos⟩

/-- Database clauses of the virtual solver are implied. -/
theorem RunInv.dbImplied {Φ : (Nat → Bool) → Prop} {s0 : Solver} {i : Nat} {n : Lit} {st : PS}
    {d : List WEntry} {bey : Bool} (h : RunInv s0 i n st d bey) (hj : JCtx Φ s0) : DBImplied Φ (V s0 st) := by
  intro c hc
  rcases (inDB_iff _ c).mp hc with ⟨r, hl, rfl⟩ | ⟨x, y, hxy, rfl⟩
  · have hl0 := (h.arena.liveRef r).mp hl
    exact (hj.db _ ((inDB_iff _ _).mpr (Or.inl ⟨r, hl0, rfl⟩))).perm
      (fun x hx => (h.arena.perm r hl0.1).mem_iff.mpr hx)
  · exact hj.db _ ((inDB_iff _ _).mpr (Or.inr ⟨x, y, hxy, rfl⟩))

/-- Only the arena changed (by clause permutations). -/
theorem JustInv.arena {Φ : (Nat → Bool) → Prop} {s0 : Solver} {i : Nat} {n : Lit}
    {st st' : PS} {d d' : List WEntry} {bey bey' : Bool} (h : JustInv Φ s0 st) (hr : RunInv s0 i n st d bey)
    (hr' : RunInv s0 i n st' d' bey') (ha : st'.a = st.a)
    (hw : ∀ r, (V s0 st).LiveRef r → (∃ l ∈ ((V s0 st).clauseL r).take 2, (V s0 st).IsTrue l) →
      ((V s0 st').clauseL r).take 2 = ((V s0 st).clauseL r).take 2) : JustInv Φ s0 st' := by
  have hlive : ∀ r, (V s0 st').LiveRef r ↔ (V s0 st).LiveRef r := fun r =>
    (hr'.arena.liveRef r).trans (hr.arena.liveRef r).symm
  have hmem : ∀ r, (V s0 st).LiveRef r → ∀ x, x ∈ (V s0 st').clauseL r ↔ x ∈ (V s0 st).clauseL r := by
    intro r hl x
    have hl0 := (hr.arena.liveRef r).mp hl
    exact ((hr'.arena.perm r hl0.1).mem_iff).trans ((hr.arena.perm r hl0.1).mem_iff).symm
  have eT : (V s0 st').IsTrue = (V s0 st).IsTrue := by funext l; simp [IsTrue, V, ha]
  have eF : (V s0 st').IsFalse = (V s0 st).IsFalse := by funext l; simp [IsFalse, V, ha]
  have eL : (V s0 st').lvl = (V s0 st).lvl := by funext l; simp [lvl, V, ha]
  have eB : (V s0 st').binOf = (V s0 st).binOf := by
    funext l; simp [binOf, isBinaryReason, abit, abits, V, ha]
  have eR : (V s0 st').reasonOf = (V s0 st).reasonOf := by funext l; simp [reasonOf, reasonIdx, V, ha]
  have eW : (V s0 st').BinWatched = (V s0 st).BinWatched := rfl
  have eS : (V s0 st').ReasonSizes = (V s0 st).ReasonSizes := by simp [ReasonSizes, trailL, V, ha]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, by rw [eS]; exact h3, h4.congr (by simp [V, ha]),
    DecOK.congr (t := V s0 st') (s := V s0 st) (by simp [V, ha]) rfl rfl rfl h5,
    TPos.congr (t := V s0 st') (s := V s0 st) (by simp [V, ha]) h6⟩
  · intro l hl hlv
    rw [eT] at hl; rw [eL] at hlv
    exact reasonAt_congr (by simp [V, ha]) (fun r h => (hlive r).mpr h)
      (fun r h x => hmem r h x) (fun a b h => h) (h1 l hl hlv)
      (fun r hr hm => by rw [hw r hr ⟨l, hm, hl⟩]; exact hm)
  · intro l hl hlv
    rw [eT] at hl; rw [eL] at hlv
    exact h2 l hl hlv

/-- A live clause reference is not the decision reason (`DECISION_REASON = INVALID_REF` is above
  every reference, `Layout.bound`). -/
theorem liveRef_ne_decision {s : Solver} (hl : s.arena.Layout) {r : Ref} (h : s.LiveRef r) :
    r ≠ DECISION_REASON := by
  intro e
  have h1 := hl.mem_bounds h.1
  have h2 := hl.bound
  rw [e] at h1
  have : DECISION_REASON.toNat = 4294967295 := rfl
  omega

/-- Truth and level of false literals survive an assignment. -/
theorem withAssign_keepF {s : Solver} {probing : Bool} {k : UInt32} {binary : Bool} {x : Lit}
    {reason : UInt32} (hc : s.Core) (hx : s.ValidLit x) (hun : ¬ s.IsTrue x ∧ ¬ s.IsFalse x)
    {y : Lit} (hy : s.IsFalse y) :
    (s.withAssign probing k binary x reason).IsFalse y ∧
    (s.withAssign probing k binary x reason).lvl y = s.lvl y := by
  obtain ⟨hc', _, _⟩ := assign_core (probing := probing) (level := k) (binary := binary)
    (reason := reason) hc hx hun
  have hn : s.IsTrue (NOT y) := by
    have := (hc.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hy
  obtain ⟨h1, h2⟩ := withAssign_keep hc hx hun hn
  constructor
  · have := (hc'.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mp h1
  · rw [← hc'.lvlVar y, h2, hc.lvlVar]

theorem ante_assign_old {W : Solver} {probing : Bool} {k : UInt32} {bb : Bool} {x : Lit}
    {rr : UInt32} (hc : W.Core) (hx : W.ValidLit x) (hun : ¬ W.IsTrue x ∧ ¬ W.IsFalse x)
    {l y : Lit} (hll : (W.withAssign probing k bb x rr).lvl l = W.lvl l) (h : W.Ante l y) :
    (W.withAssign probing k bb x rr).Ante l y := by
  obtain ⟨f1, f2⟩ := withAssign_keepF (probing := probing) (k := k) (binary := bb)
    (reason := rr) hc hx hun h.1
  refine ⟨f1, by rw [f2, hll]; exact h.2.1, fun hp => ?_⟩
  rw [f2] at hp
  have := h.2.2 hp
  unfold Before at *; rw [assign_trailL]
  exact this.trans (List.sublist_append_left _ _)

theorem ante_assign_new {W : Solver} {probing : Bool} {k : UInt32} {bb : Bool} {x : Lit}
    {rr : UInt32} (hc : W.Core) (hx : W.ValidLit x) (hun : ¬ W.IsTrue x ∧ ¬ W.IsFalse x)
    {y : Lit} (hy : W.IsFalse y) (hly : W.lvl y ≤ k.toNat) :
    (W.withAssign probing k bb x rr).Ante x y := by
  obtain ⟨f1, f2⟩ := withAssign_keepF (probing := probing) (k := k) (binary := bb)
    (reason := rr) hc hx hun hy
  have hlvx : (W.withAssign probing k bb x rr).lvl x = k.toNat := by
    rw [assign_lvl hc.sizes hx]; simp
  refine ⟨f1, by rw [f2, hlvx]; exact hly, fun hp => ?_⟩
  rw [f2] at hp
  have hnt : W.IsTrue (NOT y) := by
    have := (hc.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hy
  have hmem : NOT y ∈ W.trailL := by
    rcases hc.trueOnTrail _ hnt with h | h
    · exact h
    · rw [hc.lvlVar] at h; omega
  unfold Before; rw [assign_trailL]
  exact List.Sublist.append (List.singleton_sublist.mpr hmem) (List.Sublist.refl _)

theorem JustInv.assign {Φ : (Nat → Bool) → Prop} {s0 : Solver} {i : Nat} {n : Lit} {st : PS}
    {d : List WEntry} {bey : Bool} (h : JustInv Φ s0 st) (hr : RunInv s0 i n st d bey)
    {probing : Bool} {k : UInt32} {bb : Bool} {x : Lit} {rr : UInt32}
    (hx : (V s0 st).ValidLit x) (hun : ¬ (V s0 st).IsTrue x ∧ ¬ (V s0 st).IsFalse x)
    (hnew : k ≠ 0 → ((bb = false ∧ rr = DECISION_REASON) ∨
      (bb = true ∧ Implied Φ [x, rr] ∧ (V s0 st).IsFalse rr ∧ (V s0 st).lvl rr = k.toNat ∧ 0 < (V s0 st).lvl rr) ∨
      (bb = false ∧ (V s0 st).LiveRef rr ∧ x ∈ ((V s0 st).clauseL rr).take 2 ∧
        (∀ y ∈ (V s0 st).clauseL rr, y ≠ x → (V s0 st).IsFalse y ∧ (V s0 st).lvl y ≤ k.toNat) ∧
        ∃ y ∈ (V s0 st).clauseL rr, y ≠ x ∧ (V s0 st).lvl y = k.toNat)))
    (hroot : k = 0 → Implied Φ [x]) (hnd : k ≠ 0 → bb = false → rr ≠ DECISION_REASON) :
    JustInv Φ s0 { st with a := st.a.assign probing k bb x rr } := by
  unfold JustInv
  rw [V_withAssign]
  generalize hW : V s0 st = W at hx hun hnew
  have hc : W.Core := hW ▸ hr.core
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [hW] at h1 h2 h3 h4 h5 h6
  have hs := hc.sizes
  have hold : ∀ l, (W.withAssign probing k bb x rr).IsTrue l → l ≠ x → W.IsTrue l ∧ IDX l ≠ IDX x := by
    intro l hl hne
    rcases (assign_isTrue hs hx l).mp hl with e | ⟨hne', hl'⟩
    · exact absurd e hne
    · refine ⟨hl', fun e => ?_⟩
      rcases (IDX_eq_iff l x).mp e with e | e
      · exact hne e
      · exact hne' e
  have hlvx : (W.withAssign probing k bb x rr).lvl x = k.toNat := by
    rw [assign_lvl hs hx]; simp
  have hlvl : ∀ l, IDX l ≠ IDX x → (W.withAssign probing k bb x rr).lvl l = W.lvl l := by
    intro l hl; rw [assign_lvl hs hx]; simp [hl]
  have hfidx : ∀ y, W.IsFalse y → IDX y ≠ IDX x := by
    intro y hy e
    rcases (IDX_eq_iff y x).mp e with e | e
    · subst e; exact hun.2 hy
    · subst e; exact hun.1 ((hc.valCons x).1.mpr hy)
  have eW : (W.withAssign probing k bb x rr).BinWatched = W.BinWatched := rfl
  have eLive : (W.withAssign probing k bb x rr).LiveRef = W.LiveRef := rfl
  have eCl : (W.withAssign probing k bb x rr).clauseL = W.clauseL := rfl
  refine ⟨?_, ?_, assign_reasonSizes h3 hc hx hun, ?_, decOK_withAssign hc h5 h3 hx hun hnd,
    tpos_withAssign hc h6 hx hun (trail_size_lt hc h3)⟩
  · intro l hl hlv
    unfold ReasonAt
    rw [eLive, eCl]
    by_cases e : l = x
    · subst e
      have hk : k ≠ 0 := by intro e; rw [hlvx, e] at hlv; simp at hlv
      rw [assign_reasonOf_self h3 hx hk, assign_binOf_self h3 hx hk]
      rcases hnew hk with e | ⟨b1, _, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b6⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl ⟨b1, ante_assign_new hc hx hun b3 (Nat.le_of_eq b4), by rw [hlvl _ (hfidx _ b3)]; exact b5,
          by rw [hlvl _ (hfidx _ b3), hlvx]; exact b4⟩)
      · refine Or.inr (Or.inr ⟨b1, b2, b3, fun y hy hne => ?_, ?_⟩)
        · obtain ⟨g1, g2⟩ := b4 y hy hne
          exact ante_assign_new hc hx hun g1 g2
        · obtain ⟨y, hy, hne, he⟩ := b6
          exact ⟨y, hy, hne, by rw [hlvl _ (hfidx _ (b4 y hy hne).1), hlvx]; exact he⟩
    · obtain ⟨hl', hidx⟩ := hold l hl e
      rw [assign_reasonOf_ne l hidx, assign_binOf_ne l hidx]
      rw [hlvl l hidx] at hlv
      rcases h1 l hl' hlv with e | ⟨b1, b3, b5, b6⟩ | ⟨b1, b2, b3, b4, b6⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl ⟨b1, ante_assign_old hc hx hun (hlvl l hidx) b3,
          by rw [hlvl _ (hfidx _ b3.1)]; exact b5, by rw [hlvl _ (hfidx _ b3.1), hlvl l hidx]; exact b6⟩)
      · refine Or.inr (Or.inr ⟨b1, b2, b3, fun y hy hne =>
          ante_assign_old hc hx hun (hlvl l hidx) (b4 y hy hne), ?_⟩)
        obtain ⟨y, hy, hne, he⟩ := b6
        exact ⟨y, hy, hne, by rw [hlvl _ (hfidx _ (b4 y hy hne).1), hlvl l hidx]; exact he⟩
  · intro l hl hlv
    by_cases e : l = x
    · subst e
      rw [hlvx] at hlv
      exact hroot (UInt32.toNat_inj.mp (by simpa using hlv))
    · obtain ⟨hl', hidx⟩ := hold l hl e
      rw [hlvl l hidx] at hlv
      exact h2 l hl' hlv
  · intro l hl hlv hb
    by_cases e : l = x
    · subst e
      have hk : k ≠ 0 := by intro e; rw [hlvx, e] at hlv; simp at hlv
      rw [assign_reasonOf_self h3 hx hk]
      rw [assign_binOf_self h3 hx hk] at hb
      rcases hnew hk with ⟨b1, _⟩ | ⟨_, b2, _, _, _⟩ | ⟨b1, _, _, _⟩
      · rw [b1] at hb; simp at hb
      · exact b2
      · rw [b1] at hb; simp at hb
    · obtain ⟨hl', hidx⟩ := hold l hl e
      rw [hlvl l hidx] at hlv
      rw [assign_binOf_ne l hidx] at hb
      rw [assign_reasonOf_ne l hidx]
      exact h4 l hl' hlv hb

theorem JustInv.same {Φ : (Nat → Bool) → Prop} {s0 : Solver} {st st' : PS}
    (h : JustInv Φ s0 st) (ha : st'.a = st.a) (har : st'.arena = st.arena) : JustInv Φ s0 st' := by
  have : V s0 st' = V s0 st := by simp [V, ha, har]
  unfold JustInv; rw [this]; exact h

theorem mem_litsL_iff {a : Arena} {r : Ref} {y : Lit} :
    y ∈ a.litsL r ↔ ∃ k, k < (a.size r).toNat ∧ a.lit r k = y := by
  unfold litsL; simp

/-- A replacement only moves the watches of a clause with no true watch. -/
theorem replace_take2 {s0 : Solver} {bey : Bool} {i : Nat} {lit : Lit} {st : PS} {done rest : List WEntry}
    {b : Lit} {r : Ref} (H : StepHyp s0 i lit st done rest (.large b r) bey)
    (F : LargeFacts s0 lit st done b r) (R : Nat) (hR2 : 2 ≤ R) (hRs : R < (st.arena.size r).toNat)
    (hot : ¬ vTrue (st.a.values.get! (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit).toNat) = true)
    (dl : List (Lit × Lit × Ref)) :
    ∀ r', (V s0 st).LiveRef r' → (∃ l ∈ ((V s0 st).clauseL r').take 2, (V s0 st).IsTrue l) →
      ((V s0 { st with
        arena := (st.arena.replaceArena r R (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit) (NOT lit))
        delayed := dl }).clauseL r').take 2 = ((V s0 st).clauseL r').take 2 := by
  intro r' hl' ⟨l, hm, ht⟩
  generalize hother : st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit = other at hot ⊢
  have hw := F.watch
  rw [hother] at hw
  obtain ⟨W, _, _, _⟩ := replace_writeOK H.run.arena.layout F.chain hR2 hRs other (NOT lit) hw
  by_cases e : r' = r
  · subst e; exfalso
    have h2 : 2 ≤ ((V s0 st).arena.size r').toNat := by rw [V_arena]; have := F.size3; omega
    rw [mem_take2 h2, V_arena] at hm
    have hlo : l = NOT lit ∨ l = other := by
      rcases hw with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> rcases hm with e | e <;> rw [e] <;> simp [h0, h1]
    rcases hlo with rfl | rfl
    · exact (H.run.core.valCons _).2 ⟨ht, H.notLitFalse⟩
    · exact hot ((isTrue_iff_vTrue _ _).mp ht)
  · have hch : r' ∈ st.arena.chain 0 st.arena.sizeWards := by
      rw [H.run.arena.chain]; exact ((H.run.arena.liveRef r').mp hl').1
    show List.take 2 ((st.arena.replaceArena r R other (NOT lit)).litsL r') = List.take 2 (st.arena.litsL r')
    rw [(W.others r' hch e).1]

theorem just_step {Φ : (Nat → Bool) → Prop} {s0 : Solver} {bey : Bool} {i : Nat} {lit : Lit} {st : PS}
    {done rest : List WEntry} {e : WEntry} (H : StepHyp s0 i lit st done rest e bey)
    (hj : JustInv Φ s0 st) (hjc : JCtx Φ s0) (probing jump : Bool) {lv : UInt32}
    (hlv : lv.toNat = s0.lvl lit) :
    JustInv Φ s0 (PS.step probing jump lv (NOT lit) st e) := by
  cases e with
  | bin b =>
    have hbw : s0.BinWatched (NOT lit) b := H.mem
    obtain ⟨hbw', _, hvb, _⟩ := H.ctx.ws.bin _ _ hbw
    unfold PS.step
    simp only
    split
    · exact hj.same rfl rfl
    split
    · exact hj.same rfl rfl
    rename_i h1 h2
    have hun : ¬ (V s0 st).IsTrue b ∧ ¬ (V s0 st).IsFalse b :=
      ⟨fun h => h1 ((isTrue_iff_vTrue _ _).mp h), fun h => h2 ((isFalse_iff_vFalse _ _).mp h)⟩
    have hcI : Implied Φ [b, NOT lit] :=
      (hjc.db _ ((inDB_iff _ _).mpr (Or.inr ⟨_, _, hbw, rfl⟩))).perm (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx.symm)
    obtain ⟨hlitT, hlitL⟩ := H.run.persist lit H.ctx.litTrue
    have key : ∀ rr : UInt32, (rr = NOT lit ∨ (lv ≠ 0 ∧ (V s0 st).binOf lit = true ∧
        rr = (V s0 st).reasonOf lit)) → JustInv Φ s0 { st with a := st.a.assign probing lv true b rr } := by
      intro rr hrr
      refine hj.assign H.run hvb hun ?_ ?_ (fun _ hb => absurd hb (by simp))
      · intro hk0
        rcases hrr with rfl | ⟨hlv0, hbl, rfl⟩
        · refine Or.inr (Or.inl ⟨rfl, hcI, H.notLitFalse, ?_, ?_⟩)
          · rw [H.run.core.lvlVar, hlitL, hlv]
          · rw [H.run.core.lvlVar, hlitL, ← hlv]
            exact Nat.pos_of_ne_zero (fun e => hk0 (UInt32.toNat_inj.mp (by simpa using e)))
        · have hpos : 0 < (V s0 st).lvl lit := by
            rw [hlitL, ← hlv]; have : lv.toNat ≠ 0 := fun e => hlv0 (UInt32.toNat_inj.mp (by simpa using e)); omega
          have hra := hj.1 lit hlitT hpos
          rcases hra with ⟨hb0, _⟩ | ⟨_, ha1, ha2, ha3⟩ | ⟨hb0, _⟩
          · rw [hb0] at hbl; simp at hbl
          · have hI2 : Implied Φ [NOT (NOT lit), (V s0 st).reasonOf lit] := by
              rw [NOT_NOT]; exact hj.2.2.2.1 lit hlitT hpos hbl
            refine Or.inr (Or.inl ⟨rfl, hcI.resolve2 hI2, ha1.1, ?_, ha2⟩)
            rw [ha3, hlitL, hlv]
          · rw [hb0] at hbl; simp at hbl
      · intro hz
        rcases hrr with rfl | ⟨hlv0, _⟩
        · have h0 : s0.lvl lit = 0 := by rw [← hlv, hz]; rfl
          have hlitI := hjc.roots lit H.ctx.litTrue h0
          refine hcI.unit (fun y hy hne => ?_)
          simp at hy
          rcases hy with rfl | rfl
          · exact absurd rfl hne
          · rw [NOT_NOT]; exact hlitI
        · exact absurd hz hlv0
    refine JustInv.same (st := { st with a := st.a.assign probing lv true b _ }) (key _ ?_) rfl rfl
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      refine Or.inr ⟨hc.1.2, ?_, ?_⟩
      · show ((V s0 st).asg.aBits.get! (IDX lit).toNat &&& ABits.binary != 0) = true
        simp only [V]; rw [← IDX_NOT]; simpa using hc.2
      · show _ = (V s0 st).asg.aReason.get! (IDX lit).toNat
        simp only [V]; rw [IDX_NOT]
    · exact Or.inl rfl
  | large b r =>
    have hR := step_large H probing jump lv
    unfold PS.step at hR ⊢
    simp only at hR ⊢
    by_cases hbt : vTrue (st.a.values.get! b.toNat) = true
    · rw [ite_eq_left hbt]; exact hj.same rfl rfl
    rw [ite_eq_right hbt] at hR ⊢
    have hr0 := (H.ctx.ws.refOK _ _ _ H.mem).1
    have hgeq : st.arena.garbage r = s0.arena.garbage r := by
      unfold garbage flag; rw [H.run.arena.word0 r hr0]
    by_cases hg : st.arena.garbage r = true
    · rw [ite_eq_left hg]; exact hj
    rw [ite_eq_right hg] at hR ⊢
    have F := H.largeFacts (by rw [← hgeq]; simpa using hg)
    by_cases hot : vTrue (st.a.values.get! (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit).toNat) = true
    · rw [ite_eq_left hot]; exact hj.same rfl rfl
    rw [ite_eq_right hot] at hR ⊢
    have SS := search_spec st.arena st.a.values r _ _ F.searched2 F.searchedLt
    simp only at SS
    generalize (if findReplacement st.arena st.a.values r (st.arena.searched r).toNat
        (st.arena.size r).toNat < (st.arena.size r).toNat then
        findReplacement st.arena st.a.values r (st.arena.searched r).toNat (st.arena.size r).toNat
      else if findReplacement st.arena st.a.values r 2 (st.arena.searched r).toNat <
        (st.arena.searched r).toNat then findReplacement st.arena st.a.values r 2 (st.arena.searched r).toNat
      else (st.arena.size r).toNat) = R at SS hR ⊢
    by_cases hRs : R < (st.arena.size r).toNat
    · rw [ite_eq_left hRs] at hR ⊢
      exact hj.arena H.run hR rfl (replace_take2 H F R (SS.1 hRs).1 hRs hot _)
    rw [ite_eq_right hRs] at hR ⊢
    have hall := SS.2 hRs
    by_cases h1 : (st.a.values.get! (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit).toNat != 0) = true
    · rw [ite_eq_left h1]; exact hj.same rfl rfl
    rw [ite_eq_right h1]
    have hfe := F.false_except H hall
    have hle := (le_asgAssignmentLevel st.arena st.a.aLevel
      (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit) r 0 (st.arena.size r).toNat 0).2
    have hatt := asgAssignmentLevel_attained st.arena st.a.aLevel
      (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit) r 0 (st.arena.size r).toNat 0
    generalize hother : st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit = other at h1 hfe hle hatt ⊢
    have hw := F.watch
    rw [hother] at hw
    have hmem : other ∈ st.arena.litsL r := by
      rcases hw with ⟨_, h⟩ | ⟨_, h⟩
      · rw [← h]; exact lit_mem_litsL _ _ _ (by have := F.size3; omega)
      · rw [← h]; exact lit_mem_litsL _ _ _ (by have := F.size3; omega)
    have hv0 : st.a.values.get! other.toNat = 0 := by simpa using h1
    have hun : ¬ (V s0 st).IsTrue other ∧ ¬ (V s0 st).IsFalse other := by
      constructor
      · intro h; have : st.a.values.get! other.toNat = VAL_TRUE := h; rw [hv0] at this; simp [VAL_TRUE] at this
      · intro h; have : st.a.values.get! other.toNat = VAL_FALSE := h; rw [hv0] at this; simp [VAL_FALSE] at this
    have hvalid := F.valid other hmem
    generalize asgAssignmentLevel st.arena st.a.aLevel other r 0 (st.arena.size r).toNat 0 = al at hle hatt ⊢
    have hlive : (V s0 st).LiveRef r := (H.run.arena.liveRef r).mpr F.live0
    have hothers : ∀ y ∈ (V s0 st).clauseL r, y ≠ other →
        (V s0 st).IsFalse y ∧ (V s0 st).lvl y ≤ al.toNat := by
      intro y hy hne
      obtain ⟨k, hk, rfl⟩ := mem_litsL_iff.mp hy
      exact ⟨hfe k hk hne, UInt32.le_iff_toNat_le.mp (hle k (Nat.zero_le _) hk hne)⟩
    refine JustInv.same (st := { st with a := st.a.assign probing al false other r }) ?_ rfl rfl
    refine hj.assign H.run hvalid hun ?_ ?_ (fun _ _ => liveRef_ne_decision H.run.arena.layout hlive)
    · intro hk0
      have hm2 : other ∈ ((V s0 st).clauseL r).take 2 := by
        rw [mem_take2 (by rw [V_arena]; have := F.size3; omega), V_arena]
        rcases hw with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inr h.symm
        · exact Or.inl h.symm
      refine Or.inr (Or.inr ⟨rfl, hlive, hm2, hothers, ?_⟩)
      rcases hatt with e | ⟨k, _, hk, hne, he⟩
      · exact absurd e hk0
      · refine ⟨st.arena.lit r k, lit_mem_litsL _ _ _ hk, hne, ?_⟩
        show (st.a.aLevel.get! (IDX (st.arena.lit r k)).toNat).toNat = al.toNat
        rw [he]
    · intro hz
      have hcI := H.run.dbImplied hjc _ ((inDB_iff _ _).mpr (Or.inl ⟨r, hlive, rfl⟩))
      refine hcI.unit (fun y hy hne => ?_)
      obtain ⟨hf, hl⟩ := hothers y hy hne
      rw [hz] at hl
      have ht : (V s0 st).IsTrue (NOT y) := by
        have := (H.run.core.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hf
      exact hj.2.1 (NOT y) ht (by rw [H.run.core.lvlVar]; simpa using hl)

theorem run_all {Φ : (Nat → Bool) → Prop} {s0 : Solver} {i : Nat} {lit : Lit}
    (hctx : Ctx s0 i lit) (hjc : JCtx Φ s0) (probing jump : Bool)
    {lv : UInt32} (hlv : lv.toNat = s0.lvl lit) :
    ∀ (es : List WEntry) (st : PS) (done : List WEntry), RunInv s0 i (NOT lit) st done false →
    WSInv s0 (NOT lit) st es → JustInv Φ s0 st → s0.entries (NOT lit) = done ++ es →
    RunInv s0 i (NOT lit) (PS.run probing jump lv (NOT lit) st es) (done ++ es) false ∧
    WSInv s0 (NOT lit) (PS.run probing jump lv (NOT lit) st es) [] ∧
    JustInv Φ s0 (PS.run probing jump lv (NOT lit) st es) := by
  have hlv' : lv.toNat ≤ s0.level.toNat := by
    rw [hlv]; exact hctx.levelOK.trueLe lit hctx.litTrue
  intro es
  induction es with
  | nil => intro st done h hw hj _; simpa [PS.run] using ⟨h, hw, hj⟩
  | cons e es ih =>
    intro st done h hw hj hsplit
    by_cases hres : st.res.isSome
    · rw [PS.run_of_res st hres]
      exact ⟨h.extend_conflict hres _ _ rfl rfl rfl rfl, hw.flush, hj.same rfl rfl⟩
    · have hres' : st.res = none := by simpa using hres
      rw [PS.run_cons_none st hres']
      have H : StepHyp s0 i lit st done es e false := ⟨hctx.toS, h, fun _ => hres', hsplit⟩
      have hstep : RunInv s0 i (NOT lit) (PS.step probing jump lv (NOT lit) st e)
          (done ++ [e]) false := by
        cases e with
        | bin b => exact step_bin H probing jump hlv'
        | large b r => exact step_large H probing jump lv
      have := ih _ _ hstep (ws_step H hw probing jump lv) (just_step H hj hjc probing jump hlv)
        (by rw [hsplit]; simp)
      simpa using this


/-! ### Levels of the assigned literals

Every literal assigned while propagating `lit` has level at least the level of `lit`: a binary
clause assigns at the level of `lit`, a large clause at the maximum level of its other literals,
which include the watch `NOT lit` (`kissat_assignment_level`). -/

/-- The literals the run puts on the trail have level at least `m`. -/
def LvlNew (s0 : Solver) (m : Nat) (st : PS) : Prop :=
  ∀ p l, s0.trailL.length ≤ p → (V s0 st).trailL[p]? = some l → m ≤ (V s0 st).lvl l

theorem LvlNew.init (s0 : Solver) (m : Nat) (cold : Solver) : LvlNew s0 m (PS.init s0 cold) := by
  intro p l hp hl
  have := (List.getElem?_eq_some_iff.mp hl).1
  exact absurd this (by show ¬ p < s0.trailL.length; omega)

theorem LvlNew.same {s0 : Solver} {m : Nat} {st st' : PS} (h : LvlNew s0 m st) (ha : st'.a = st.a) :
    LvlNew s0 m st' := by
  intro p l hp hl
  have e1 : (V s0 st').trailL = (V s0 st).trailL := by simp [V, trailL, ha]
  have e2 : (V s0 st').lvl l = (V s0 st).lvl l := by simp [V, lvl, ha]
  rw [e1] at hl; rw [e2]; exact h p l hp hl

theorem LvlNew.assign {s0 : Solver} {m : Nat} {st : PS} (h : LvlNew s0 m st) (hc : (V s0 st).Core)
    {probing : Bool} {k : UInt32} {bb : Bool} {x : Lit} {rr : UInt32}
    (hx : (V s0 st).ValidLit x) (hun : ¬ (V s0 st).IsTrue x ∧ ¬ (V s0 st).IsFalse x) (hk : m ≤ k.toNat) :
    LvlNew s0 m { st with a := st.a.assign probing k bb x rr } := by
  intro p l hp hl
  rw [V_withAssign] at hl ⊢
  rw [assign_trailL] at hl
  rw [assign_lvl hc.sizes hx]
  by_cases hpl : p < (V s0 st).trailL.length
  · rw [List.getElem?_append_left hpl] at hl
    have hlt : (V s0 st).IsTrue l := hc.trailTrue l (List.mem_of_getElem? hl)
    have hne : IDX l ≠ IDX x := by
      intro e
      rcases (IDX_eq_iff l x).mp e with e | e
      · subst e; exact hun.1 hlt
      · subst e
        have := (hc.valCons (NOT x)).1.mp hlt
        rw [NOT_NOT] at this; exact hun.2 this
    rw [ite_eq_right_iff.mpr (fun e => absurd e hne)]; exact h p l hp hl
  · have hlen := (List.getElem?_eq_some_iff.mp hl).1
    simp only [List.length_append, List.length_singleton] at hlen
    have hpe : p = (V s0 st).trailL.length := by omega
    subst hpe
    rw [List.getElem?_append_right (Nat.le_refl _)] at hl
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hl
    subst hl
    rw [ite_eq_left rfl]; exact hk

theorem lvlNew_step {s0 : Solver} {i : Nat} {lit : Lit} {st : PS} {done rest : List WEntry} {e : WEntry}
    (H : StepHyp s0 i lit st done rest e false) (hl : LvlNew s0 (s0.lvl lit) st) (probing jump : Bool)
    {lv : UInt32} (hlv : lv.toNat = s0.lvl lit) :
    LvlNew s0 (s0.lvl lit) (PS.step probing jump lv (NOT lit) st e) := by
  cases e with
  | bin b =>
    have hbw : s0.BinWatched (NOT lit) b := H.mem
    obtain ⟨_, _, hvb, _⟩ := H.ctx.ws.bin _ _ hbw
    unfold PS.step
    simp only
    split
    · exact hl.same rfl
    split
    · exact hl.same rfl
    rename_i h1 h2
    have hun : ¬ (V s0 st).IsTrue b ∧ ¬ (V s0 st).IsFalse b :=
      ⟨fun h => h1 ((isTrue_iff_vTrue _ _).mp h), fun h => h2 ((isFalse_iff_vFalse _ _).mp h)⟩
    exact LvlNew.same (st := { st with a := st.a.assign probing lv true b _ })
      (hl.assign H.run.core hvb hun (by rw [hlv]; exact Nat.le_refl _)) rfl
  | large b r =>
    unfold PS.step
    simp only
    by_cases hbt : vTrue (st.a.values.get! b.toNat) = true
    · rw [ite_eq_left hbt]; exact hl.same rfl
    rw [ite_eq_right hbt]
    have hr0 := (H.ctx.ws.refOK _ _ _ H.mem).1
    have hgeq : st.arena.garbage r = s0.arena.garbage r := by
      unfold garbage flag; rw [H.run.arena.word0 r hr0]
    by_cases hg : st.arena.garbage r = true
    · rw [ite_eq_left hg]; exact hl
    rw [ite_eq_right hg]
    have F := H.largeFacts (by rw [← hgeq]; simpa using hg)
    by_cases hot : vTrue (st.a.values.get! (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit).toNat) = true
    · rw [ite_eq_left hot]; exact hl.same rfl
    rw [ite_eq_right hot]
    generalize (if findReplacement st.arena st.a.values r (st.arena.searched r).toNat
        (st.arena.size r).toNat < (st.arena.size r).toNat then
        findReplacement st.arena st.a.values r (st.arena.searched r).toNat (st.arena.size r).toNat
      else if findReplacement st.arena st.a.values r 2 (st.arena.searched r).toNat <
        (st.arena.searched r).toNat then findReplacement st.arena st.a.values r 2 (st.arena.searched r).toNat
      else (st.arena.size r).toNat) = R
    by_cases hRs : R < (st.arena.size r).toNat
    · rw [ite_eq_left hRs]; exact hl.same rfl
    rw [ite_eq_right hRs]
    by_cases h1 : (st.a.values.get! (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit).toNat != 0) = true
    · rw [ite_eq_left h1]; exact hl.same rfl
    rw [ite_eq_right h1]
    have hle := (le_asgAssignmentLevel st.arena st.a.aLevel
      (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit) r 0 (st.arena.size r).toNat 0).2
    generalize hother : st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit = other at h1 hle ⊢
    have hw := F.watch
    rw [hother] at hw
    have hmem : other ∈ st.arena.litsL r := by
      rcases hw with ⟨_, h⟩ | ⟨_, h⟩
      · rw [← h]; exact lit_mem_litsL _ _ _ (by have := F.size3; omega)
      · rw [← h]; exact lit_mem_litsL _ _ _ (by have := F.size3; omega)
    have hv0 : st.a.values.get! other.toNat = 0 := by simpa using h1
    have hun : ¬ (V s0 st).IsTrue other ∧ ¬ (V s0 st).IsFalse other := by
      constructor
      · intro h; have : st.a.values.get! other.toNat = VAL_TRUE := h; rw [hv0] at this; simp [VAL_TRUE] at this
      · intro h; have : st.a.values.get! other.toNat = VAL_FALSE := h; rw [hv0] at this; simp [VAL_FALSE] at this
    have hvalid := F.valid other hmem
    -- `NOT lit` is the other watch
    have hne : NOT lit ≠ other := fun e => hun.2 (e ▸ H.notLitFalse)
    obtain ⟨k, hk, hkl⟩ : ∃ k, k < (st.arena.size r).toNat ∧ st.arena.lit r k = NOT lit := by
      rcases hw with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨0, by have := F.size3; omega, h⟩
      · exact ⟨1, by have := F.size3; omega, h⟩
    have hlk := hle k (Nat.zero_le _) hk (by rw [hkl]; exact hne)
    rw [hkl, IDX_NOT] at hlk
    generalize asgAssignmentLevel st.arena st.a.aLevel other r 0 (st.arena.size r).toNat 0 = al at hlk ⊢
    refine LvlNew.same (st := { st with a := st.a.assign probing al false other r })
      (hl.assign H.run.core hvalid hun ?_) rfl
    rw [← (H.run.persist lit H.ctx.litTrue).2]
    exact UInt32.le_iff_toNat_le.mp hlk

theorem run_lvlNew {s0 : Solver} {i : Nat} {lit : Lit} (hctx : Ctx s0 i lit) (probing jump : Bool)
    {lv : UInt32} (hlv : lv.toNat = s0.lvl lit) :
    ∀ (es : List WEntry) (st : PS) (done : List WEntry), RunInv s0 i (NOT lit) st done false →
    LvlNew s0 (s0.lvl lit) st → s0.entries (NOT lit) = done ++ es →
    LvlNew s0 (s0.lvl lit) (PS.run probing jump lv (NOT lit) st es) := by
  have hlv' : lv.toNat ≤ s0.level.toNat := by
    rw [hlv]; exact hctx.levelOK.trueLe lit hctx.litTrue
  intro es
  induction es with
  | nil => intro st done _ hl _; simpa [PS.run] using hl
  | cons e es ih =>
    intro st done h hl hsplit
    by_cases hres : st.res.isSome
    · rw [PS.run_of_res st hres]; exact hl.same rfl
    · have hres' : st.res = none := by simpa using hres
      rw [PS.run_cons_none st hres']
      have H : StepHyp s0 i lit st done es e false := ⟨hctx.toS, h, fun _ => hres', hsplit⟩
      have hstep : RunInv s0 i (NOT lit) (PS.step probing jump lv (NOT lit) st e) (done ++ [e]) false := by
        cases e with
        | bin b => exact step_bin H probing jump hlv'
        | large b r => exact step_large H probing jump lv
      exact ih _ _ hstep (lvlNew_step H hl probing jump hlv) (by rw [hsplit]; simp)

end Solver
end LeanKissat
