import LeanKissat.Proofs.CompactChain

/-!
# The search invariant of a renamed state

`Ren R a b` and the search invariant of `a` (for the formula `Φ`) give the search invariant of `b`
for the renamed formula `PhiR R Φ`.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The formula on the new variables: an assignment of the old variables renamed. -/
def PhiR (R : RenMap) (Φ : (Nat → Bool) → Prop) : (Nat → Bool) → Prop :=
  fun β' => ∃ β, Φ β ∧ ∀ v < R.n', β' v = β (R.σ v)

theorem sign_eq_mod (l : Lit) : (l &&& 1 != 0) = Decidable.decide (l.toNat % 2 = 1) := by
  rw [← NEGATED_eq]; rfl

namespace RenMap

theorem sign_rL (R : RenMap) {x : Lit} (hx : R.KL x) : (R.rL x &&& 1 != 0) = (x &&& 1 != 0) := by
  rw [sign_eq_mod, sign_eq_mod, rL_toNat R hx]; congr 1; apply propext; omega

theorem litVal_rL (R : RenMap) {β β' : Nat → Bool} (hag : ∀ v < R.n', β' v = β (R.σ v)) {x : Lit}
    (hx : R.KL x) : litVal β' (R.rL x) = litVal β x := by
  unfold litVal
  rw [hag _ (rL_lt R hx), idx_rL R hx, (R.kρ _ hx).2.2, sign_rL R hx]

theorem sL_not (R : RenMap) {y : Lit} (hy : (IDX y).toNat < R.n') : R.sL (NOT y) = NOT (R.sL y) := by
  have hy' : (IDX (NOT y)).toNat < R.n' := by rw [IDX_NOT]; exact hy
  apply UInt32.toNat_inj.mp
  have hNx : (NOT y).toNat / 2 = y.toNat / 2 := by rw [NOT_toNat_of]; split <;> omega
  have hNm : (NOT y).toNat % 2 = 1 - y.toNat % 2 := by rw [NOT_toNat_of]; split <;> omega
  rw [sL_toNat R hy', hNx, hNm, NOT_toNat_of, sL_toNat R hy]
  split <;> omega

end RenMap


/-! ### Values, levels and the trail -/

theorem Ren.isTrue {R : RenMap} {a b : Solver} (hR : Ren R a b) (y : Lit) :
    b.IsTrue y ↔ (IDX y).toNat < R.n' ∧ a.IsTrue (R.sL y) := by
  unfold IsTrue; rw [hR.val]
  by_cases hy : (IDX y).toNat < R.n'
  · rw [ite_eq_left hy]; exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
  · rw [ite_eq_right hy]; exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 hy⟩

theorem Ren.isFalse {R : RenMap} {a b : Solver} (hR : Ren R a b) (y : Lit) :
    b.IsFalse y ↔ (IDX y).toNat < R.n' ∧ a.IsFalse (R.sL y) := by
  unfold IsFalse; rw [hR.val]
  by_cases hy : (IDX y).toNat < R.n'
  · rw [ite_eq_left hy]; exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
  · rw [ite_eq_right hy]; exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 hy⟩

theorem Ren.isTrue_rL {R : RenMap} {a b : Solver} (hR : Ren R a b) {x : Lit} (hx : R.KL x) :
    b.IsTrue (R.rL x) ↔ a.IsTrue x := by
  rw [hR.isTrue, R.sL_rL hx]; exact ⟨fun h => h.2, fun h => ⟨R.rL_lt hx, h⟩⟩

theorem Ren.isFalse_rL {R : RenMap} {a b : Solver} (hR : Ren R a b) {x : Lit} (hx : R.KL x) :
    b.IsFalse (R.rL x) ↔ a.IsFalse x := by
  rw [hR.isFalse, R.sL_rL hx]; exact ⟨fun h => h.2, fun h => ⟨R.rL_lt hx, h⟩⟩

theorem Ren.lvl_sL {R : RenMap} {a b : Solver} (hR : Ren R a b) {y : Lit} (hy : (IDX y).toNat < R.n') :
    b.lvl y = a.lvl (R.sL y) := by
  unfold Solver.lvl; rw [hR.lvl _ hy, R.idx_sL hy]

theorem Ren.lvl_rL {R : RenMap} {a b : Solver} (hR : Ren R a b) {x : Lit} (hx : R.KL x) :
    b.lvl (R.rL x) = a.lvl x := by
  rw [hR.lvl_sL (R.rL_lt hx), R.sL_rL hx]

theorem Ren.mem_trail {R : RenMap} {a b : Solver} (hR : Ren R a b) {y : Lit} :
    y ∈ b.trailL ↔ ∃ x ∈ a.trailL, y = R.rL x := by
  rw [hR.trail, List.mem_map]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩

theorem Ren.core {R : RenMap} {a b : Solver} (hR : Ren R a b) (hc : a.Core) : b.Core := by
  have hn' : b.vars.toNat = R.n' := hR.vars.2
  refine ⟨fun y => ?_, fun y hy => ?_, fun y hy => ?_, fun y => by unfold Solver.lvl; rw [IDX_NOT],
    ⟨by rw [hn']; exact hR.asz.1, by rw [hn']; exact hR.asz.2.1⟩, fun j => ?_⟩
  · by_cases hy : (IDX y).toNat < R.n'
    · have hy' : (IDX (NOT y)).toNat < R.n' := by rw [IDX_NOT]; exact hy
      rw [hR.isTrue, hR.isFalse, hR.isFalse, R.sL_not hy]
      have h1 := hc.valCons (R.sL y)
      exact ⟨⟨fun ⟨_, h⟩ => ⟨hy', h1.1.mp h⟩, fun ⟨_, h⟩ => ⟨hy, h1.1.mpr h⟩⟩,
        fun ⟨⟨_, h2⟩, ⟨_, h3⟩⟩ => h1.2 ⟨h2, h3⟩⟩
    · have hy' : ¬ (IDX (NOT y)).toNat < R.n' := by rw [IDX_NOT]; exact hy
      rw [hR.isTrue, hR.isFalse, hR.isFalse]
      exact ⟨⟨fun h => absurd h.1 hy, fun h => absurd h.1 hy'⟩, fun h => hy h.1.1⟩
  · obtain ⟨hyn, ht⟩ := (hR.isTrue y).mp hy
    rcases hc.trueOnTrail _ ht with hm | hm
    · left; rw [hR.mem_trail]; exact ⟨_, hm, (R.rL_sL hyn).symm⟩
    · right; rw [hR.lvl_sL hyn]; exact hm
  · obtain ⟨x, hx, rfl⟩ := hR.mem_trail.mp hy
    exact (hR.isTrue_rL (hR.trailK x hx).kl).mpr (hc.trailTrue x hx)
  · by_cases hj : j < 2 * R.n'
    · have hjl : (UInt32.ofNat j).toNat = j := UInt32.toNat_ofNat_of_lt' (by
        have := R.le; have := R.small; simp [UInt32.size]; omega)
      have e := hR.val (UInt32.ofNat j)
      rw [hjl] at e
      rw [e]
      split
      · exact hc.domain _
      · left; rfl
    · left; exact hR.vz j (by omega)


/-! ### The fields kept by the renaming -/

theorem Ren.level {R : RenMap} {a b : Solver} (hR : Ren R a b) : b.level = a.level := by
  have := congrArg Solver.level hR.strip; exact this
theorem Ren.frameTrail {R : RenMap} {a b : Solver} (hR : Ren R a b) : b.frameTrail = a.frameTrail := by
  have := congrArg Solver.frameTrail hR.strip; exact this
theorem Ren.frameUsed {R : RenMap} {a b : Solver} (hR : Ren R a b) : b.frameUsed = a.frameUsed := by
  have := congrArg Solver.frameUsed hR.strip; exact this
theorem Ren.levels {R : RenMap} {a b : Solver} (hR : Ren R a b) : b.levels = a.levels := by
  have := congrArg Solver.levels hR.strip; exact this
theorem Ren.shrinkable {R : RenMap} {a b : Solver} (hR : Ren R a b) : b.shrinkable = a.shrinkable := by
  have := congrArg Solver.shrinkable hR.strip; exact this
theorem Ren.analyzed {R : RenMap} {a b : Solver} (hR : Ren R a b) : b.analyzed = a.analyzed := by
  have := congrArg Solver.analyzed hR.strip; exact this
theorem Ren.fdsz {R : RenMap} {a b : Solver} (hR : Ren R a b) : b.frameDecision.size = a.frameDecision.size := by
  have := congrArg (fun x : Solver => x.frameDecision.size) hR.strip; exact this
theorem Ren.propagate {R : RenMap} {a b : Solver} (hR : Ren R a b) : b.propagate = a.propagate := by
  have := congrArg Solver.propagate hR.strip; exact this
theorem Ren.framesL {R : RenMap} {a b : Solver} (hR : Ren R a b) : b.framesL = a.framesL := by
  unfold Solver.framesL; rw [hR.frameTrail]
theorem Ren.pushLevel {R : RenMap} {a b : Solver} (hR : Ren R a b) (p : Nat) : b.pushLevel p = a.pushLevel p := by
  unfold Solver.pushLevel; rw [hR.framesL]
theorem Ren.trail_len {R : RenMap} {a b : Solver} (hR : Ren R a b) : b.trailL.length = a.trailL.length := by
  rw [hR.trail, List.length_map]

theorem Ren.trail_get? {R : RenMap} {a b : Solver} (hR : Ren R a b) (p : Nat) :
    b.trailL[p]? = (a.trailL[p]?).map R.rL := by
  rw [hR.trail, List.getElem?_map]

/-- The decision invariant under the renaming: decisions are on the trail, so they are kept and
  unfixed, and `compact_frames` renames them. -/
theorem Ren.decOK {R : RenMap} {a b : Solver} (hR : Ren R a b) (hc : a.Core) (h : a.LevelOK) : b.DecOK := by
  obtain ⟨D1, D2⟩ := h.dec
  refine ⟨fun y hy hp hb hr => ?_, fun L h0 hL => ?_⟩
  · obtain ⟨hyn, ht⟩ := (hR.isTrue y).mp hy
    rw [hR.lvl_sL hyn] at hp ⊢
    have hm : R.sL y ∈ a.trailL := by
      rcases hc.trueOnTrail _ ht with hm | hm
      · exact hm
      · omega
    have hK := hR.trailK _ hm
    have hiv : (IDX y).toNat < R.n' := hyn
    have hσ : (IDX (R.sL y)).toNat = R.σ (IDX y).toNat := R.idx_sL hyn
    have hfx : ¬ R.fx (R.σ (IDX y).toNat) := by rw [← hσ]; exact hK.2
    have hb' : a.isBinaryReason (IDX (R.sL y)) = false := by
      have e := hR.bits _ hiv hfx
      unfold isBinaryReason abit abits at hb ⊢; rw [hσ, ← e]; exact hb
    have hr' : a.reasonIdx (IDX (R.sL y)) = DECISION_REASON := by
      have hb2 : (a.asg.aBits.get! (R.σ (IDX y).toNat) &&& ABits.binary != 0) = false := by
        unfold isBinaryReason abit abits at hb'; rw [hσ] at hb'; exact hb'
      have e := (hR.reason _ hiv hfx).1 hb2
      unfold reasonIdx at hr ⊢; rw [hσ, ← e]; exact hr
    obtain ⟨f, hf1, hf2⟩ := D1 _ ht hp hb' hr'
    refine ⟨f, by rw [hR.framesL]; exact hf1, ?_⟩
    rw [hR.trail_get?, hf2, Option.map_some, R.rL_sL hyn]
  · rw [hR.level] at hL
    obtain ⟨f, hf1, hf2, hf3⟩ := D2 L h0 hL
    have hK := hR.trailK _ (List.mem_of_getElem? hf2)
    have hLs : L < a.frameDecision.size := by
      have e1 := h.len; have e2 := h.fsz; have e3 := h.frames0
      have e4 : a.framesL.length = a.frameTrail.size - 1 := by simp [Solver.framesL]
      omega
    have e := hR.fdec L h0 hLs hK
    refine ⟨f, by rw [hR.framesL]; exact hf1, ?_, ?_⟩
    · rw [hR.trail_get?, hf2, Option.map_some, e]
    · rw [e, hR.lvl_rL hK.kl]; exact hf3

theorem Ren.levelOK {R : RenMap} {a b : Solver} (hR : Ren R a b) (hc : a.Core) (h : a.LevelOK) : b.LevelOK := by
  refine ⟨fun y hy => ?_, fun p l hl => ?_, by rw [hR.framesL]; exact h.sorted, by rw [hR.framesL, hR.level]; exact h.len,
    fun f hf => by rw [hR.framesL] at hf; rw [hR.propagate]; exact h.framesLe f hf,
    by rw [hR.propagate, hR.trail_len]; exact h.propLe, by rw [hR.framesL]; exact h.strict,
    fun f hf => by rw [hR.framesL] at hf; rw [hR.trail_len]; exact h.framesLt f hf,
    by rw [hR.frameTrail]; exact h.frames0, by rw [hR.fdsz, hR.frameTrail]; exact h.fsz, hR.decOK hc h,
    by rw [hR.frameUsed, hR.frameTrail]; exact h.usz, UsedIn.congr hR.frameUsed hR.levels h.uin, ?_⟩
  · obtain ⟨hyn, ht⟩ := (hR.isTrue y).mp hy
    rw [hR.lvl_sL hyn, hR.level]; exact h.trueLe _ ht
  · rw [hR.trail_get?] at hl
    cases e : a.trailL[p]? with
    | none => rw [e] at hl; simp at hl
    | some x =>
      rw [e] at hl; simp at hl; subst hl
      have hx : x ∈ a.trailL := List.mem_of_getElem? e
      rw [hR.lvl_rL (hR.trailK x hx).kl, hR.pushLevel]; exact h.pushLe p x e
  · refine ⟨hR.tsz, fun p l hp hl => ?_⟩
    rw [hR.trail_get?] at hp
    cases e : a.trailL[p]? with
    | none => rw [e] at hp; simp at hp
    | some x =>
      rw [e] at hp; simp at hp; subst hp
      have hK := hR.trailK x (List.mem_of_getElem? e)
      rw [hR.lvl_rL hK.kl] at hl
      have hk := R.kρ _ hK.1
      have hρ := R.idx_rL hK.kl
      have e2 : b.trailIdx (IDX (R.rL x)) = a.trailIdx (IDX x) := by
        unfold trailIdx; rw [hρ, hR.atrail _ hk.2.1 (by rw [hk.2.2]; exact hK.2), hk.2.2]
      rw [e2]; exact h.tpos.pos p x e hl

theorem Ren.rsizes {R : RenMap} {a b : Solver} (hR : Ren R a b) (h : a.ReasonSizes) : b.ReasonSizes := by
  have hn' : b.vars.toNat = R.n' := hR.vars.2
  refine ⟨by rw [hn']; exact hR.asz.2.2.1, by rw [hn']; exact hR.asz.2.2.2, fun j hj => hR.vz j (by rw [hn'] at hj; exact hj),
    ?_, ?_⟩
  · rw [hR.trail, List.map_map]
    have hinj : ∀ x ∈ a.trailL, ∀ x' ∈ a.trailL, (IDX ∘ R.rL) x = (IDX ∘ R.rL) x' → IDX x = IDX x' := by
      intro x hx x' hx' e
      simp only [Function.comp] at e
      have k1 := (hR.trailK x hx).kl
      have k2 := (hR.trailK x' hx').kl
      have := congrArg UInt32.toNat e
      rw [R.idx_rL k1, R.idx_rL k2] at this
      have h1 := (R.kρ _ k1).2.2
      have h2 := (R.kρ _ k2).2.2
      apply UInt32.toNat_inj.mp
      rw [← h1, ← h2, this]
    have hnd := h.2.2.2.1
    rw [List.nodup_iff_pairwise_ne] at hnd ⊢
    rw [List.pairwise_map] at hnd ⊢
    exact List.Pairwise.imp_of_mem (fun hx hx' hne e => hne (hinj _ hx _ hx' e)) hnd
  · have hu := (ufCount_iff a).mp h.2.2.2.2
    rw [ufCount_iff, hR.unflushed, ← hu, hR.trail, List.countP_map]
    apply List.countP_congr
    intro x hx
    simp only [Function.comp, hR.lvl_rL (hR.trailK x hx).kl]


/-! ### Clauses and watches -/

theorem Ren.refsL {R : RenMap} {a b : Solver} (hR : Ren R a b) : b.refsL = a.refsL := hR.arena.chain

theorem Ren.garbage {R : RenMap} {a b : Solver} (hR : Ren R a b) {r : Ref} (hr : r ∈ a.refsL) :
    b.arena.garbage r = a.arena.garbage r := by
  unfold Arena.garbage; exact flag_eq_of_word0 (hR.arena.cl r hr).1 _

theorem Ren.liveRef {R : RenMap} {a b : Solver} (hR : Ren R a b) (r : Ref) : b.LiveRef r ↔ a.LiveRef r := by
  unfold LiveRef; rw [hR.refsL]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← hR.garbage h1]; exact h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rw [hR.garbage h1]; exact h2⟩⟩

theorem Ren.clauseL {R : RenMap} {a b : Solver} (hR : Ren R a b) {r : Ref} (hr : r ∈ a.refsL) :
    b.clauseL r = (a.clauseL r).map R.rL := by
  obtain ⟨_, _, c3, c4⟩ := hR.arena.cl r hr
  unfold Solver.clauseL; rw [c3, List.map_map]
  apply List.map_congr_left
  intro i hi; simp at hi; exact c4 i hi

theorem Ren.clK {R : RenMap} {a b : Solver} (hR : Ren R a b) {r : Ref} (hr : r ∈ a.refsL) :
    ∀ x ∈ a.clauseL r, R.KA x := by
  intro x hx
  unfold Solver.clauseL at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hR.arena.kept r hr i (by simpa using hi)

theorem Ren.lit_rL {R : RenMap} {a b : Solver} (hR : Ren R a b) {r : Ref} (hr : r ∈ a.refsL) {i : Nat}
    (hi : i < (a.arena.size r).toNat) : b.arena.lit r i = R.rL (a.arena.lit r i) := (hR.arena.cl r hr).2.2.2 i hi

theorem countRef_map (m : Lit → Lit) (r : Ref) : ∀ L : List WEntry, countRef r (L.map (renE m)) = countRef r L
  | [] => rfl
  | .bin _ :: es => by simp only [List.map_cons, renE, countRef]; exact countRef_map m r es
  | .large _ _ :: es => by simp only [List.map_cons, renE, countRef]; rw [countRef_map m r es]

theorem Ren.entries_rL {R : RenMap} {a b : Solver} (hR : Ren R a b) {x : Lit} (hx : R.KL x) :
    b.entries (R.rL x) = (a.entries x).map (renE R.rL) := by
  rw [hR.ent, ite_eq_left (R.rL_lt hx), R.sL_rL hx]

theorem Ren.binWatched {R : RenMap} {a b : Solver} (hR : Ren R a b) (x y : Lit) :
    b.BinWatched x y ↔ (IDX x).toNat < R.n' ∧ ∃ o, a.BinWatched (R.sL x) o ∧ y = R.rL o := by
  unfold BinWatched
  rw [hR.ent]
  by_cases hx : (IDX x).toNat < R.n'
  · rw [ite_eq_left hx]
    constructor
    · intro h
      obtain ⟨e, he, he'⟩ := List.mem_map.mp h
      cases e with
      | bin o => simp only [renE, WEntry.bin.injEq] at he'; exact ⟨hx, o, he, he'.symm⟩
      | large _ _ => simp [renE] at he'
    · rintro ⟨_, o, ho, rfl⟩; exact List.mem_map.mpr ⟨_, ho, rfl⟩
  · rw [ite_eq_right hx]; simp [hx]

theorem Ren.binK {R : RenMap} {a b : Solver} (hR : Ren R a b) {x o : Lit} (hx : (IDX x).toNat < R.n')
    (h : a.BinWatched (R.sL x) o) : R.KA o := by
  have := hR.entK x hx _ h; exact this

/-- The database of the renamed state is the renamed database. -/
theorem Ren.inDB {R : RenMap} {a b : Solver} (hR : Ren R a b) (c : List Lit) :
    b.InDB c ↔ ∃ d, a.InDB d ∧ (∀ x ∈ d, R.KL x) ∧ c = d.map R.rL := by
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨x, y, hxy, rfl⟩)
    · have hra := (hR.liveRef r).mp hr
      exact ⟨a.clauseL r, Or.inl ⟨r, hra, rfl⟩, fun x hx => (hR.clK hra.1 x hx).kl, hR.clauseL hra.1⟩
    · obtain ⟨hx, o, ho, rfl⟩ := (hR.binWatched x _).mp hxy
      refine ⟨[R.sL x, o], Or.inr ⟨_, _, ho, rfl⟩, ?_, by simp [R.rL_sL hx]⟩
      intro z hz; simp at hz
      rcases hz with rfl | rfl
      · exact R.sL_K hx
      · exact (hR.binK hx ho).kl
  · rintro ⟨d, (⟨r, hr, rfl⟩ | ⟨x, o, hxo, rfl⟩), hK, rfl⟩
    · exact Or.inl ⟨r, (hR.liveRef r).mpr hr, (hR.clauseL hr.1).symm⟩
    · have hxK : R.KL x := hK x (by simp)
      refine Or.inr ⟨R.rL x, R.rL o, ?_, by simp⟩
      exact (hR.binWatched _ _).mpr ⟨R.rL_lt hxK, o, by rw [R.sL_rL hxK]; exact hxo, rfl⟩


theorem Ren.delayed {R : RenMap} {a b : Solver} (hR : Ren R a b) : b.delayed = a.delayed := by
  have := congrArg Solver.delayed hR.strip; exact this

theorem count_bin_renE (R : RenMap) {z : Lit} (hz : (IDX z).toNat < R.n') : ∀ (L : List WEntry),
    (∀ o, WEntry.bin o ∈ L → R.KL o) → (L.map (renE R.rL)).count (.bin z) = L.count (.bin (R.sL z))
  | [], _ => rfl
  | e :: L, hL => by
    have ih := count_bin_renE R hz L (fun o ho => hL o (List.mem_cons_of_mem _ ho))
    cases e with
    | bin o =>
      have ho := hL o (List.mem_cons_self ..)
      simp only [List.map_cons, renE, List.count_cons, ih, beq_iff_eq, WEntry.bin.injEq]
      have : (R.rL o = z) ↔ (o = R.sL z) := ⟨fun e => by rw [← e, R.sL_rL ho], fun e => by rw [e, R.rL_sL hz]⟩
      simp only [this]
    | large bl r =>
      simp only [List.map_cons, renE, List.count_cons, ih, beq_iff_eq, reduceCtorEq]

theorem count_bin_renE_out (R : RenMap) {z : Lit} (hz : ¬ (IDX z).toNat < R.n') : ∀ (L : List WEntry),
    (∀ o, WEntry.bin o ∈ L → R.KL o) → (L.map (renE R.rL)).count (.bin z) = 0 := by
  intro L hL
  apply List.count_eq_zero.mpr
  intro hm
  obtain ⟨e, he, hee⟩ := List.mem_map.mp hm
  cases e with
  | bin o => simp only [renE, WEntry.bin.injEq] at hee; exact hz (hee ▸ R.rL_lt (hL o he))
  | large _ _ => simp [renE] at hee

theorem Ren.binCnt {R : RenMap} {a b : Solver} (hR : Ren R a b) (hw : a.WatchStruct) :
    ∀ x y, (b.entries x).count (.bin y) = (b.entries y).count (.bin x) := by
  have hK : ∀ x, (IDX x).toNat < R.n' → ∀ o, WEntry.bin o ∈ a.entries (R.sL x) → R.KL o :=
    fun x hx o ho => (hR.binK hx ho).kl
  intro x y
  rw [hR.ent x, hR.ent y]
  by_cases hx : (IDX x).toNat < R.n' <;> by_cases hy : (IDX y).toNat < R.n'
  · rw [ite_eq_left hx, ite_eq_left hy, count_bin_renE R hy _ (hK x hx), count_bin_renE R hx _ (hK y hy)]
    exact hw.binCnt _ _
  · rw [ite_eq_left hx, ite_eq_right hy, count_bin_renE_out R hy _ (hK x hx)]; rfl
  · rw [ite_eq_right hx, ite_eq_left hy, count_bin_renE_out R hx _ (hK y hy)]; rfl
  · rw [ite_eq_right hx, ite_eq_right hy]; rfl

theorem Ren.ws {R : RenMap} {a b : Solver} (hR : Ren R a b) (hw : a.WatchStruct) : b.WatchStruct := by
  have hn' : b.vars.toNat = R.n' := hR.vars.2
  have hle := R.le
  have hsm := R.small
  have hlit0 : ∀ r, a.LiveRef r → b.lit0 r = R.rL (a.lit0 r) := fun r hr =>
    hR.lit_rL hr.1 (by have := (hw.live r hr).1; omega)
  have hlit1 : ∀ r, a.LiveRef r → b.lit1 r = R.rL (a.lit1 r) := fun r hr =>
    hR.lit_rL hr.1 (by have := (hw.live r hr).1; omega)
  have hmem0 : ∀ r, a.LiveRef r → a.lit0 r ∈ a.clauseL r := fun r hr => by
    unfold Solver.clauseL Solver.lit0; exact List.mem_map.mpr ⟨0, by simp; have := (hw.live r hr).1; omega, rfl⟩
  have hmem1 : ∀ r, a.LiveRef r → a.lit1 r ∈ a.clauseL r := fun r hr => by
    unfold Solver.clauseL Solver.lit1; exact List.mem_map.mpr ⟨1, by simp; have := (hw.live r hr).1; omega, rfl⟩
  refine ⟨hR.words, fun l bl r h => ?_, fun r hr => ?_, fun x y hxy => ?_, by rw [hR.delayed]; exact hw.delayed,
    by rw [hn']; exact hR.wsz, by rw [hn']; omega, hR.binCnt hw, fun l hl => by
      rw [hR.ent, ite_eq_right (by rw [IDX_toNat]; omega)]⟩
  · rw [hR.ent] at h
    split at h
    · rename_i hl
      obtain ⟨e, he, he'⟩ := List.mem_map.mp h
      cases e with
      | bin _ => simp [renE] at he'
      | large bl' r' =>
        simp only [renE, WEntry.large.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        obtain ⟨hr, hg⟩ := hw.refOK _ bl' r' he
        refine ⟨by rw [hR.refsL]; exact hr, fun hgb => ?_⟩
        have hga : a.arena.garbage r' = false := by rw [← hR.garbage hr]; exact hgb
        obtain ⟨hl01, hbl⟩ := hg hga
        have hlive : a.LiveRef r' := ⟨hr, hga⟩
        refine ⟨?_, by rw [hR.clauseL hr]; exact List.mem_map.mpr ⟨bl', hbl, rfl⟩⟩
        rw [hlit0 r' hlive, hlit1 r' hlive, ← R.rL_sL hl]
        rcases hl01 with e | e
        · left; rw [e]
        · right; rw [e]
    · simp at h
  · have ha := (hR.liveRef r).mp hr
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hw.live r ha
    obtain ⟨_, c2, c3, _⟩ := hR.arena.cl r ha.1
    have hK := hR.clK ha.1
    refine ⟨by rw [c3]; exact l1, ?_, by rw [c2]; exact l3, by rw [c2, c3]; exact l4, ?_, ?_, ?_⟩
    · rw [hR.clauseL ha.1]
      rw [List.nodup_iff_pairwise_ne] at l2 ⊢
      rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun hx hy hne e => hne (R.rL_inj (hK _ hx).kl (hK _ hy).kl e)) l2
    · rw [hlit0 r ha, hR.entries_rL (hK _ (hmem0 r ha)).kl, countRef_map]; exact l5
    · rw [hlit1 r ha, hR.entries_rL (hK _ (hmem1 r ha)).kl, countRef_map]; exact l6
    · intro x hx
      rw [hR.clauseL ha.1] at hx
      obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
      show (IDX (R.rL x')).toNat < b.vars.toNat
      rw [hn']; exact R.rL_lt (hK x' hx').kl
  · obtain ⟨hx, o, ho, rfl⟩ := (hR.binWatched x y).mp hxy
    obtain ⟨hoS, _, _, hne⟩ := hw.bin _ o ho
    have hoK := (hR.binK hx ho).kl
    refine ⟨(hR.binWatched _ _).mpr ⟨R.rL_lt hoK, R.sL x, by rw [R.sL_rL hoK]; exact hoS, (R.rL_sL hx).symm⟩,
      by show (IDX x).toNat < b.vars.toNat; rw [hn']; exact hx,
      by show (IDX (R.rL o)).toNat < b.vars.toNat; rw [hn']; exact R.rL_lt hoK, fun e => hne ?_⟩
    rw [e, R.sL_rL hoK]


/-! ### Implied clauses -/

theorem implied_ren {R : RenMap} {Φ : (Nat → Bool) → Prop} {d : List Lit} (h : Implied Φ d)
    (hK : ∀ x ∈ d, R.KL x) : Implied (PhiR R Φ) (d.map R.rL) := by
  intro β' ⟨β, hβ, hag⟩
  obtain ⟨x, hx, hv⟩ := h β hβ
  exact ⟨R.rL x, List.mem_map_of_mem hx, by rw [R.litVal_rL hag (hK x hx)]; exact hv⟩

theorem Ren.roots {R : RenMap} {Φ : (Nat → Bool) → Prop} {a b : Solver} (hR : Ren R a b) (h : RootImplied Φ a) :
    RootImplied (PhiR R Φ) b := by
  intro y hy hl
  obtain ⟨hyn, ht⟩ := (hR.isTrue y).mp hy
  have := implied_ren (R := R) (h _ ht (by rw [← hR.lvl_sL hyn]; exact hl)) (by simp [R.sL_K hyn])
  simpa [R.rL_sL hyn] using this

theorem Ren.db {R : RenMap} {Φ : (Nat → Bool) → Prop} {a b : Solver} (hR : Ren R a b) (h : DBImplied Φ a) :
    DBImplied (PhiR R Φ) b := by
  intro c hc
  obtain ⟨d, hd, hK, rfl⟩ := (hR.inDB c).mp hc
  exact implied_ren (h d hd) hK

/-! ### Reasons -/

theorem Ren.binOf_rL {R : RenMap} {a b : Solver} (hR : Ren R a b) {x : Lit} (hx : R.KA x) :
    b.binOf (R.rL x) = a.binOf x := by
  unfold binOf isBinaryReason abit abits
  rw [(hR.toX.idx_K hx).2.1]

theorem Ren.reasonOf_rL {R : RenMap} {a b : Solver} (hR : Ren R a b) (hc : a.Core) {x : Lit} (hx : R.KA x) :
    (a.binOf x = false → b.reasonOf (R.rL x) = a.reasonOf x) ∧
    (a.binOf x = true → a.IsTrue x → b.reasonOf (R.rL x) = R.M (a.reasonOf x)) := by
  have hk := R.kρ _ hx.1
  have hf : ¬ R.fx (R.σ (R.ρ (IDX x).toNat)) := by rw [hk.2.2]; exact hx.2
  obtain ⟨e1, e2⟩ := hR.reason _ hk.2.1 hf
  rw [hk.2.2] at e1 e2
  unfold reasonOf reasonIdx binOf isBinaryReason abit abits
  rw [R.idx_rL hx.kl]
  exact ⟨fun hb => e1 hb, fun hb ht => e2 hb (asgF_of_true hc ht)⟩


theorem RenMap.KA_not (R : RenMap) {x : Lit} : R.KA (NOT x) ↔ R.KA x := by unfold RenMap.KA; rw [IDX_NOT]

theorem Ren.before {R : RenMap} {a b : Solver} (hR : Ren R a b) {p q : Lit} (h : a.Before p q) :
    b.Before (R.rL p) (R.rL q) := by
  unfold Before at *; rw [hR.trail]
  have := h.map R.rL; simpa using this

theorem Ren.ante {R : RenMap} {a b : Solver} (hR : Ren R a b) {x z : Lit} (hx : R.KL x) (hz : R.KL z)
    (h : a.Ante x z) : b.Ante (R.rL x) (R.rL z) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(hR.isFalse_rL hz).mpr h1, by rw [hR.lvl_rL hz, hR.lvl_rL hx]; exact h2, fun hl => ?_⟩
  rw [hR.lvl_rL hz] at hl
  have := hR.before (h3 hl)
  rwa [R.rL_not hz] at this

/-- The binary reason of a true literal above the root is a literal of a kept unfixed variable. -/
theorem bin_reason_KA {R : RenMap} {a : Solver} (hc : a.Core)
    (hKA : ∀ x, a.IsTrue x → 0 < a.lvl x → R.KA x)
    {x : Lit} (hf : a.IsFalse (a.reasonOf x)) (hpos : 0 < a.lvl (a.reasonOf x)) :
    R.KA (a.reasonOf x) := by
  have hnt : a.IsTrue (NOT (a.reasonOf x)) := by
    have := (hc.valCons (NOT (a.reasonOf x))).1; rw [NOT_NOT] at this; exact this.mpr hf
  have hnl : 0 < a.lvl (NOT (a.reasonOf x)) := by rw [hc.lvlVar]; exact hpos
  exact (R.KA_not).mp (hKA _ hnt hnl)

theorem Ren.reasons {R : RenMap} {a b : Solver} (hR : Ren R a b) (hc : a.Core) (hr : a.ReasonOK)
    (hKA : ∀ x, a.IsTrue x → 0 < a.lvl x → R.KA x)
    (hMK : ∀ x, R.KA x → R.M x = R.rL x) : b.ReasonOK := by
  intro y hy hl
  obtain ⟨hyn, ht⟩ := (hR.isTrue y).mp hy
  have hl' : 0 < a.lvl (R.sL y) := by rw [← hR.lvl_sL hyn]; exact hl
  have hK := hKA _ ht hl'
  rw [← R.rL_sL hyn]
  obtain ⟨r1, r2⟩ := hR.reasonOf_rL hc hK
  rcases hr _ ht hl' with ⟨hb, hd⟩ | ⟨hb, hante, hpos, hti⟩ | ⟨hb, hlive, htk, hante, htw⟩
  · left; exact ⟨by rw [hR.binOf_rL hK, hb], by rw [r1 hb, hd]⟩
  · right; left
    have hoK := bin_reason_KA hc hKA hante.1 hpos
    refine ⟨by rw [hR.binOf_rL hK, hb], ?_⟩
    rw [r2 hb ht, hMK _ hoK]
    exact ⟨hR.ante hK.kl hoK.kl hante, by rw [hR.lvl_rL hoK.kl]; exact hpos,
      by rw [hR.lvl_rL hoK.kl, hR.lvl_rL hK.kl]; exact hti⟩
  · right; right
    have hrN := hlive.1
    refine ⟨by rw [hR.binOf_rL hK, hb], by rw [r1 hb]; exact (hR.liveRef _).mpr hlive, ?_, fun z hz hzy => ?_, ?_⟩
    · rw [r1 hb, hR.clauseL hrN, ← List.map_take]; exact List.mem_map_of_mem htk
    · rw [r1 hb, hR.clauseL hrN] at hz
      obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
      have hzK := hR.clK hrN z' hz'
      exact hR.ante hK.kl hzK.kl (hante z' hz' (fun e => hzy (by rw [e])))
    · obtain ⟨z, hz, hzne, hzl⟩ := htw
      have hzK := hR.clK hrN z hz
      rw [r1 hb, hR.clauseL hrN]
      exact ⟨R.rL z, List.mem_map_of_mem hz, fun e => hzne (R.rL_inj hzK.kl hK.kl e),
        by rw [hR.lvl_rL hzK.kl, hR.lvl_rL hK.kl]; exact hzl⟩

theorem Ren.binImp {R : RenMap} {Φ : (Nat → Bool) → Prop} {a b : Solver} (hR : Ren R a b) (hc : a.Core)
    (hr : a.ReasonOK) (h : BinImplied Φ a)
    (hKA : ∀ x, a.IsTrue x → 0 < a.lvl x → R.KA x)
    (hMK : ∀ x, R.KA x → R.M x = R.rL x) : BinImplied (PhiR R Φ) b := by
  intro y hy hl hb
  obtain ⟨hyn, ht⟩ := (hR.isTrue y).mp hy
  have hl' : 0 < a.lvl (R.sL y) := by rw [← hR.lvl_sL hyn]; exact hl
  have hK := hKA _ ht hl'
  rw [← R.rL_sL hyn] at hb ⊢
  rw [hR.binOf_rL hK] at hb
  obtain ⟨_, r2⟩ := hR.reasonOf_rL hc hK
  have hf : a.IsFalse (a.reasonOf (R.sL y)) ∧ 0 < a.lvl (a.reasonOf (R.sL y)) := by
    rcases hr _ ht hl' with ⟨hb', _⟩ | ⟨_, hante, hpos, _⟩ | ⟨hb', _⟩
    · rw [hb] at hb'; simp at hb'
    · exact ⟨hante.1, hpos⟩
    · rw [hb] at hb'; simp at hb'
  have hoK := bin_reason_KA hc hKA hf.1 hf.2
  rw [r2 hb ht, hMK _ hoK]
  have := implied_ren (R := R) (h _ ht hl' hb) (by simp [hK.kl, hoK.kl])
  simpa using this


/-! ### The watch invariant -/

theorem Ren.mem_trail_rL {R : RenMap} {a b : Solver} (hR : Ren R a b) {x : Lit} (hx : R.KL x) :
    R.rL x ∈ b.trailL ↔ x ∈ a.trailL := by
  rw [hR.mem_trail]
  constructor
  · rintro ⟨z, hz, e⟩
    rw [R.rL_inj hx (hR.trailK z hz).kl e]; exact hz
  · intro h; exact ⟨x, h, rfl⟩

theorem Ren.trail_get?_rL {R : RenMap} {a b : Solver} (hR : Ren R a b) {x : Lit} (hx : R.KL x) (p : Nat) :
    b.trailL[p]? = some (R.rL x) ↔ a.trailL[p]? = some x := by
  rw [hR.trail_get?]
  cases e : a.trailL[p]? with
  | none => simp
  | some z =>
    have hz : z ∈ a.trailL := List.mem_of_getElem? e
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun h => R.rL_inj (hR.trailK z hz).kl hx h, fun h => by rw [h]⟩

theorem Ren.propFalse {R : RenMap} {a b : Solver} (hR : Ren R a b) {x : Lit} (hx : R.KL x) (P k : Nat) :
    b.PropFalseAt P (R.rL x) k ↔ a.PropFalseAt P x k := by
  have hnx : R.KL (NOT x) := (R.KL_not).mpr hx
  unfold PropFalseAt
  rw [hR.isFalse_rL hx, ← R.rL_not hx, hR.mem_trail_rL hnx, hR.lvl_rL hx]
  simp only [hR.trail_get?_rL hnx, hR.pushLevel]

theorem Ren.invSAt {R : RenMap} {a b : Solver} (hR : Ren R a b) {P : Nat} {d : List Lit} (hK : ∀ x ∈ d, R.KL x)
    (h : a.InvSAt P d) : b.InvSAt P (d.map R.rL) := by
  refine ⟨fun w0 w1 rest hc k0 k1 h0 h1 => ?_, fun w0 w1 rest hc k hy hl => ?_,
    fun w0 w1 x rest hc k hy hl => ?_⟩
  · match d, hc, hK with
    | x0 :: x1 :: rest', hc, hK =>
      simp only [List.map_cons, List.cons.injEq] at hc
      obtain ⟨rfl, rfl, _⟩ := hc
      have k0' := hK x0 (by simp)
      have k1' := hK x1 (by simp)
      obtain ⟨t, ht, htt, htl⟩ := h.1 x0 x1 rest' rfl k0 k1 ((hR.propFalse k0' P k0).mp h0) ((hR.propFalse k1' P k1).mp h1)
      exact ⟨R.rL t, List.mem_map_of_mem ht, (hR.isTrue_rL (hK t ht)).mpr htt, by rw [hR.lvl_rL (hK t ht)]; exact htl⟩
  · match d, hc, hK with
    | x0 :: x1 :: rest', hc, hK =>
      simp only [List.map_cons, List.cons.injEq] at hc
      obtain ⟨rfl, rfl, _⟩ := hc
      have k1' := hK x1 (by simp)
      obtain ⟨t, ht, htt, htl⟩ := h.2.1 x0 x1 rest' rfl k ((hR.propFalse k1' P k).mp hy) (by rw [← hR.lvl_rL k1']; exact hl)
      exact ⟨R.rL t, List.mem_map_of_mem ht, (hR.isTrue_rL (hK t ht)).mpr htt, by rw [hR.lvl_rL (hK t ht)]; exact htl⟩
  · match d, hc, hK with
    | x0 :: x1 :: x2 :: rest', hc, hK =>
      simp only [List.map_cons, List.cons.injEq] at hc
      obtain ⟨rfl, rfl, rfl, _⟩ := hc
      have k0' := hK x0 (by simp)
      obtain ⟨t, ht, htt, htl⟩ := h.2.2 x0 x1 x2 rest' rfl k ((hR.propFalse k0' P k).mp hy) (by rw [← hR.lvl_rL k0']; exact hl)
      exact ⟨R.rL t, List.mem_map_of_mem ht, (hR.isTrue_rL (hK t ht)).mpr htt, by rw [hR.lvl_rL (hK t ht)]; exact htl⟩

theorem Ren.invS {R : RenMap} {a b : Solver} (hR : Ren R a b) (h : ∀ c, a.InDB c → a.InvS c) :
    ∀ c, b.InDB c → b.InvS c := by
  intro c hc
  obtain ⟨d, hd, hK, rfl⟩ := (hR.inDB c).mp hc
  show b.InvSAt b.propagate _
  rw [hR.propagate]
  exact hR.invSAt hK (h d hd)


/-! ### The invariants -/

theorem Ren.sinv {R : RenMap} {Φ : (Nat → Bool) → Prop} {a b : Solver} (hR : Ren R a b) (h : SInv Φ a)
    (hshr : ∀ r ∈ a.refsL, a.arena.shrunken r = false)
    (hKA : ∀ x, a.IsTrue x → 0 < a.lvl x → R.KA x)
    (hMK : ∀ x, R.KA x → R.M x = R.rL x) : SInv (PhiR R Φ) b :=
  ⟨hR.core h.core, hR.levelOK h.core h.levelOK, hR.ws h.ws, hR.layout h.layout hshr,
    hR.reasons h.core h.reasons hKA hMK, hR.roots h.roots, hR.rsizes h.rsizes, hR.db h.db,
    hR.binImp h.core h.reasons h.binImp hKA hMK⟩

theorem phiR_unsat {R : RenMap} {Φ : (Nat → Bool) → Prop} (h : ¬ ∃ β', PhiR R Φ β') : ¬ ∃ β, Φ β :=
  fun ⟨β, hβ⟩ => h ⟨fun v => β (R.σ v), β, hβ, fun _ _ => rfl⟩

theorem phiR_sat {R : RenMap} {Φ : (Nat → Bool) → Prop} (h : ¬ ∃ β, Φ β) : ¬ ∃ β', PhiR R Φ β' :=
  fun ⟨_, β, hβ, _⟩ => h ⟨β, hβ⟩

/-- The database facts carry over to a renamed state. -/
theorem XInv.of_ren {R : RenMap} {a b : Solver} (hR : Ren R a b) (hx : XInv a) : XInv b := by
  have hli : LKey b = LKey a := by
    have := congrArg LKey hR.strip; exact this
  have hch := hR.arena.chain
  have hlive : ∀ r, b.LiveRef r → a.LiveRef r ∧ b.arena.redundant r = a.arena.redundant r := fun r ⟨h1, h2⟩ => by
    have h1' : r ∈ a.arena.chain 0 a.arena.sizeWards := by unfold refsL at h1; rw [hch] at h1; exact h1
    have w0 := (hR.arena.cl r h1').1
    have hg : b.arena.garbage r = a.arena.garbage r := by unfold Arena.garbage Arena.flag; rw [w0]
    exact ⟨⟨h1', by rw [← hg]; exact h2⟩, redundant_of_word0 w0⟩
  have hcl : ∀ r, a.LiveRef r → b.clauseL r = (a.clauseL r).map R.rL := fun r hr => by
    obtain ⟨-, -, hsz, hlit⟩ := hR.arena.cl r hr.1
    unfold clauseL; rw [hsz, List.map_map]; apply List.map_congr_left; intro i hi; simp at hi; exact hlit i hi
  have hk : ∀ r, a.LiveRef r → ∀ u ∈ a.clauseL r, R.KL u := fun r hr u hu => by
    unfold clauseL at hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    exact (hR.arena.kept r hr.1 i (List.mem_range.mp hi)).kl
  refine ⟨hx.li.mono (LKey.li hli) hlive, hx.fr.mono (LKey.fr hli) hlive
    (fun x hx' => by unfold refsL at *; rw [hch]; exact hx'), fun r hr => ?_, fun x y hxy => ?_,
    hx.rclr.of_word0 (fun r hr => ⟨(hlive r hr).1, (hR.arena.cl r (hlive r hr).1.1).1⟩)⟩
  · obtain ⟨h1, -⟩ := hlive r hr
    rw [hcl r h1]
    intro z hz hn
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    obtain ⟨v, hv, hve⟩ := List.mem_map.mp hn
    have hku := hk r h1 u hu
    have hkv := hk r h1 v hv
    rw [← RenMap.rL_not R hku] at hve
    have e := RenMap.rL_inj R hkv ((RenMap.KL_not R).mpr hku) hve
    exact hx.taut r h1 u hu (e ▸ hv)
  · unfold BinWatched at hxy
    rw [hR.ent x] at hxy
    split at hxy
    · rename_i hxn
      obtain ⟨e, he, hee⟩ := List.mem_map.mp hxy
      cases e with
      | bin o =>
        simp only [renE, WEntry.bin.injEq] at hee
        subst hee
        have hko : R.KL o := by
          have := hR.entK x hxn _ he; exact this.kl
        have hsx : R.KL (R.sL x) := RenMap.sL_K R hxn
        intro hy
        rw [← RenMap.rL_sL R hxn, ← RenMap.rL_not R hsx] at hy
        exact hx.btaut _ _ he (RenMap.rL_inj R hko ((RenMap.KL_not R).mpr hsx) hy)
      | large _ _ => simp [renE] at hee
    · simp at hxy

/-- The search invariant of a renamed state, given the parts that do not follow from the renaming
  (the import maps, the marks, the activity structures and the capacity). -/
theorem Ren.searchInv {R : RenMap} {Φ : (Nat → Bool) → Prop} {a b : Solver} (hR : Ren R a b) (h : SearchInv Φ a)
    (hshr : ∀ r ∈ a.refsL, a.arena.shrunken r = false)
    (hKA : ∀ x, a.IsTrue x → 0 < a.lvl x → R.KA x)
    (hMK : ∀ x, R.KA x → R.M x = R.rL x)
    (himp : ImportOK b) (hmk : MarksClean b) (hact : ActInv b) (hcap : CapS b) : SearchInv (PhiR R Φ) b := by
  have e1 : b.clause = a.clause := by have := congrArg Solver.clause hR.strip; exact this
  have e2 : b.inconsistent = a.inconsistent := by have := congrArg Solver.inconsistent hR.strip; exact this
  have e3 : b.watching = a.watching := by have := congrArg Solver.watching hR.strip; exact this
  have e4 : b.options = a.options := by have := congrArg Solver.options hR.strip; exact this
  have e5 : b.lastLearned = a.lastLearned := by have := congrArg Solver.lastLearned hR.strip; exact this
  refine ⟨hR.sinv h.inv hshr hKA hMK, hR.invS h.invS, fun i bb hb => ?_, by rw [e1]; exact h.clauseEmpty,
    fun hi => phiR_sat (h.incons (by rw [← e2]; exact hi)), by rw [e3]; exact h.watching,
    himp, hmk, h.ll.congr e5 hR.refsL, hact, h.x.of_ren hR, by rw [hR.levels]; exact h.levelsEmpty, by rw [hR.shrinkable]; exact h.shrinkEmpty, by rw [hR.analyzed]; exact h.anaEmpty,
    hcap⟩
  unfold abit abits
  rcases hR.bitsF i with e | ⟨j, e⟩
  · rw [e]; simp
  · rw [e]; have := h.clean j bb hb; unfold abit abits at this; exact this


/-! ### The activity invariant -/

/-- Counting over the new variables is counting over the kept old variables. -/
theorem countP_cntK (f : U32Vec) (P : Nat → Bool) : ∀ n,
    (List.range (cntK f n)).countP P = (List.range n).countP (fun j => keepV f j && P (cntK f j)) := by
  intro n
  induction n with
  | zero => simp [cntK]
  | succ n ih =>
    rw [cntK_succ, List.range_succ, List.countP_append, ← ih]
    by_cases hk : keepV f n = true
    · rw [ite_eq_left hk, List.range_succ, List.countP_append]; simp [hk]
    · rw [ite_eq_right hk]; simp [hk]

theorem countP_split (p q : Nat → Bool) (L : List Nat) :
    L.countP p = L.countP (fun j => p j && q j) + L.countP (fun j => p j && !q j) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.countP_cons, ih]
    cases p x <;> cases q x <;> simp <;> omega

theorem countP_total (q : Nat → Bool) (L : List Nat) :
    L.length = L.countP q + L.countP (fun j => !q j) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.countP_cons, List.length_cons, ih]; cases q x <;> simp <;> omega


theorem Ren.asgF_eq {R : RenMap} {a b : Solver} (hR : Ren R a b) {v : Nat} (hv : v < R.n') :
    asgF b.asg v = asgF a.asg (R.σ v) := by
  have hsm := R.small; have hle := R.le
  have hy : (LIT (UInt32.ofNat v)).toNat = 2 * v := LIT_ofNat_toNat v (by omega)
  have hI : (IDX (LIT (UInt32.ofNat v))).toNat = v := by rw [IDX_toNat, hy]; omega
  have e := hR.val (LIT (UInt32.ofNat v))
  rw [hy, hI, ite_eq_left hv, RenMap.sL_toNat R (by rw [hI]; exact hv), hy] at e
  unfold Solver.asgF; rw [e, show 2 * v / 2 = v by omega, show 2 * v % 2 = 0 by omega, Nat.add_zero]

/-- The count of the activity invariant on the renamed state. -/
theorem actF_count (f : U32Vec) (n : Nat) (fa fb : U32Vec) (aa ab : Asg) (ua ub : Nat)
    (hcnt : ua + cntAF aa n + cntNF fa aa n = n) (hub : ub = ua)
    (hfix : ∀ j, fixF fa j = fixF f j) (hfa : actF fa = actF f)
    (hfixd : ∀ j < n, fixF fa j = true → asgF aa j = true)
    (hfixd' : ∀ j < n, asgF aa j = false → fixF fa j = false)
    (eAsg : ∀ j < n, keepV f j = true → asgF ab (cntK f j) = asgF aa j)
    (eAct : ∀ j < n, keepV f j = true → actF fb (cntK f j) = actF fa j) :
    ub + cntAF ab (cntK f n) + cntNF fb ab (cntK f n) = cntK f n := by
  have hkeep : ∀ j < n, keepV f j = true → nvF fa aa j = false := by
    intro j hj hk
    unfold keepV at hk
    unfold nvF
    rcases Bool.or_eq_true_iff.mp hk with h1 | h1
    · have hfj : fixF f j = true := by unfold firstF at h1; simp at h1; exact h1.1
      rw [hfixd j hj (by rw [hfix]; exact hfj)]; simp
    · simp at h1; rw [hfa, h1.2]; rfl
  subst hub
  unfold cntAF cntNF at hcnt ⊢
  rw [countP_cntK, countP_cntK]
  have c1 : (List.range n).countP (fun j => keepV f j && asgF ab (cntK f j)) =
      (List.range n).countP (fun j => keepV f j && asgF aa j) := by
    apply List.countP_congr; intro j hj
    have hj' : j < n := List.mem_range.mp hj
    cases hk : keepV f j
    · simp
    · simp only [Bool.true_and]; rw [eAsg j hj' hk]
  have c2 : (List.range n).countP (fun j => keepV f j && nvF fb ab (cntK f j)) = 0 := by
    apply List.countP_eq_zero.mpr; intro j hj
    have hj' : j < n := List.mem_range.mp hj
    cases hk : keepV f j
    · simp
    · simp only [Bool.true_and]
      unfold nvF
      rw [eAct j hj' hk, eAsg j hj' hk]
      have := hkeep j hj' hk; unfold nvF at this; rw [this]; simp
  have c3 : (List.range n).countP (nvF fa aa) =
      (List.range n).countP (fun j => !keepV f j && !asgF aa j) := by
    apply List.countP_congr; intro j hj
    have hj' : j < n := List.mem_range.mp hj
    unfold nvF keepV firstF
    cases ha : asgF aa j
    · have hnf : fixF f j = false := by rw [← hfix]; exact hfixd' j hj' ha
      rw [hnf, hfa]; cases actF f j <;> simp
    · simp
  have c4 := countP_split (asgF aa) (keepV f) (List.range n)
  have c6 := countP_split (fun j => !keepV f j) (asgF aa) (List.range n)
  have c5 := countP_split (keepV f) (asgF aa) (List.range n)
  have c7 := countP_total (keepV f) (List.range n)
  have e1 : (List.range n).countP (fun j => asgF aa j && keepV f j) =
      (List.range n).countP (fun j => keepV f j && asgF aa j) :=
    List.countP_congr (fun j _ => by rw [Bool.and_comm])
  have e2 : (List.range n).countP (fun j => asgF aa j && !keepV f j) =
      (List.range n).countP (fun j => !keepV f j && asgF aa j) :=
    List.countP_congr (fun j _ => by rw [Bool.and_comm])
  rw [c1, c2]
  unfold cntK
  rw [c3, c4, e1, e2] at hcnt
  simp only [List.length_range] at c7
  omega

theorem compactRen_σ (f : U32Vec) (n : Nat) (hn : n < 2 ^ 30) (M : Lit → Lit) :
    (compactRen f n hn M).σ = sigV f n := rfl
theorem compactRen_n' (f : U32Vec) (n : Nat) (hn : n < 2 ^ 30) (M : Lit → Lit) :
    (compactRen f n hn M).n' = cntK f n := rfl

/-- The activity invariant of the renamed state. -/
theorem Ren.actFInv {f : U32Vec} {n : Nat} {hn : n < 2 ^ 30} {M : Lit → Lit} {a b : Solver}
    (hR : Ren (compactRen f n hn M) a b) (hA : ActF a.flags a.asg n) (hfa : actF a.flags = actF f)
    (hfx : fxS a.flags = fxS f) : ActF b.flags b.asg (cntK f n) := by
  have hn' := compactRen_n' f n hn M
  have hσ := compactRen_σ f n hn M
  have kfx : fxK a.flags = fxK f := congrArg Prod.fst hfx
  have hfix : ∀ j, fixF a.flags j = fixF f j := fxK_fix kfx
  have hS : ∀ v < cntK f n, sigV f n v < n ∧ keepV f (sigV f n v) = true ∧ cntK f (sigV f n v) = v :=
    fun v hv => sigV_spec f hv
  have eAsg : ∀ v < cntK f n, asgF b.asg v = asgF a.asg (sigV f n v) := fun v hv => by
    have := hR.asgF_eq (v := v) (by rw [hn']; exact hv); rwa [hσ] at this
  have eLvl : ∀ v < cntK f n, b.asg.aLevel.get! v = a.asg.aLevel.get! (sigV f n v) := fun v hv => by
    have := hR.lvl v (by rw [hn']; exact hv); rwa [hσ] at this
  have eFl : ∀ v < cntK f n, actF b.flags v = actF a.flags (sigV f n v) ∧ fxK b.flags v = fxK a.flags (sigV f n v) :=
    fun v hv => by have := hR.flags v (by rw [hn']; exact hv); rwa [hσ] at this
  refine ⟨actF_count f n a.flags b.flags a.asg b.asg a.asg.unassigned.toNat b.asg.unassigned.toNat hA.count
    (by rw [hR.unassigned]) hfix hfa (fun j hj e => ((hA.fixd j hj).mp e).1)
    (fun j hj e => by cases e' : fixF a.flags j; rfl; rw [((hA.fixd j hj).mp e').1] at e; simp at e)
    (fun j hj hk => by rw [eAsg _ (cntK_lt f hj hk), sigV_cntK f hj hk])
    (fun j hj hk => by rw [(eFl _ (cntK_lt f hj hk)).1, sigV_cntK f hj hk]),
    fun v hv ha hl => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, by rw [← hn']; exact hR.fsize,
    fun v hv => ?_, ?_⟩
  · have := hA.shape _ (hS v hv).1 (by rw [← eAsg v hv]; exact ha) (by rw [← eLvl v hv]; exact hl)
    rw [(eFl v hv).1]; exact this
  · apply Classical.byContradiction; intro hge
    rw [hR.ahi v (by rw [hn']; omega)] at hv; simp at hv
  · have e : fixF b.flags v = fixF a.flags (sigV f n v) := congrArg Prod.fst (eFl v hv).2
    rw [e, eAsg v hv, eLvl v hv]; exact hA.fixd _ (hS v hv).1
  · intro he
    have e : elimF b.flags v = elimF a.flags (sigV f n v) := congrArg Prod.snd (eFl v hv).2
    have e2 : fixF b.flags v = fixF a.flags (sigV f n v) := congrArg Prod.fst (eFl v hv).2
    rw [e] at he
    obtain ⟨b1, b2, b3⟩ := hA.elim _ (hS v hv).1 he
    exact ⟨by rw [(eFl v hv).1]; exact b1, by rw [e2]; exact b2, by rw [eAsg v hv]; exact b3⟩
  · have := hR.fhi v (by rw [hn']; exact hv)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · intro v hfv
    by_cases hv : v < cntK f n
    · have e : fixF b.flags v = fixF a.flags (sigV f n v) := congrArg Prod.fst (eFl v hv).2
      rw [(eFl v hv).1]; rw [e] at hfv; exact hA.fna _ hfv
    · exact hR.ahi v (by rw [hn']; omega)


theorem Ren.dbAct {R : RenMap} {a b : Solver} (hR : Ren R a b) (h : DBAct a) : DBAct b := by
  intro c hc x hx _
  obtain ⟨d, hd, hK, rfl⟩ := (hR.inDB c).mp hc
  obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
  have hxK := hK x' hx'
  have hk := R.kρ _ hxK
  have hv : (IDX (R.rL x')).toNat < R.n' := R.rL_lt hxK
  rw [R.idx_rL hxK] at hv ⊢
  unfold nvF
  rw [(hR.flags _ hv).1, hR.asgF_eq hv, hk.2.2]
  have := h d hd x' hx' (by rw [hR.vars.1]; exact hk.1)
  unfold nvF at this; exact this

end Solver
end LeanKissat
