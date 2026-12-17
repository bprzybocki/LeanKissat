import LeanKissat.Proofs.ProbeBF

namespace LeanKissat
namespace Solver
open Arena



section
variable {Φ : (Nat → Bool) → Prop} {S x : Solver}

/-- The binary clauses watched for the negations of the trail literals below position `i` are
  satisfied by the trail or the root. -/
def BClosed (S : Solver) (T : List Lit) (i : Nat) : Prop :=
  ∀ k y, T[k]? = some y → k < i → ∀ b, S.BinWatched (NOT y) b → b ∈ T ∨ S.IsTrue b

theorem BClosed.mono {T : List Lit} {i : Nat} (h : BClosed S T i) (hi : i ≤ T.length) (U : List Lit) :
    BClosed S (T ++ U) i := by
  intro k y hk hki b hb
  rw [List.getElem?_append_left (by omega)] at hk
  rcases h k y hk hki b hb with e | e
  · exact Or.inl (List.mem_append_left _ e)
  · exact Or.inr e

theorem BClosed.le {T : List Lit} {i j : Nat} (h : BClosed S T i) (hj : j ≤ i) : BClosed S T j :=
  fun k y hk hkj => h k y hk (by omega)

/-- The reasons of the trail literals after position `d` are earlier trail literals from `d` on. -/
def RFrom (x : Solver) (d : Nat) : Prop :=
  ∀ j y, x.trailL[j]? = some y → d < j → ∃ k, d ≤ k ∧ k < j ∧ x.trailL[k]? = some (x.asg.aReason.get! (IDX y).toNat)

theorem RFrom.of_asg {x' : Solver} {d : Nat} (h : RFrom x d) (ha : x'.asg = x.asg) : RFrom x' d := by
  have eT : x'.trailL = x.trailL := by unfold trailL; rw [ha]
  intro j y hj hdj; rw [eT] at hj ⊢; rw [ha]; exact h j y hj hdj

theorem RFrom.assign (hx : BBI Φ S x) (hc : S.Core) (hrs : S.ReasonSizes) {d : Nat} (h : RFrom x d) {y r : Lit}
    (hy : S.ValidLit y) (hxu : ¬ x.IsTrue y ∧ ¬ x.IsFalse y) {k : Nat} (hdk : d ≤ k) (hk : x.trailL[k]? = some r) :
    RFrom (x.backboneAssign y r) d := by
  have hyT : y ∉ x.trailL := fun hm => hxu.1 ((hx.isTrue hc y).mpr (Or.inl hm))
  have hnT : NOT y ∉ x.trailL := fun hm => hxu.2 ((hx.isFalse hc y).mpr (Or.inl hm))
  have hIy : ∀ z ∈ x.trailL, IDX z ≠ IDX y := by
    intro z hz e
    rcases (IDX_eq_iff z y).mp e with rfl | rfl
    · exact hyT hz
    · exact hnT hz
  have hkl : k < x.trailL.length := (List.getElem?_eq_some_iff.mp hk).1
  have eT := backboneAssign_trailL x y r
  intro j z hj hdj
  rw [eT] at hj ⊢
  show ∃ k, d ≤ k ∧ k < j ∧ (x.trailL ++ [y])[k]? = some ((x.asg.aReason.set! (IDX y).toNat r).get! (IDX z).toNat)
  by_cases hjl : j < x.trailL.length
  · have hj' : x.trailL[j]? = some z := by rw [List.getElem?_append_left hjl] at hj; exact hj
    have hzT : z ∈ x.trailL := List.mem_of_getElem? hj'
    rw [U32Vec.get!_set!_ne _ _ _ _ (fun e => hIy z hzT (UInt32.toNat_inj.mp e).symm)]
    obtain ⟨k', k1, k2, k3⟩ := h j z hj' hdj
    exact ⟨k', k1, k2, by rw [List.getElem?_append_left (by omega)]; exact k3⟩
  · have hj' : j = x.trailL.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
    subst hj'
    have hzy : z = y := by rw [List.getElem?_append_right (Nat.le_refl _)] at hj; exact (by simpa using hj : y = z).symm
    subst hzy
    rw [U32Vec.get!_set!_self _ _ _ (by rw [hx.rsize]; unfold ValidLit at hy; have := hrs.1; omega)]
    exact ⟨k, hdk, hkl, by rw [List.getElem?_append_left hkl]; exact hk⟩

theorem parse_nobin : ∀ (L : List UInt32), (∀ w ∈ L, watchIsBinary w = false) → ∀ b, WEntry.bin b ∉ parseWatches L
  | [], _, b => by simp [parseWatches]
  | [w], h, b => by
    have hw := h w (List.mem_singleton_self _)
    simp [parseWatches, hw]
  | w :: t :: rest, h, b => by
    have hw := h w (List.mem_cons_self ..)
    simp only [parseWatches, hw, Bool.false_eq_true, ite_false, List.mem_cons, reduceCtorEq, false_or]
    exact parse_nobin rest (fun v hv => h v (by simp [hv])) b

theorem bfl_tail_nb {L : List UInt32} (h : BFL L) {p : Nat} (hp : p < L.length) (hb : watchIsBinary L[p] = false) :
    ∀ w ∈ L.drop p, watchIsBinary w = false := by
  have h1 : BFL (L.drop p) := h.sublist (List.drop_sublist _ _)
  rw [List.drop_eq_getElem_cons hp] at h1 ⊢
  unfold BFL at h1
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hb
  · exact (List.pairwise_cons.mp h1).1 w hw hb

/-- The watch loop of `backbone_propagate_literal` for the trail literal at position `i ≥ d`: the
  new reasons are from `d` on, and without a conflict the binary clauses of the literal are
  satisfied (with `stop_early` the binary watches come first). -/
theorem bbPropLoop_lev (hS : SearchInv Φ S) {lit : Lit} (stopEarly : Bool) {d i : Nat}
    (hbf : stopEarly = true → BFL (S.watchesOf (NOT lit)).data.toList) :
    ∀ (p : Nat) (x : Solver), BBI Φ S x → x.trailL[i]? = some lit → d ≤ i → RFrom x d →
      (∃ pre, S.entries (NOT lit) = pre ++ parseWatches ((S.watchesOf (NOT lit)).data.toList.drop p) ∧
        ∀ b, WEntry.bin b ∈ pre → b ∈ x.trailL ∨ S.IsTrue b) →
      WordsOK ((S.watchesOf (NOT lit)).data.toList.drop p) →
      RFrom (backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit p x).1 d ∧
      ((backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit p x).2.1 = none →
        ∀ b, S.BinWatched (NOT lit) b →
          b ∈ (backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit p x).1.trailL ∨ S.IsTrue b) := by
  intro p x hx hl hdi hr hpre hw
  have hc := hS.inv.core
  have hW := hS.inv.ws
  induction p, x using backbonePropLoop.induct stopEarly (S.watchesOf (NOT lit)) lit with
  | case1 p x hp w hb other v hv ih =>
    have hpl : p < ((S.watchesOf (NOT lit)).data.toList).length := by rw [wl_len]; exact hp
    have hw0 : (S.watchesOf (NOT lit)).data.toList[p] = w := wl_get _ _ hp
    have hbl : watchIsBinary ((S.watchesOf (NOT lit)).data.toList[p]) = true := by rw [hw0]; exact hb
    have e1 := parse_drop_bin hpl hbl
    rw [hw0] at e1
    obtain ⟨pre, hpre, hcl⟩ := hpre
    have hTo : x.IsTrue other := by
      rcases hx.domain hc other.toNat with e | e | e
      · have : v = 0 := e
        rw [this] at hv; simp [vPos] at hv
      · exact e
      · have : v = VAL_FALSE := e
        rw [this] at hv; simp [vPos, VAL_FALSE] at hv
    have hot := (hx.isTrue hc other).mp hTo
    rw [backbonePropLoop, dite_eq_left hp]
    simp only [w, other, v] at hb hv hot e1 ⊢
    rw [ite_eq_left hb, ite_eq_left hv]
    refine ih hx hl hr ⟨pre ++ [.bin (watchLit (S.watchesOf (NOT lit))[p])], by
      rw [hpre, e1]; simp only [List.append_assoc, List.singleton_append], fun b hb' => ?_⟩
      (bb_words_bin hpl hbl hw)
    rcases List.mem_append.mp hb' with hb' | hb'
    · exact hcl b hb'
    · simp only [List.mem_singleton, WEntry.bin.injEq] at hb'; rw [hb']; exact hot
  | case2 p x hp w hb other v hv hn =>
    rw [backbonePropLoop, dite_eq_left hp]
    simp only [w, other, v] at hb hv hn ⊢
    rw [ite_eq_left hb, ite_eq_right (by simpa using hv), ite_eq_left hn]
    exact ⟨hr, fun e => by simp at e⟩
  | case3 p x hp w hb other v hv hn ih =>
    have hpl : p < ((S.watchesOf (NOT lit)).data.toList).length := by rw [wl_len]; exact hp
    have hw0 : (S.watchesOf (NOT lit)).data.toList[p] = w := wl_get _ _ hp
    have hbl : watchIsBinary ((S.watchesOf (NOT lit)).data.toList[p]) = true := by rw [hw0]; exact hb
    have e1 := parse_drop_bin hpl hbl
    rw [hw0] at e1
    obtain ⟨pre, hpre, hcl⟩ := hpre
    have hbw : S.BinWatched (NOT lit) other := by
      show WEntry.bin _ ∈ S.entries (NOT lit)
      rw [hpre, e1]; exact List.mem_append_right _ (List.mem_cons_self ..)
    obtain ⟨_, _, hov, _⟩ := hW.bin _ _ hbw
    have h0 : x.value other = 0 := by
      rcases hx.domain hc other.toNat with e | e | e
      · exact e
      · have : v = VAL_TRUE := e
        rw [this] at hv; simp [vPos, VAL_TRUE] at hv
      · have : v = VAL_FALSE := e
        rw [this] at hn; simp [vNeg, VAL_FALSE] at hn
    have hxu : ¬ x.IsTrue other ∧ ¬ x.IsFalse other := by
      unfold IsTrue IsFalse; unfold value at h0; rw [h0]; simp [VAL_TRUE, VAL_FALSE]
    have hnv : nvF S.flags S.asg (IDX other).toNat = false :=
      hS.act.db [NOT lit, other] (Or.inr ⟨_, _, hbw, rfl⟩) other (by simp) hov
    have hil : i < x.trailL.length := (List.getElem?_eq_some_iff.mp hl).1
    have hlT : lit ∈ x.trailL := List.mem_of_getElem? hl
    have hlit := validLit_lt (hx.valid lit hlT)
    have hvb := hW.varsBound
    have hrs : BBReason Φ S (x.trailL ++ [other]) x.trailL.length other lit := by
      refine Or.inr (Or.inr ⟨fun e => ?_, fun e => ?_, hbw, i, hil, by rw [List.getElem?_append_left hil]; exact hl⟩)
      · rw [e] at hlit; simp [DECISION_REASON] at hlit; omega
      · rw [e] at hlit; simp [UNIT_REASON] at hlit; omega
    have hx' := hx.assign hc hS.inv.rsizes hov hxu hnv hrs
    have hr' := hr.assign hx hc hS.inv.rsizes hov hxu hdi hl
    have eT := backboneAssign_trailL x other lit
    have g := ih hx' (by rw [eT, List.getElem?_append_left hil]; exact hl) hr'
      ⟨pre ++ [.bin other], by rw [hpre, e1]; simp only [List.append_assoc, List.singleton_append]; rfl,
        fun b hb' => by
          rw [eT]
          rcases List.mem_append.mp hb' with hb' | hb'
          · rcases hcl b hb' with e | e
            · exact Or.inl (List.mem_append_left _ e)
            · exact Or.inr e
          · simp only [List.mem_singleton, WEntry.bin.injEq] at hb'; rw [hb']; simp⟩
      (bb_words_bin hpl hbl hw)
    have heq : backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit p x =
        backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit (p + 1) (x.backboneAssign other lit) := by
      rw [backbonePropLoop, dite_eq_left hp]
      simp only [w, other, v] at hb hv hn ⊢
      rw [ite_eq_left hb, ite_eq_right (by simpa using hv), ite_eq_right (by simpa using hn)]
    rw [heq]
    exact g
  | case4 p x hp w hb hs =>
    have hpl : p < ((S.watchesOf (NOT lit)).data.toList).length := by rw [wl_len]; exact hp
    have hbl : watchIsBinary ((S.watchesOf (NOT lit)).data.toList[p]) = false := by
      rw [wl_get _ _ hp]; simpa using hb
    obtain ⟨pre, hpre, hcl⟩ := hpre
    have hnb := bfl_tail_nb (hbf hs) hpl hbl
    rw [backbonePropLoop, dite_eq_left hp]
    simp only [w] at hb ⊢
    rw [ite_eq_right (by simpa using hb), ite_eq_left hs]
    refine ⟨hr, fun _ b hb' => ?_⟩
    have hm : WEntry.bin b ∈ S.entries (NOT lit) := hb'
    rw [hpre] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hcl b hm
    · exact absurd hm (parse_nobin _ hnb b)
  | case5 p x hp w hb hs ih =>
    rw [backbonePropLoop, dite_eq_left hp]
    simp only [w] at hb ⊢
    rw [ite_eq_right (by simpa using hb), ite_eq_right (by simpa using hs)]
    have hpl : p < ((S.watchesOf (NOT lit)).data.toList).length := by rw [wl_len]; exact hp
    have hbl : watchIsBinary ((S.watchesOf (NOT lit)).data.toList[p]) = false := by
      rw [wl_get _ _ hp]; simpa using hb
    obtain ⟨hp1, hw2⟩ := bb_words_large hpl hbl hw
    have e1 := parse_drop_large hp1 hbl
    obtain ⟨pre, hpre, hcl⟩ := hpre
    exact ih hx hl hr ⟨pre ++ [_], by rw [hpre, e1]; simp only [List.append_assoc, List.singleton_append]; rfl,
      fun b hb' => by
        rcases List.mem_append.mp hb' with hb' | hb'
        · exact hcl b hb'
        · simp at hb'⟩ hw2
  | case6 p x hp =>
    rw [backbonePropLoop, dite_eq_right hp]
    obtain ⟨pre, hpre, hcl⟩ := hpre
    refine ⟨hr, fun _ b hb' => ?_⟩
    have hm : WEntry.bin b ∈ S.entries (NOT lit) := hb'
    rw [hpre, List.drop_eq_nil_of_le (by rw [wl_len]; omega)] at hm
    simp only [parseWatches, List.append_nil] at hm
    exact hcl b hm

/-- `backbone_propagate_literal` for the trail literal at position `i ≥ d`. -/
theorem bbPropLit_lev (hS : SearchInv Φ S) {x : Solver} (hx : BBI Φ S x) (stopEarly : Bool) {lit : Lit} {d i : Nat}
    (hbf : stopEarly = true → BFL (S.watchesOf (NOT lit)).data.toList)
    (hl : x.trailL[i]? = some lit) (hdi : d ≤ i) (hr : RFrom x d) :
    RFrom (x.backbonePropagateLiteral stopEarly lit).1 d ∧
    ((x.backbonePropagateLiteral stopEarly lit).2 = false →
      ∀ b, S.BinWatched (NOT lit) b → b ∈ (x.backbonePropagateLiteral stopEarly lit).1.trailL ∨ S.IsTrue b) ∧
    ((x.backbonePropagateLiteral stopEarly lit).2 = true →
      (x.backbonePropagateLiteral stopEarly lit).1.conflictLit0 = NOT lit) := by
  unfold backbonePropagateLiteral
  rw [show x.watchesOf (NOT lit) = S.watchesOf (NOT lit) by unfold watchesOf; rw [hx.watches]]
  have hlT : lit ∈ x.trailL := List.mem_of_getElem? hl
  obtain ⟨-, -, g3⟩ := bbPropLoop_spec hS stopEarly 0 x hx hlT ⟨[], by simp [entries]⟩ (by
    simpa using hS.inv.ws.words (NOT lit))
  obtain ⟨g1, g2⟩ := bbPropLoop_lev hS stopEarly hbf 0 x hx hl hdi hr ⟨[], by simp [entries], fun b hb => by simp at hb⟩
    (by simpa using hS.inv.ws.words (NOT lit))
  generalize backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit 0 x = R at g1 g2 g3 ⊢
  obtain ⟨y, c, touched⟩ := R
  dsimp only at g1 g2 g3 ⊢
  cases c with
  | none => exact ⟨g1.of_asg rfl, fun _ b hb => g2 rfl b hb, fun e => by simp at e⟩
  | some ab =>
    obtain ⟨a, b⟩ := ab
    exact ⟨g1.of_asg rfl, fun e => by simp at e, fun _ => (g3 a b rfl).1⟩

/-- The loop of `backbone_propagate` from a position `i ≥ d`: the closure below `i` extends to
  the whole trail without a conflict; a conflict negates a literal from `d` on. -/
theorem bbPropagateLoop_lev (hS : SearchInv Φ S) (stopEarly : Bool)
    (hbf : stopEarly = true → AllBF (2 * S.vars.toNat) S.watches) (d : Nat) (i : Nat) (x : Solver) (hb : BinOK x)
    (hx : BBI Φ S x) (hdi : d ≤ i) (hi : i ≤ x.trailL.length) (hr : RFrom x d) (hcl : BClosed S x.trailL i) :
    RFrom (backbonePropagateLoop stopEarly i x hb).1 d ∧
    BClosed S (backbonePropagateLoop stopEarly i x hb).1.trailL d ∧
    ((backbonePropagateLoop stopEarly i x hb).2.1 = false →
      BClosed S (backbonePropagateLoop stopEarly i x hb).1.trailL
        (backbonePropagateLoop stopEarly i x hb).1.trailL.length) ∧
    ((backbonePropagateLoop stopEarly i x hb).2.1 = true →
      ∃ j, d ≤ j ∧ (backbonePropagateLoop stopEarly i x hb).1.trailL[j]? =
        some (NOT (backbonePropagateLoop stopEarly i x hb).1.conflictLit0)) := by
  rw [backbonePropagateLoop]
  split
  · rename_i hlt
    have hil : i < x.trailL.length := by unfold trailL; rw [U32Vec.length_view]; exact hlt
    have hli : x.trailL[i]? = some (x.asg.trail.get! i) := by
      unfold trailL
      rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt)]; rfl
    have hli' : x.asg.trail.get! i ∈ x.trailL := List.mem_of_getElem? hli
    have hvl := validLit_not (hx.valid _ hli')
    have hbf' : stopEarly = true → BFL (S.watchesOf (NOT (x.asg.trail.get! i))).data.toList := fun e =>
      hbf e _ (by have := validLit_lt hvl; omega)
    obtain ⟨g1, ⟨U, hU⟩, -⟩ := bbPropLit_spec hS hx stopEarly hli'
    obtain ⟨l1, l2, l3⟩ := bbPropLit_lev hS hx stopEarly hbf' hli hdi hr
    dsimp only
    split
    · rename_i hc
      refine ⟨l1, ?_, fun e => by simp at e, fun _ => ⟨i, hdi, ?_⟩⟩
      · rw [hU]; exact (hcl.mono hi U).le hdi
      · rw [l3 hc, NOT_NOT, hU, List.getElem?_append_left hil]; exact hli
    · rename_i hc
      have hc' : (x.backbonePropagateLiteral stopEarly (x.asg.trail.get! i)).2 = false := by simpa using hc
      have hcl' : BClosed S (x.backbonePropagateLiteral stopEarly (x.asg.trail.get! i)).1.trailL (i + 1) := by
        intro k y hk hki b hbw
        by_cases hk' : k < i
        · rw [hU] at hk ⊢; exact (hcl.mono hi U) k y hk hk' b hbw
        · have : k = i := by omega
          subst this
          rw [hU, List.getElem?_append_left hil, hli] at hk
          obtain rfl : x.asg.trail.get! k = y := Option.some.inj hk
          exact l2 hc' b hbw
      exact bbPropagateLoop_lev hS stopEarly hbf d (i + 1) _ _ g1 (by omega) (by rw [hU]; simp; omega) l1 hcl'
  · rename_i hlt
    have hl : x.trailL.length = x.asg.trail.size := by unfold trailL; rw [U32Vec.length_view]
    have hi' : i = x.trailL.length := by omega
    refine ⟨hr, hcl.le hdi, fun _ => ?_, fun e => by simp at e⟩
    show BClosed S x.trailL x.trailL.length
    rw [← hi']; exact hcl
termination_by x.freeSlots + (x.asg.trail.size - i)
decreasing_by
  have := backbonePropagateLiteral_meas x hb stopEarly (x.asg.trail.get! i)
  unfold PMeas at this
  omega

/-- `backbone_propagate` from a propagation position `≥ d`. -/
theorem bbPropagate_lev (hS : SearchInv Φ S) {x : Solver} (hb : BinOK x) (hx : BBI Φ S x)
    (hbf : x.largeClausesWatchedAfterBinaryClauses = true → AllBF (2 * S.vars.toNat) S.watches) {d : Nat}
    (hd : d ≤ x.propagate) (hr : RFrom x d) (hcl : BClosed S x.trailL x.propagate) :
    RFrom (x.backbonePropagate hb).1 d ∧ BClosed S (x.backbonePropagate hb).1.trailL d ∧
    ((x.backbonePropagate hb).2 = false →
      BClosed S (x.backbonePropagate hb).1.trailL (x.backbonePropagate hb).1.trailL.length) ∧
    ((x.backbonePropagate hb).2 = true →
      ∃ j, d ≤ j ∧ (x.backbonePropagate hb).1.trailL[j]? = some (NOT (x.backbonePropagate hb).1.conflictLit0)) := by
  unfold backbonePropagate
  dsimp only
  have hx0 : BBI Φ S { x with ticks := 0 } := hx.of_strip rfl rfl rfl rfl
  obtain ⟨g1, g2, g3, g4⟩ := bbPropagateLoop_lev hS x.largeClausesWatchedAfterBinaryClauses hbf d x.propagate
    { x with ticks := 0 } (hb.of_frame ⟨rfl, rfl, rfl⟩) hx0 hd hx.prop (hr.of_asg rfl) hcl
  generalize backbonePropagateLoop x.largeClausesWatchedAfterBinaryClauses x.propagate { x with ticks := 0 } _
    = R at g1 g2 g3 g4 ⊢
  obtain ⟨y, c, i⟩ := R
  dsimp only at g1 g2 g3 g4 ⊢
  exact ⟨g1.of_asg rfl, g2, g3, g4⟩

theorem trailL_get?_of_lt (x : Solver) {k : Nat} (hk : k < x.asg.trail.size) :
    x.trailL[k]? = some (x.asg.trail.get! k) := by
  unfold trailL
  rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk)]; rfl

theorem trail_get!_of {x : Solver} {k : Nat} {z : Lit} (h : x.trailL[k]? = some z) : x.asg.trail.get! k = z := by
  unfold trailL at h; rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, h]; rfl

theorem trailL_length (x : Solver) : x.trailL.length = x.asg.trail.size := by
  unfold trailL; rw [U32Vec.length_view]

/-- The conflict of a backbone propagation closed below `d` with its first literal negated from
  `d` on: the second literal is negated by a trail literal from `d` on at another position. -/
theorem bb_conf_pos (hS : SearchInv Φ S) (hl0 : S.level = 0) (hSp : S.propagate = S.trailL.length)
    {y : Solver} (hy : BBI Φ S y) (hcf : BBConf S y) {d j : Nat} (hcl : BClosed S y.trailL d)
    (hj : y.trailL[j]? = some (NOT y.conflictLit0)) :
    ∃ m, d ≤ m ∧ m ≠ j ∧ y.trailL[m]? = some (NOT y.conflictLit1) := by
  have hc := hS.inv.core
  obtain ⟨-, hbw, hf1⟩ := hcf
  obtain ⟨hsym, -, -, hne⟩ := hS.inv.ws.bin _ _ hbw
  have hjT : NOT y.conflictLit0 ∈ y.trailL := List.mem_of_getElem? hj
  have hu0 := hy.unas _ hjT
  rcases (hy.isFalse hc _).mp hf1 with h1 | h1
  · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp h1
    refine ⟨m, ?_, fun e => ?_, hm⟩
    · apply Classical.byContradiction; intro hlt
      rcases hcl m _ hm (by omega) y.conflictLit0 (by rw [NOT_NOT]; exact hsym) with e | e
      · exact NOT_ne' _ (nodup_map_eq hy.nodup hjT e (IDX_NOT _))
      · exact hu0.2 ((hc.valCons _).1.mp e)
    · subst e
      rw [hj] at hm
      have := congrArg NOT (Option.some.inj hm)
      rw [NOT_NOT, NOT_NOT] at this
      exact hne this
  · exact absurd ((hc.valCons _).1.mp (binComp_of hS hl0 hSp hbw h1)) hu0.2

/-- The analysis certificate at a backbone conflict. -/
theorem bb_anaD (hS : SearchInv Φ S) (hl0 : S.level = 0) (hSp : S.propagate = S.trailL.length)
    {y : Solver} (hy : BBI Φ S y) (hcf : BBConf S y) {d : Nat} (hr : RFrom y d) (hcl : BClosed S y.trailL d)
    (hj : ∃ j, d ≤ j ∧ y.trailL[j]? = some (NOT y.conflictLit0)) :
    BBAnaD ((y.pushAnalyzed (IDX y.conflictLit0)).pushAnalyzed (IDX y.conflictLit1)) y.asg.trail.size d := by
  obtain ⟨j, hdj, hj⟩ := hj
  obtain ⟨m, hdm, hmj, hm⟩ := bb_conf_pos hS hl0 hSp hy hcf hcl hj
  have hbs : ∀ l ∈ y.trailL, (IDX l).toNat < y.asg.aBits.size := fun l hl => by
    have h1 := hy.valid l hl
    rw [hy.bsize]; have := hS.inv.rsizes.2.1; unfold ValidLit at h1; omega
  have hjT := List.mem_of_getElem? hj
  have hmT := List.mem_of_getElem? hm
  have hb0 : (IDX y.conflictLit0).toNat < y.asg.aBits.size := by rw [← IDX_NOT]; exact hbs _ hjT
  have hb1 : (IDX y.conflictLit1).toNat < (y.pushAnalyzed (IDX y.conflictLit0)).asg.aBits.size := by
    rw [← IDX_NOT]; simp only [pushAnalyzed, setABit, ByteArray.size_set!']; exact hbs _ hmT
  have a0 : ((y.pushAnalyzed (IDX y.conflictLit0)).pushAnalyzed (IDX y.conflictLit1)).isAnalyzed
      (IDX (y.asg.trail.get! j)) = true := by
    rw [trail_get!_of hj, IDX_NOT]
    exact isAnalyzed_push_mono _ _ _ (isAnalyzed_push_self y _ hb0)
  have a1 : ((y.pushAnalyzed (IDX y.conflictLit0)).pushAnalyzed (IDX y.conflictLit1)).isAnalyzed
      (IDX (y.asg.trail.get! m)) = true := by
    rw [trail_get!_of hm, IDX_NOT]
    exact isAnalyzed_push_self _ _ hb1
  have hjl : j < y.asg.trail.size := by rw [← trailL_length]; exact (List.getElem?_eq_some_iff.mp hj).1
  have hml : m < y.asg.trail.size := by rw [← trailL_length]; exact (List.getElem?_eq_some_iff.mp hm).1
  refine ⟨?_, fun j' hj1 hj2 => ?_⟩
  · rcases Nat.lt_or_gt_of_ne hmj with e | e
    · exact ⟨m, j, hdm, e, hjl, a1, a0⟩
    · exact ⟨j, m, hdj, e, hml, a0, a1⟩
  · obtain ⟨k, k1, k2, k3⟩ := hr j' _ (trailL_get?_of_lt y hj2) hj1
    refine ⟨k, k1, k2, (trail_get!_of k3).symm, ?_⟩
    simp only [pushAnalyzed, setABit, ByteArray.size_set!']
    rw [trail_get!_of k3]
    exact hbs _ (List.mem_of_getElem? k3)

/-! ### The candidate loop -/

/-- The state at the head of the candidate loop: fully propagated and binary-closed. -/
structure BBH (Φ : (Nat → Bool) → Prop) (S x : Solver) : Prop where
  bbi : BBI Φ S x
  prop : x.propagate = x.trailL.length
  cl : BClosed S x.trailL x.trailL.length

theorem BBI.lcw (h : BBI Φ S x) : x.largeClausesWatchedAfterBinaryClauses = S.largeClausesWatchedAfterBinaryClauses := by
  have := congrArg Solver.largeClausesWatchedAfterBinaryClauses h.strip; unfold stripBB at this; exact this

theorem RFrom.triv {d : Nat} (h : x.trailL.length ≤ d + 1) : RFrom x d := by
  intro j y hj hdj; have := (List.getElem?_eq_some_iff.mp hj).1; omega

theorem BBH.init (hST : S.trailL = []) (hSp : S.propagate = 0) (hcl : ∀ i b, AnaBit b → S.abit i b = false)
    (ha : S.analyzed.size = 0) : BBH Φ S S :=
  ⟨BBI.init hST hSp hcl ha, by rw [hSp, hST]; rfl, fun k y hk => by rw [hST] at hk; simp at hk⟩

theorem BBH.setFlag (h : BBH Φ S x) (idx : UInt32) (l : Lit) (on : Bool) :
    BBH Φ S (x.setVarFlag idx (backboneBit l) on) :=
  ⟨h.bbi.setFlag idx l on, h.prop, h.cl⟩

/-- The common assumptions on the root state of a backbone round. -/
structure BBRoot (Φ : (Nat → Bool) → Prop) (S : Solver) : Prop where
  inv : SearchInv Φ S
  level : S.level = 0
  trail : S.trailL = []
  prop : S.propagate = 0
  lcw : LcwOK S

theorem BBRoot.propLen (hR : BBRoot Φ S) : S.propagate = S.trailL.length := by rw [hR.prop, hR.trail]; rfl

/-- A backbone decision on an unassigned candidate. -/
theorem bbDecide_spec (hR : BBRoot Φ S) {x : Solver} (hH : BBH Φ S x) {c : Lit}
    (hcc : S.ValidLit c ∧ nvF S.flags S.asg (IDX c).toNat = false) (hp : vPos (x.value c) = false)
    (hn : vNeg (x.value c) = false) (hb : BinOK x) :
    BBI Φ S (bbDecide x c hb).1 ∧ (∃ U, (bbDecide x c hb).1.trailL = x.trailL ++ c :: U) ∧
    ((bbDecide x c hb).2 = false → BBH Φ S (bbDecide x c hb).1) ∧
    ((bbDecide x c hb).2 = true → BBConf S (bbDecide x c hb).1 ∧
      BBAnaD (((bbDecide x c hb).1.pushAnalyzed (IDX (bbDecide x c hb).1.conflictLit0)).pushAnalyzed
        (IDX (bbDecide x c hb).1.conflictLit1)) (bbDecide x c hb).1.asg.trail.size x.trailL.length) := by
  have hS := hR.inv
  have hc := hS.inv.core
  have hx := hH.bbi
  have hval : x.value c = 0 := vZero _ hp hn
  have hun := unas_of_value hval
  have hx1 : BBI Φ S ({ x with level := x.level + 1 } : Solver) := hx.of_strip rfl rfl rfl rfl
  have hx2 := hx1.assign hc hS.inv.rsizes hcc.1 hun hcc.2 (Or.inl rfl)
  have eT2 := backboneAssign_trailL ({ x with level := x.level + 1 } : Solver) c DECISION_REASON
  have hr2 : RFrom (({ x with level := x.level + 1 } : Solver).backboneAssign c DECISION_REASON) x.trailL.length :=
    RFrom.triv (by rw [eT2]; simp only [List.length_append, List.length_singleton]; exact Nat.le_refl _)
  have hcl2 : BClosed S (({ x with level := x.level + 1 } : Solver).backboneAssign c DECISION_REASON).trailL
      (({ x with level := x.level + 1 } : Solver).backboneAssign c DECISION_REASON).propagate := by
    rw [eT2]; show BClosed S (x.trailL ++ [c]) x.propagate; rw [hH.prop]; exact hH.cl.mono (Nat.le_refl _) _
  have hbf : (({ x with level := x.level + 1 } : Solver).backboneAssign c DECISION_REASON).largeClausesWatchedAfterBinaryClauses
      = true → AllBF (2 * S.vars.toNat) S.watches := fun e => hR.lcw (by rw [← hx2.lcw]; exact e)
  unfold bbDecide
  dsimp only
  have hb2 : BinOK (({ x with level := x.level + 1 } : Solver).backboneAssign c DECISION_REASON) :=
    hb.of_frame (hx.frame hx2)
  obtain ⟨g1, ⟨U, hU⟩, g3, g4⟩ := bbPropagate_spec hS hb2 hx2
  obtain ⟨l1, l2, l3, l4⟩ := bbPropagate_lev hS hb2 hx2 hbf (by show x.trailL.length ≤ x.propagate; exact Nat.le_of_eq hH.prop.symm) hr2 hcl2
  refine ⟨g1, ⟨U, by rw [hU, eT2, List.append_assoc]; rfl⟩, fun e => ⟨g1, g4 e, l3 e⟩, fun e => ⟨g3 e, ?_⟩⟩
  exact bb_anaD hS hR.level hR.propLen g1 (g3 e) l1 l2 (l4 e)

/-- The negated UIP after the backtrack: unassigned. -/
theorem uip_unas (hc : S.Core) {y y3 : Solver} (hy : BBI Φ S y) (hy3 : BBI Φ S y3) {T W : List Lit}
    (hT : y.trailL = T ++ W) (hT3 : y3.trailL = T) {uip : Lit} (hu : uip ∈ W) :
    ¬ y3.IsTrue (NOT uip) ∧ ¬ y3.IsFalse (NOT uip) ∧ ∀ z ∈ T, IDX z ≠ IDX (NOT uip) := by
  have huy : uip ∈ y.trailL := by rw [hT]; exact List.mem_append_right _ hu
  have hus := hy.unas _ huy
  have hnd := hy.nodup
  rw [hT, List.map_append, List.nodup_append] at hnd
  have hdis : ∀ z ∈ T, IDX z ≠ IDX uip := fun z hz e =>
    hnd.2.2 _ (List.mem_map_of_mem hz) _ (List.mem_map_of_mem hu) e
  refine ⟨fun h => ?_, fun h => ?_, fun z hz => by rw [IDX_NOT]; exact hdis z hz⟩
  · rcases (hy3.isTrue hc _).mp h with h | h
    · rw [hT3] at h; exact hdis _ h (IDX_NOT _)
    · have := (hc.valCons _).1.mp h; rw [NOT_NOT] at this; exact hus.2 this
  · rcases (hy3.isFalse hc _).mp h with h | h
    · rw [hT3, NOT_NOT] at h; exact hdis _ h rfl
    · exact hus.1 ((hc.valCons uip).1.mpr h)

/-- A failed backbone decision: the analysis, the backtrack and the forced assignment of the
  negated UIP (unassigned after the backtrack: `backbone_assign` in C asserts it). -/
theorem bbForced_spec (hR : BBRoot Φ S) {x : Solver} (hH : BBH Φ S x) {c : Lit}
    (hcc : S.ValidLit c ∧ nvF S.flags S.asg (IDX c).toNat = false) (hp : vPos (x.value c) = false)
    (hn : vNeg (x.value c) = false) (hb : BinOK x) (hr : (bbDecide x c hb).2 = true)
    (ha : BBAnaStart (bbDecide x c hb).1) :
    ∀ f, bbForced (bbDecide x c hb).1 x.asg.trail.size x.level (bbDecide_bin x c hb) ha = f →
      BBI Φ S f.2.1 ∧ (∃ V, f.2.1.trailL = x.trailL ++ f.1 :: V) ∧ Implied Φ [f.1] ∧
      (∀ z ∈ x.trailL, IDX z ≠ IDX f.1) ∧ (f.2.2 = false → BBH Φ S f.2.1) := by
  intro f hf
  subst hf
  have hS := hR.inv
  have hc := hS.inv.core
  obtain ⟨d1, ⟨U, hU⟩, -, d4⟩ := bbDecide_spec hR hH hcc hp hn hb
  obtain ⟨hcf, hd⟩ := d4 hr
  generalize bbDecide_bin x c hb = hb1
  generalize (bbDecide x c hb).1 = y at hb1 ha d1 hU hcf hd ⊢
  obtain ⟨a1, a2, -, a4, k, hk0, hk⟩ := bbAnalyze_spec hS hR.level d1 hcf ha hd
  have hb4 : BinOK (((y.backboneAnalyze ha).1.backboneBacktrack x.asg.trail.size x.level).backboneAssign
      (NOT (y.backboneAnalyze ha).2) UNIT_REASON) :=
    hb1.of_frame ((backboneAnalyze_frame y ha).trans ((backboneBacktrack_frame _ _ _).trans (backboneAssign_frame _ _ _)))
  have heq : bbForced y x.asg.trail.size x.level hb1 ha = (NOT (y.backboneAnalyze ha).2,
      (((y.backboneAnalyze ha).1.backboneBacktrack x.asg.trail.size x.level).backboneAssign
        (NOT (y.backboneAnalyze ha).2) UNIT_REASON).backbonePropagate hb4) := rfl
  rw [heq]
  generalize y.backboneAnalyze ha = A at hb4 a1 a2 a4 hk ⊢
  obtain ⟨y2, uip⟩ := A
  dsimp only at hb4 a1 a2 a4 hk ⊢
  have eT2 : y2.trailL = y.trailL := by unfold trailL; rw [a2]
  have hsl : x.asg.trail.size ≤ y2.trailL.length := by
    rw [eT2, hU, ← trailL_length]; simp
  have hx3 := a1.backtrack hS hsl x.level
  have eT3 : (y2.backboneBacktrack x.asg.trail.size x.level).trailL = x.trailL := by
    rw [backboneBacktrack_trailL, eT2, hU, ← trailL_length, List.take_left]
  have huW : uip ∈ c :: U := by
    rw [hU, List.getElem?_append_right hk0] at hk; exact List.mem_of_getElem? hk
  obtain ⟨hun1, hun2, hdis⟩ := uip_unas hc d1 hx3 hU eT3 huW
  have huT : uip ∈ y.trailL := by rw [hU]; exact List.mem_append_right _ huW
  have hvu : S.ValidLit (NOT uip) := validLit_not (d1.valid _ huT)
  have hnu : nvF S.flags S.asg (IDX (NOT uip)).toNat = false := by rw [IDX_NOT]; exact d1.nv _ huT
  have hx4 := hx3.assign hc hS.inv.rsizes hvu ⟨hun1, hun2⟩ hnu (Or.inr (Or.inl ⟨rfl, a4⟩))
  have eT4 := backboneAssign_trailL (y2.backboneBacktrack x.asg.trail.size x.level) (NOT uip) UNIT_REASON
  obtain ⟨k1, ⟨V, hV⟩, -, k4⟩ := bbPropagate_spec hS hb4 hx4
  have hr4 : RFrom ((y2.backboneBacktrack x.asg.trail.size x.level).backboneAssign (NOT uip) UNIT_REASON)
      x.trailL.length :=
    RFrom.triv (by rw [eT4, eT3]; simp only [List.length_append, List.length_singleton]; exact Nat.le_refl _)
  have hcl4 : BClosed S ((y2.backboneBacktrack x.asg.trail.size x.level).backboneAssign (NOT uip) UNIT_REASON).trailL
      ((y2.backboneBacktrack x.asg.trail.size x.level).backboneAssign (NOT uip) UNIT_REASON).propagate := by
    rw [eT4, eT3]
    show BClosed S (x.trailL ++ [NOT uip]) x.asg.trail.size
    rw [← trailL_length]; exact hH.cl.mono (Nat.le_refl _) _
  have hbf : ((y2.backboneBacktrack x.asg.trail.size x.level).backboneAssign (NOT uip)
      UNIT_REASON).largeClausesWatchedAfterBinaryClauses = true → AllBF (2 * S.vars.toNat) S.watches :=
    fun e => hR.lcw (by rw [← hx4.lcw]; exact e)
  obtain ⟨-, -, l3, -⟩ := bbPropagate_lev hS hb4 hx4 hbf (d := x.trailL.length)
    (by show x.trailL.length ≤ x.asg.trail.size; rw [trailL_length]; exact Nat.le_refl _) hr4 hcl4
  exact ⟨k1, ⟨V, by rw [hV, eT4, eT3, List.append_assoc]; rfl⟩, a4, hdis, fun e => ⟨k1, k4 e, l3 e⟩⟩

theorem bbcReach_inv (hR : BBRoot Φ S) {cands : Array Lit} (hC : CandOK S cands) {s u : Solver}
    (h : BBCReach cands s u) : BBH Φ S s → BBH Φ S u := by
  induction h with
  | refl s => exact id
  | flag c hc _ ih => exact fun h => ih (h.setFlag _ _ _)
  | ok hb c hc hp hn hr _ ih => exact fun h => ih ((bbDecide_spec hR h (hC c hc) hp hn hb).2.2.1 hr)
  | fail hb c hc hp hn hr ha hf _ ih => exact fun h => ih ((bbForced_spec hR h (hC c hc) hp hn hb hr ha _ rfl).2.2.2.2 hf)

/-- The certificate of the candidate loop from a loop-head state. -/
theorem bbCandPre_of (hR : BBRoot Φ S) {cands : Array Lit} (hC : CandOK S cands) {s : Solver} (h : BBH Φ S s) :
    BBCandPre cands s := by
  intro u hb c hc hRe hp hn hr
  have hu := bbcReach_inv hR hC hRe h
  exact ⟨_, ((bbDecide_spec hR hu (hC c hc) hp hn hb).2.2.2 hr).2⟩

/-- The candidate loop of a backbone round. -/
theorem bbCandLoop_spec (hR : BBRoot Φ S) (cands : Array Lit) (hC : CandOK S cands) (tl : UInt64) (u0 : Nat) :
    ∀ (n i : Nat) (kept : Array Lit) (failed : Nat) (units : Array Lit) (x : Solver) (hb : BinOK x)
      (hcp : BBCandPre cands x), cands.size - i < n →
      BBH Φ S x → CandOK S kept → UnI Φ x u0 units failed → (x.trailL = [] → x.level = 0) →
      BBCRes Φ S u0 (backboneCandLoop cands tl i kept failed units x hb hcp) := by
  intro n
  induction n with
  | zero => intro i kept failed units x hb hcp h; omega
  | succ n ih =>
    intro i kept failed units x hb hcp hn hH hK hU hL0
    rw [backboneCandLoop]
    split
    · rename_i hi
      have hci : cands[i] ∈ cands.toList := Array.getElem_mem_toList hi
      have hcc := hC _ hci
      have hn' : cands.size - (i + 1) < n := by omega
      dsimp only [bbDecideAt]
      split
      · exact ih _ _ _ _ _ _ _ hn' (hH.setFlag _ _ _) hK (hU.mono fun _ h => h) hL0
      split
      · split
        · exact ih _ _ _ _ _ _ _ hn' hH (hK.push hcc) hU hL0
        · exact ih _ _ _ _ _ _ _ hn' hH hK hU hL0
      split
      · exact ⟨hH.bbi, hU, hK.append_extract hC _ _, hL0, fun h => absurd rfl h⟩
      rename_i hv1 hv2 _
      have hp : vPos (x.value cands[i]) = false := by simpa using hv1
      have hn0 : vNeg (x.value cands[i]) = false := by simpa using hv2
      obtain ⟨-, ⟨U, hU1⟩, d3, -⟩ := bbDecide_spec hR hH hcc hp hn0 hb
      split
      · rename_i hr
        have hr' : (bbDecide x cands[i] hb).2 = false := by simpa using hr
        exact ih _ _ _ _ _ _ _ hn' (d3 hr') (hK.push hcc)
          (hU.mono (fun z hz => by rw [hU1]; exact List.mem_append_left _ hz)) (fun h => by rw [hU1] at h; simp at h)
      · rename_i hr
        have hr' : (bbDecide x cands[i] hb).2 = true := by simpa using hr
        have ha0 : BBAnaStart (bbDecide x cands[i] hb).1 := hcp x hb _ hci (.refl x) hp hn0 hr'
        obtain ⟨f1, ⟨V, hV⟩, f3, f4, f5⟩ := bbForced_spec hR hH hcc hp hn0 hb hr' ha0 _ rfl
        have hsub5 : ∀ z ∈ x.trailL, z ∈ (bbForced (bbDecide x cands[i] hb).1 x.asg.trail.size x.level
            (bbDecide_bin x cands[i] hb) ha0).2.1.trailL := fun z hz => by rw [hV]; exact List.mem_append_left _ hz
        have hmem5 : (bbForced (bbDecide x cands[i] hb).1 x.asg.trail.size x.level (bbDecide_bin x cands[i] hb) ha0).1
            ∈ (bbForced (bbDecide x cands[i] hb).1 x.asg.trail.size x.level (bbDecide_bin x cands[i] hb) ha0).2.1.trailL := by
          rw [hV]; simp
        have hd : ∀ (k : Nat) (hk : k < units.size), u0 ≤ k → IDX units[k] ≠
            IDX (bbForced (bbDecide x cands[i] hb).1 x.asg.trail.size x.level (bbDecide_bin x cands[i] hb) ha0).1 :=
          fun k hk hk0 => f4 _ (hU.cur k hk hk0)
        have hU5 := (hU.mono hsub5).push f3 hmem5 hd
        by_cases hf : (bbForced (bbDecide x cands[i] hb).1 x.asg.trail.size x.level (bbDecide_bin x cands[i] hb) ha0).2.2
          = true
        · rw [dite_eq_left hf]
          exact ⟨f1, hU5, hK.append_extract hC _ _, (fun h => by rw [h] at hmem5; simp at hmem5),
            fun _ => ⟨f3, hmem5⟩⟩
        · rw [dite_eq_right hf]
          exact ih _ _ _ _ _ _ _ hn' (f5 (by simpa using hf)) hK hU5 (fun h => by rw [h] at hmem5; simp at hmem5)
    · exact ⟨hH.bbi, hU, hK, hL0, fun h => absurd rfl h⟩

/-! ### The rounds -/

theorem flush_lcw (x : Solver) (cands : Array Lit) :
    (flushBackboneCandidates x cands).1.watches = x.watches ∧ (flushBackboneCandidates x cands).1.vars = x.vars ∧
    (flushBackboneCandidates x cands).1.largeClausesWatchedAfterBinaryClauses =
      x.largeClausesWatchedAfterBinaryClauses := by
  unfold flushBackboneCandidates
  simp only [Id.run]
  rw [← Array.forIn_toList]
  refine id_bind_inv (Q := fun st : Solver × Array Lit => st.1.watches = x.watches ∧ st.1.vars = x.vars ∧
    st.1.largeClausesWatchedAfterBinaryClauses = x.largeClausesWatchedAfterBinaryClauses)
    (P := fun st : Solver × Array Lit => st.1.watches = x.watches ∧ st.1.vars = x.vars ∧
    st.1.largeClausesWatchedAfterBinaryClauses = x.largeClausesWatchedAfterBinaryClauses) ?_ (fun a ha => ha)
  refine forIn_list_inv (fun st : Solver × Array Lit => st.1.watches = x.watches ∧ st.1.vars = x.vars ∧
    st.1.largeClausesWatchedAfterBinaryClauses = x.largeClausesWatchedAfterBinaryClauses) _ ?_ _ _ ⟨rfl, rfl, rfl⟩
  intro a b hb
  split
  · exact hb
  · exact hb

theorem learnBB_lcw (units : Array Lit) (n : Nat) : ∀ (s : Solver) (i : Nat),
    (learnBackboneUnits units s i n).watches = s.watches ∧ (learnBackboneUnits units s i n).vars = s.vars ∧
    (learnBackboneUnits units s i n).largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses := by
  intro s i
  fun_induction learnBackboneUnits units s i n with
  | case1 s i h ih =>
    obtain ⟨a, b, c⟩ := ih
    obtain ⟨w, f⟩ := learnedUnit_lcw s (units[i]!)
    obtain ⟨-, v, -, -⟩ := learnedUnit_frame (s := s) (units[i]!)
    exact ⟨a.trans w, b.trans v, c.trans f⟩
  | case2 => exact ⟨rfl, rfl, rfl⟩

/-- The end of a round keeps the flag condition. -/
theorem roundEndG_lcw (failed : Nat) (r : BBRound) (h : LcwOK r.s) : LcwOK (backboneRoundEndG failed r).1 := by
  unfold backboneRoundEndG
  have h2 : LcwOK (if r.inconsistent == INVALID_LIT then flushBackboneCandidates r.s r.cands else (r.s, r.cands)).1 := by
    split
    · obtain ⟨a, b, c⟩ := flush_lcw r.s r.cands
      intro e; rw [c] at e; rw [a, b]; exact h e
    · exact h
  generalize (if r.inconsistent == INVALID_LIT then flushBackboneCandidates r.s r.cands
      else (r.s, r.cands)) = Q at h2 ⊢
  obtain ⟨u, cs⟩ := Q
  dsimp only at h2 ⊢
  have h3 : LcwOK (if u.asg.trail.size != 0 then u.backboneBacktrack 0 0 else u) := by
    split
    · exact h2
    · exact h2
  generalize (if u.asg.trail.size != 0 then u.backboneBacktrack 0 0 else u) = v at h3 ⊢
  split
  · obtain ⟨a, b, c⟩ := learnBB_lcw r.units r.failed v failed
    have h4 : LcwOK (learnBackboneUnits r.units v failed r.failed) := by
      intro e; rw [c] at e; rw [a, b]; exact h3 e
    exact probingPropagateG_lcwOK _ none true h4
  · exact h3

theorem backboneRounds_spec {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K)
    (hKl : ∀ {s c f u}, K s c f u → LcwOK s) {s0 : Solver}
    (tl : UInt64) (rl : Nat) : ∀ (n round : Nat) (cands : Array Lit) (failed : Nat) (units : Array Lit)
    (s : Solver) (h : K s cands failed units), rl - round < n → RStart Φ s0 s → CandOK s cands →
    (∀ u ∈ units.toList, Implied Φ [u]) → failed = units.size →
    BBRRes Φ s0 (backboneRoundsG hK tl rl round cands failed units s h) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ n ih =>
  intro round cands failed units s h hn hR hC hu hf
  have stay : BBRRes Φ s0 (s, cands, INVALID_LIT) := ⟨hR.pgood, fun h => absurd rfl h⟩
  rw [backboneRoundsG]
  by_cases c1 : round ≥ rl
  · rw [ite_eq_left c1]; exact stay
  rw [ite_eq_right c1]
  by_cases c2 : s.stats.backbone_ticks > tl
  · rw [ite_eq_left c2]; exact stay
  rw [ite_eq_right c2]
  by_cases c3 : s.terminationFlagged = true
  · rw [ite_eq_left c3]; exact stay
  rw [ite_eq_right c3]
  dsimp only
  have hS := hR.inv
  have hST := trail_nil_of_unflushed hS.inv hR.level hR.unfl
  have hSp : s.propagate = 0 := by rw [hR.prop, hST]; rfl
  have hRt : BBRoot Φ s := ⟨hS, hR.level, hST, hSp, hKl h⟩
  have hL := bbCandLoop_spec hRt cands hC tl failed (cands.size + 1) 0 #[] failed units s (hK.bin h) (hK.ana h)
    (by omega) (BBH.init hST hSp hS.clean hS.anaEmpty) (fun _ h => by simp at h)
    ⟨hu, hf, by omega, fun k hk hk0 => by omega, fun j k hj hk hj0 _ _ => by omega⟩ (fun _ => hR.level)
  obtain ⟨e1, e2⟩ := roundEnd_spec hR failed _ hL
  by_cases hs : (backboneRoundEndG failed (backboneCandLoop cands tl 0 #[] failed units s (hK.bin h)
      (hK.ana h))).2.2 = true
  · rw [dite_eq_left hs]
    obtain ⟨i1, i2, i3⟩ := e1 hs
    exact ⟨⟨fun _ => ⟨i2, i3⟩, fun e => by rw [i1] at e; simp at e⟩, fun h => absurd rfl h⟩
  rw [dite_eq_right hs]
  obtain ⟨t1, t2, t3, t4, t5⟩ := e2 (by simpa using hs)
  by_cases hi : ((backboneCandLoop cands tl 0 #[] failed units s (hK.bin h) (hK.ana h)).inconsistent
      != INVALID_LIT) = true
  · rw [dite_eq_left hi]
    exact ⟨t1.pgood, fun _ => t5 (by simpa using hi)⟩
  rw [dite_eq_right hi]
  by_cases he : (backboneRoundEndG failed (backboneCandLoop cands tl 0 #[] failed units s (hK.bin h)
      (hK.ana h))).2.1.isEmpty = true
  · rw [ite_eq_left he]; exact ⟨t1.pgood, fun h => absurd rfl h⟩
  rw [ite_eq_right he]
  exact ih (round + 1) _ _ _ _ _ (by omega) t1 t2 t3 t4

/-! ### The computation -/

/-- `compute_backbone`. -/
theorem computeBackbone_spec {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K)
    (hKl : ∀ {s c f u}, K s c f u → LcwOK s) {s0 s : Solver}
    (h : BBStart K s) (hR : RStart Φ s0 s) : PRes Φ s0 (computeBackboneG hK s h) := by
  have hsm : s.vars.toNat < 2 ^ 30 := hR.inv.inv.ws.varsBound
  have hC := schedule_candOK hsm
  unfold computeBackboneG
  unfold BBStart at h
  generalize s.scheduleBackboneCandidates = cands at hC h ⊢
  generalize s.effortLimit s.stats.backbone_ticks s.options.backboneeffort = tl
  dsimp only
  have hR1 : RStart Φ s0 s ∧ CandOK s cands := ⟨hR, hC⟩
  generalize s = s1 at hR1 h ⊢
  have hRR := backboneRounds_spec hK hKl tl (min (UInt64.ofNat s1.options.backbonerounds *
    s1.stats.backbone_computations).toNat s1.options.backbonemaxrounds) _ 0 cands 0 #[] s1 h (Nat.lt_succ_self _)
    hR1.1 hR1.2 (by simp) rfl
  generalize backboneRoundsG hK tl _ 0 cands 0 #[] s1 h = res at hRR
  obtain ⟨s2, cands2, inc⟩ := res
  dsimp only at hRR ⊢
  obtain ⟨hP, hI⟩ := hRR
  have hP3 : PGood Φ s0 (if (inc != INVALID_LIT && !s2.inconsistent) = true then
      ((s2.learnedUnit inc).probingPropagateG none true).1 else s2) := by
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
      obtain ⟨i1, i2, i3, i4, i5⟩ := hI hc.1
      obtain ⟨a, b, c, _, _⟩ := hP.2 i1
      obtain ⟨u1, u2⟩ := learnedUnit_spec a i3 i4 i5 i2
      obtain ⟨f1, _, _, f4⟩ := learnedUnit_frame (s := s2) inc
      obtain ⟨p1, p2, _, _, p5, p6⟩ := probingProp_root u1 (by rw [f1, c])
      generalize (s2.learnedUnit inc).probingPropagateG none true = P at p1 p2 p5 p6
      obtain ⟨z, cf⟩ := P
      dsimp only at p1 p2 p5 p6 ⊢
      cases cf with
      | none =>
        obtain ⟨g1, g2, g3, g4⟩ := p5 rfl
        refine ⟨fun e => by rw [g4, f4, i1] at e; simp at e, fun _ => ⟨g1, b.trans ((u2.trans p1).cont g1.inv.core), p2, g2, g3⟩⟩
      | some cf =>
        obtain ⟨j1, j2⟩ := p6 (by simp)
        exact ⟨fun _ => ⟨j2, p2⟩, fun e => by rw [j1] at e; simp at e⟩
    · exact hP
  generalize (if (inc != INVALID_LIT && !s2.inconsistent) = true then
      ((s2.learnedUnit inc).probingPropagateG none true).1 else s2) = s3 at hP3
  split
  · exact Or.inr hP3
  · exact Or.inr (hP3.of_sfr (keep_sfr s3 cands2))

/-- `kissat_binary_clauses_backbone` keeps the probing invariant. -/
theorem backbone_ok {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K)
    (hKl : ∀ {s c f u}, K s c f u → LcwOK s) (Φ : (Nat → Bool) → Prop)
    (s0 : Solver) (t : Solver) (hc : t.inconsistent = false → BBStart K (INC! t backbone_computations))
    (h : PGood Φ s0 t) : PRes Φ s0 (binaryClausesBackboneG hK t hc) := by
  unfold binaryClausesBackboneG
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
  exact computeBackbone_spec hK hKl _ (hR.of_sfr (by sf_rfl))

/-- `binaryClausesBackbone` unless stopped. -/
theorem bbStep_res {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K)
    (hKl : ∀ {s c f u}, K s c f u → LcwOK s) {Φ : (Nat → Bool) → Prop}
    {s0 t : Solver} (hc : BBPre K t) (h : PRes Φ s0 t) : PRes Φ s0 (bbStepG hK t hc) := by
  unfold bbStepG
  split
  · exact h
  · rename_i hn
    rcases h with h | h
    · exact absurd h hn
    · exact backbone_ok hK hKl Φ s0 t _ h

end

end Solver
end LeanKissat
