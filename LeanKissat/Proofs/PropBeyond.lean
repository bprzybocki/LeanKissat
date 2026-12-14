import LeanKissat.Proofs.SearchProp

/-!
# Propagation beyond conflicts (`propbeyond.c`, warm-up)

`PROPAGATE_LITERAL` with `CONTINUE_PROPAGATING_AFTER_CONFLICT` visits the whole watch list even
after a conflict. `PS.runB` is the specification loop without the early exit.
-/

namespace LeanKissat
namespace Solver
open Arena

namespace PS

/-- Process all entries, also after a conflict. -/
def runB (probing jump : Bool) (level : UInt32) (notLit : Lit) : PS → List WEntry → PS
  | st, [] => st
  | st, e :: es => runB probing jump level notLit (step probing jump level notLit st e) es

theorem runB_sz (probing jump : Bool) (lv : UInt32) (notLit : Lit) :
    ∀ (es : List WEntry) (st : PS), PSz (runB probing jump lv notLit st es).s st.s ∧
      ASz (runB probing jump lv notLit st es).a st.a := by
  intro es; induction es with
  | nil => intro st; exact ⟨PSz.refl _, ASz.refl _⟩
  | cons e es ih =>
    intro st; unfold runB
    obtain ⟨h1, h2⟩ := ih (step probing jump lv notLit st e)
    obtain ⟨g1, g2⟩ := step_sz probing jump lv notLit st e
    exact ⟨h1.trans g1, h2.trans g2⟩

end PS

theorem propLoopB_spec (probing jump : Bool) (level : UInt32) (notLit : Lit) (W0 : List UInt32)
    (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (dl : U32Vec) (s : Solver) (ticks : UInt64)
    (res : Option CRef) :
    ∀ (out : List WEntry) (dlist : List (Lit × Lit × Ref)),
    LoopRel W0 ws p q out → dl.view = flatDelayed dlist →
    Corr (propLoop none true probing jump level notLit ws p q a arena dl s ticks res)
      (PS.runB probing jump level notLit ⟨out, a, arena, dlist, s, res⟩ (parseWatches (W0.drop p))) := by
  fun_induction propLoop none true probing jump level notLit ws p q a arena dl s ticks res
  case case1 ws p q a arena dl s ticks res hp hres =>
    exact absurd hres (by simp)
  case case12 ws p q a arena dl s ticks res hp =>
    intro out dlist hrel hdl
    have hpw : W0.length ≤ p := by have := hrel.size_eq; omega
    rw [List.drop_eq_nil_of_le hpw]
    simp only [parseWatches, PS.runB]
    refine ⟨rfl, rfl, rfl, rfl, hdl, ?_⟩
    simp only
    rw [copyRest_spec ws p q hrel.qp, hrel.take, hrel.drop, List.drop_eq_nil_of_le hpw,
      List.append_nil]
  case case2 ws p q a arena dl s ticks res hp hres head blocking bv hb ws' hv ih =>
    intro out dlist hrel hdl
    rw [hrel.parse_bin hp hb, PS.runB]
    have hstep : PS.step probing jump level notLit ⟨out, a, arena, dlist, s, res⟩ (.bin (watchLit ws[p])) =
        ⟨out ++ [.bin (watchLit ws[p])], a, arena, dlist, s, res⟩ := by
      simp only [PS.step]; rw [ite_eq_left hv]
    rw [hstep]
    exact ih _ _ (hrel.bin hp hb) hdl
  case case3 ws p q a arena dl s ticks res hp hres head blocking bv hb ws' hv hf s' ih =>
    intro out dlist hrel hdl
    rw [hrel.parse_bin hp hb, PS.runB]
    have hstep : PS.step probing jump level notLit ⟨out, a, arena, dlist, s, res⟩ (.bin (watchLit ws[p])) =
        ⟨out ++ [.bin (watchLit ws[p])], a, arena, dlist, s', some .binConflict⟩ := by
      simp only [PS.step]; rw [ite_eq_right hv, ite_eq_left hf]
    rw [hstep]
    exact ih _ _ (hrel.bin hp hb) hdl
  case case4 ws p q a arena dl s ticks res hp hres head blocking bv hb ws' hv hf oidx reason s' a' ih =>
    intro out dlist hrel hdl
    rw [hrel.parse_bin hp hb, PS.runB]
    have hstep : PS.step probing jump level notLit ⟨out, a, arena, dlist, s, res⟩ (.bin (watchLit ws[p])) =
        ⟨out ++ [.bin (watchLit ws[p])], a', arena, dlist, s', res⟩ := by
      simp only [PS.step]; rw [ite_eq_right hv, ite_eq_right hf]; rfl
    rw [hstep]
    exact ih _ _ (hrel.bin hp hb) hdl
  case case5 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ih =>
    intro out dlist hrel hdl
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runB]
    have hstep : PS.step probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out ++ [.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))], a, arena, dlist, s, res⟩ := by
      simp only [PS.step]; rw [ite_eq_left hv]
    rw [hstep]
    exact ih _ _ (hrel.large_same hp hb') hdl
  case case6 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg ih =>
    intro out dlist hrel hdl
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runB]
    have hstep : PS.step probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out, a, arena, dlist, s, res⟩ := by
      simp only [PS.step]; rw [ite_eq_right hv, ite_eq_left hg]
    rw [hstep]
    have : q' - 2 = q := by simp [q']
    rw [this] at ih
    exact ih _ _ (hrel.large_drop hp hb') hdl
  case case7 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov ws'' ih =>
    intro out dlist hrel hdl
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runB]
    have hstep : PS.step probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out ++ [.large other (watchRef (ws.get! (p + 1)))], a, arena, dlist, s, res⟩ := by
      simp only [PS.step]; rw [ite_eq_right hv, ite_eq_right hg, ite_eq_left hov]
    rw [hstep]
    have : q' - 2 = q := by simp [q']
    simp only [ws'', this] at ih
    exact ih _ _ (hrel.large_keep hp hb' other) hdl
  case case8 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov size searched r0 r hr replacement arena' dl' ih =>
    intro out dlist hrel hdl
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runB]
    have hstep : PS.step probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out, a, arena', dlist ++ [(replacement, other, ref)], s, res⟩ := by
      simp only [PS.step]; rw [ite_eq_right hv, ite_eq_right hg, ite_eq_right hov]
      have hr' := hr; simp only [r, r0, size, searched, ref, tail, dite_eq_ite] at hr'
      rw [ite_eq_left hr']; rfl
    rw [hstep]
    have : q' - 2 = q := by simp [q']
    rw [this] at ih
    refine ih _ _ (hrel.large_drop hp hb') ?_
    simp only [dl', U32Vec.view_push, hdl, flatDelayed_append]
    simp
  case case9 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov size searched r0 r hr hig ih =>
    exact absurd hig (by simp)
  case case10 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov size searched r0 r hr hig hov0 ih =>
    intro out dlist hrel hdl
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runB]
    have hstep : PS.step probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out ++ [.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))], a, arena, dlist, s,
          some (.large ref)⟩ := by
      simp only [PS.step]; rw [ite_eq_right hv, ite_eq_right hg, ite_eq_right hov]
      have hr' := hr; simp only [r, r0, size, searched, ref, tail, dite_eq_ite] at hr'
      rw [ite_eq_right hr', ite_eq_left hov0]
    rw [hstep]
    exact ih _ _ (hrel.large_same hp hb') hdl
  case case11 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov size searched r0 r hr hig hov0 alevel s' a' ih =>
    intro out dlist hrel hdl
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runB]
    have hstep : PS.step probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out ++ [.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))], a', arena, dlist, s', res⟩ := by
      simp only [PS.step]; rw [ite_eq_right hv, ite_eq_right hg, ite_eq_right hov]
      have hr' := hr; simp only [r, r0, size, searched, ref, tail, dite_eq_ite] at hr'
      rw [ite_eq_right hr', ite_eq_right hov0]; rfl
    rw [hstep]
    exact ih _ _ (hrel.large_same hp hb') hdl

theorem asg_assign_unflushed (a : Asg) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32)
    (hk : k ≠ 0) : (a.assign probing k bb x rr).unflushed = a.unflushed := by
  show a.unflushed + (k == 0).toUInt32 = a.unflushed
  have : (k == 0) = false := by simpa using hk
  rw [this]; show a.unflushed + 0 = a.unflushed; simp

/-- A propagation step of a literal above the root level does not assign at the root level. -/
theorem step_unflushed {s0 : Solver} {bey : Bool} {i : Nat} {lit : Lit} {st : PS} {done rest : List WEntry}
    {e : WEntry} (H : StepHyp s0 i lit st done rest e bey) (probing jump : Bool) {lv : UInt32}
    (hlv : lv.toNat = s0.lvl lit) (h0 : lv ≠ 0) :
    (PS.step probing jump lv (NOT lit) st e).a.unflushed = st.a.unflushed := by
  cases e with
  | bin b =>
    unfold PS.step; simp only
    split
    · rfl
    split
    · rfl
    · exact asg_assign_unflushed _ _ _ _ _ _ h0
  | large b r =>
    unfold PS.step; simp only
    by_cases hbt : vTrue (st.a.values.get! b.toNat) = true
    · rw [ite_eq_left hbt]
    rw [ite_eq_right hbt]
    have hr0 := (H.ctx.ws.refOK _ _ _ H.mem).1
    have hgeq : st.arena.garbage r = s0.arena.garbage r := by
      unfold garbage flag; rw [H.run.arena.word0 r hr0]
    by_cases hg : st.arena.garbage r = true
    · rw [ite_eq_left hg]
    rw [ite_eq_right hg]
    have F := H.largeFacts (by rw [← hgeq]; simpa using hg)
    by_cases hot : vTrue (st.a.values.get! (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit).toNat) = true
    · rw [ite_eq_left hot]
    rw [ite_eq_right hot]
    generalize (if findReplacement st.arena st.a.values r (st.arena.searched r).toNat
        (st.arena.size r).toNat < (st.arena.size r).toNat then
        findReplacement st.arena st.a.values r (st.arena.searched r).toNat (st.arena.size r).toNat
      else if findReplacement st.arena st.a.values r 2 (st.arena.searched r).toNat <
        (st.arena.searched r).toNat then findReplacement st.arena st.a.values r 2 (st.arena.searched r).toNat
      else (st.arena.size r).toNat) = R
    by_cases hR : R < (st.arena.size r).toNat
    · rw [ite_eq_left hR]
    rw [ite_eq_right hR]
    split
    · rfl
    · show (st.a.assign probing _ false _ r).unflushed = _
      apply asg_assign_unflushed
      -- the assignment level is at least the level of `NOT lit`
      generalize hother : st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit = other
      have hw := F.watch
      rw [hother] at hw
      have hne := F.ne01
      have hsz := F.size3
      have hlvN : (st.a.aLevel.get! (IDX (NOT lit)).toNat).toNat = lv.toNat := by
        have e1 := (H.run.persist lit H.ctx.litTrue).2
        have e2 := H.run.core.lvlVar lit
        unfold lvl at e1 e2
        show ((V s0 st).asg.aLevel.get! (IDX (NOT lit)).toNat).toNat = _
        rw [e2, e1, hlv]; rfl
      obtain ⟨_, hle⟩ := le_asgAssignmentLevel st.arena st.a.aLevel other r 0 (st.arena.size r).toNat 0
      intro hz
      rcases hw with ⟨h0', h1'⟩ | ⟨h1', h0'⟩
      · have := hle 0 (Nat.le_refl _) (by omega) (by rw [← h1']; exact hne)
        rw [h0', hz] at this
        have := UInt32.le_iff_toNat_le.mp this
        simp at this; rw [hlvN] at this
        exact h0 (UInt32.toNat_inj.mp (by simpa using this))
      · have := hle 1 (by omega) (by omega) (by rw [← h0']; exact Ne.symm hne)
        rw [h1', hz] at this
        have := UInt32.le_iff_toNat_le.mp this
        simp at this; rw [hlvN] at this
        exact h0 (UInt32.toNat_inj.mp (by simpa using this))


namespace PS

theorem runB_frame (probing jump : Bool) (lv : UInt32) (notLit : Lit) :
    ∀ (es : List WEntry) (st : PS), Frame (PS.runB probing jump lv notLit st es).s st.s := by
  intro es
  induction es with
  | nil => intro st; exact Frame.refl _
  | cons e es ih => intro st; exact (ih _).trans (PS.step_frame _ _ _ _ _ _)

theorem runB_bits (probing jump : Bool) (lv : UInt32) (notLit : Lit) :
    ∀ (es : List WEntry) (st : PS), BitsShrink (PS.runB probing jump lv notLit st es).a st.a := by
  intro es
  induction es with
  | nil => intro st; exact BitsShrink.refl _
  | cons e es ih => intro st; exact (PS.step_bits _ _ _ _ _ _).trans (ih _)

theorem runB_active (probing jump : Bool) (lv : UInt32) (notLit : Lit) (n : Nat) :
    ∀ (es : List WEntry) (st : PS), 2 * n ≤ st.a.values.size → ActOK st.s.flags st.a.values n →
      ActOK (PS.runB probing jump lv notLit st es).s.flags (PS.runB probing jump lv notLit st es).a.values n := by
  intro es
  induction es with
  | nil => intro st _ h; exact h
  | cons e es ih =>
    intro st hsz h
    obtain ⟨h1, h2⟩ := PS.step_active probing jump lv notLit st e n hsz h
    exact ih _ (by rw [h2]; exact hsz) h1

end PS

theorem run_allB {Φ : (Nat → Bool) → Prop} {s0 : Solver} {i : Nat} {lit : Lit}
    (hctx : CtxS s0 i lit) (hjc : JCtx Φ s0) (probing jump : Bool)
    {lv : UInt32} (hlv : lv.toNat = s0.lvl lit) :
    ∀ (es : List WEntry) (st : PS) (done : List WEntry), RunInv s0 i (NOT lit) st done true →
    WSInv s0 (NOT lit) st es → JustInv Φ s0 st → s0.entries (NOT lit) = done ++ es →
    RunInv s0 i (NOT lit) (PS.runB probing jump lv (NOT lit) st es) (done ++ es) true ∧
    WSInv s0 (NOT lit) (PS.runB probing jump lv (NOT lit) st es) [] ∧
    JustInv Φ s0 (PS.runB probing jump lv (NOT lit) st es) ∧
    (lv ≠ 0 → (PS.runB probing jump lv (NOT lit) st es).a.unflushed = st.a.unflushed) := by
  have hlv' : lv.toNat ≤ s0.level.toNat := by
    rw [hlv]; exact hctx.levelOK.trueLe lit hctx.litTrue
  intro es
  induction es with
  | nil => intro st done h hw hj _; simpa [PS.runB] using ⟨h, hw, hj⟩
  | cons e es ih =>
    intro st done h hw hj hsplit
    rw [PS.runB]
    have H : StepHyp s0 i lit st done es e true := ⟨hctx, h, fun h => absurd h (by simp), hsplit⟩
    have hstep : RunInv s0 i (NOT lit) (PS.step probing jump lv (NOT lit) st e) (done ++ [e]) true := by
      cases e with
      | bin b => exact step_bin H probing jump hlv'
      | large b r => exact step_large H probing jump lv
    obtain ⟨a1, a2, a3, a4⟩ := ih _ _ hstep (ws_step H hw probing jump lv) (just_step H hj hjc probing jump hlv)
      (by rw [hsplit]; simp)
    refine ⟨by simpa using a1, a2, a3, fun h0 => (a4 h0).trans (step_unflushed H probing jump hlv h0)⟩

theorem run_actB {s0 : Solver} {i : Nat} {lit : Lit} (hctx : CtxS s0 i lit) (hG : DBAct s0) (probing jump : Bool)
    {lv : UInt32} (hlv : lv.toNat = s0.lvl lit) :
    ∀ (es : List WEntry) (st : PS) (done : List WEntry), RunInv s0 i (NOT lit) st done true →
    s0.entries (NOT lit) = done ++ es → ActRun s0 st → ActRun s0 (PS.runB probing jump lv (NOT lit) st es) := by
  have hlv' : lv.toNat ≤ s0.level.toNat := by
    rw [hlv]; exact hctx.levelOK.trueLe lit hctx.litTrue
  intro es
  induction es with
  | nil => intro st done _ _ hA; exact hA
  | cons e es ih =>
    intro st done h hsplit hA
    rw [PS.runB]
    have H : StepHyp s0 i lit st done es e true := ⟨hctx, h, fun h => absurd h (by simp), hsplit⟩
    have hstep : RunInv s0 i (NOT lit) (PS.step probing jump lv (NOT lit) st e) (done ++ [e]) true := by
      cases e with
      | bin b => exact step_bin H probing jump hlv'
      | large b r => exact step_large H probing jump lv
    exact ih _ _ hstep (by rw [hsplit]; simp) (act_step H hA hG probing jump lv)

theorem propagateLiteralB_eq (s : Solver) (lit : Lit) :
    s.propagateLiteral none true lit =
      propFinish ((s.watches.set! (NOT lit).toNat WVec.empty)) (NOT lit)
        (propLoop none true s.probing (s.options.jumpreasons != 0 && s.classification.bigbig)
          (s.asg.aLevel.get! (IDX lit).toNat) (NOT lit) (s.watches[(NOT lit).toNat]!) 0 0 s.asg
          s.arena s.delayed { s with asg := {}, arena := {}, delayed := .empty, watches := #[] }
          (1 + cacheLines (UInt64.ofNat (s.watches[(NOT lit).toNat]!).size)) none) := rfl

/-- The outcome of propagating one literal beyond conflicts. -/
structure PropOutB (Φ : (Nat → Bool) → Prop) (s0 : Solver) (i : Nat) (lit : Lit) (s1 : Solver)
    (res : Option CRef) : Prop where
  frame : Frame s1 s0
  core : s1.Core
  levelOK : s1.LevelOK
  ws : s1.WatchStruct
  layout : s1.arena.Layout
  trail : ∃ ext, s1.trailL = s0.trailL ++ ext
  persist : ∀ l, s0.IsTrue l → s1.IsTrue l ∧ s1.lvl l = s0.lvl l
  live : ∀ r, s1.LiveRef r ↔ s0.LiveRef r
  perm : ∀ r, s0.LiveRef r → (s1.clauseL r).Perm (s0.clauseL r)
  word0 : ∀ r, s0.LiveRef r → s1.arena.word0 r = s0.arena.word0 r
  bins : ∀ a b, s1.BinWatched a b ↔ s0.BinWatched a b
  reasons : s1.ReasonOK
  roots : RootImplied Φ s1
  rsizes : s1.ReasonSizes
  binImp : BinImplied Φ s1
  refs : s1.refsL = s0.refsL
  invC : ∀ c, s1.InDB c → s1.InvSAt i c
  bits : BitsShrink s1.asg s0.asg
  act : ∀ n, 2 * n ≤ s0.asg.values.size → ActOK s0.flags s0.asg.values n → ActOK s1.flags s1.asg.values n
  vsize : s1.asg.values.size = s0.asg.values.size
  unfl : s0.lvl lit ≠ 0 → s1.asg.unflushed = s0.asg.unflushed
  actR : ActStep s0 s1
  sz : SzMono s1 s0

theorem propagateLiteralB_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {i : Nat} {lit : Lit}
    (hctx : CtxS s i lit) (hjc : JCtx Φ s) :
    PropOutB Φ s i lit (s.propagateLiteral none true lit).1 (s.propagateLiteral none true lit).2 := by
  rw [propagateLiteralB_eq]
  generalize (s.options.jumpreasons != 0 && s.classification.bigbig) = jump
  generalize hcold : ({ s with asg := {}, arena := {}, delayed := .empty, watches := #[] } : Solver) = cold
  have hprob : cold.probing = s.probing := by rw [← hcold]
  generalize hlv : s.asg.aLevel.get! (IDX lit).toNat = lv
  have hlv' : lv.toNat = s.lvl lit := by rw [← hlv]; rfl
  -- the spec run
  have hrel : LoopRel (s.watches[(NOT lit).toNat]!).data.toList (s.watches[(NOT lit).toNat]!) 0 0 [] :=
    ⟨rfl, Nat.le_refl _, Nat.zero_le _, rfl, by simp only [List.drop_zero]; exact hctx.ws.words (NOT lit), by simp [encodeWatches]⟩
  have hdl0 : s.delayed.view = flatDelayed [] := by
    apply List.eq_nil_of_length_eq_zero; simp [hctx.ws.delayed]
  have hcorr := propLoopB_spec s.probing jump lv (NOT lit) _ _ 0 0 s.asg s.arena s.delayed cold
    (1 + cacheLines (UInt64.ofNat (s.watches[(NOT lit).toNat]!).size)) none [] [] hrel hdl0
  simp only [List.drop_zero] at hcorr
  have hentries : parseWatches (s.watches[(NOT lit).toNat]!).data.toList = s.entries (NOT lit) := rfl
  rw [hentries] at hcorr
  have hinit : (⟨[], s.asg, s.arena, [], cold, none⟩ : PS) = PS.init s cold := rfl
  rw [hinit] at hcorr
  obtain ⟨hR, hW, hJ, hU⟩ := run_allB hctx hjc s.probing jump hlv' (s.entries (NOT lit)) (PS.init s cold) []
    (RunInv.init hctx cold true) (WSInv.init s hctx.ws (NOT lit) cold) (JustInv.init hjc cold) rfl
  simp only [List.nil_append] at hR
  have hfr := PS.runB_frame s.probing jump lv (NOT lit) (s.entries (NOT lit)) (PS.init s cold)
  have hbits := PS.runB_bits s.probing jump lv (NOT lit) (s.entries (NOT lit)) (PS.init s cold)
  have hact := PS.runB_active s.probing jump lv (NOT lit)
  have hvs : ∀ (es : List WEntry) (st : PS), (PS.runB s.probing jump lv (NOT lit) st es).a.values.size = st.a.values.size := by
    intro es; induction es with
    | nil => intro st; rfl
    | cons e es ih => intro st; unfold PS.runB
                      rw [ih]; exact (PS.step_active _ _ _ _ st e 0 (by omega) (fun v hv => absurd hv (by omega))).2
  have hvs1 := hvs (s.entries (NOT lit)) (PS.init s cold)
  have hact1 := fun n => hact n (s.entries (NOT lit)) (PS.init s cold)
  have hactR : DBAct s → ActF s.flags s.asg s.vars.toNat → DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable →
      UnitsOK s → ActRun s (PS.runB s.probing jump lv (NOT lit) (PS.init s cold) (s.entries (NOT lit))) := by
    intro hG hA hD hU
    refine run_actB hctx hG s.probing jump hlv' (s.entries (NOT lit)) (PS.init s cold) []
      (RunInv.init hctx cold true) rfl ?_
    rw [← hcold]; exact ⟨hA, NSame.refl _ _ _, hD, rfl, hU.congr rfl rfl rfl rfl rfl rfl (fun _ => rfl)⟩
  have hsz1 := PS.runB_sz s.probing jump lv (NOT lit) (s.entries (NOT lit)) (PS.init s cold)
  generalize PS.runB s.probing jump lv (NOT lit) (PS.init s cold) (s.entries (NOT lit)) = st
    at hcorr hR hW hJ hU hfr hbits hvs1 hact1 hactR hsz1
  have hfr' : Frame st.s s := by
    refine hfr.trans ?_
    rw [← hcold]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize propLoop none true s.probing jump lv (NOT lit) (s.watches[(NOT lit).toNat]!) 0 0
    s.asg s.arena s.delayed cold (1 + cacheLines (UInt64.ofNat (s.watches[(NOT lit).toNat]!).size))
    none = R at hcorr
  obtain ⟨ws, p, q, a, arena, delayed, s', ticks, res⟩ := R
  obtain ⟨ha, harena, hs', hres, hdel, htake⟩ := hcorr
  simp only at ha harena hs' hres hdel htake
  subst ha harena hs' hres
  have hfin := propFinish_props (s.watches.set! (NOT lit).toNat WVec.empty) (NOT lit) ws p q st.a
    st.arena delayed st.s ticks st.res
  have hfsz := propFinish_size (s.watches.set! (NOT lit).toNat WVec.empty) (NOT lit) ws p q st.a
    st.arena delayed st.s ticks st.res
  generalize propFinish (s.watches.set! (NOT lit).toNat WVec.empty) (NOT lit)
    ⟨ws, p, q, st.a, st.arena, delayed, st.s, ticks, st.res⟩ = out at hfin hfsz ⊢
  obtain ⟨s1, res⟩ := out
  obtain ⟨e2, ea, ear, ew, ed, efr, ec0, ec1, efl, eq1, esc, est, eun⟩ := hfin
  simp only at e2 ea ear ew ed efr ec0 ec1 efl eq1 esc est ⊢
  subst e2
  have hfrs : Frame s1 s := efr.trans hfr'
  -- the virtual solver
  have hsv : SameView s1 (V s st) := sameView_of ea ear hfrs.frameTrail hfrs.propagate hfrs.vars
  have eT : s1.IsTrue = (V s st).IsTrue := by funext l; simp [IsTrue, ea, V]
  have eF : s1.IsFalse = (V s st).IsFalse := by funext l; simp [IsFalse, ea, V]
  have eL : s1.lvl = (V s st).lvl := by funext l; simp [lvl, ea, V]
  have eTr : s1.trailL = (V s st).trailL := by simp [trailL, ea, V]
  have eLive : ∀ r, s1.LiveRef r ↔ (V s st).LiveRef r := by
    intro r; simp [LiveRef, refsL, ear, V]
  have eCl : ∀ r, s1.clauseL r = (V s st).clauseL r := by intro r; simp [clauseL, ear, V]
  -- watch lists
  have hX : ((copyRest ws p q).1.shrink (copyRest ws p q).2).data.toList = encodeWatches st.out := by
    rw [← htake]; simp [WVec.shrink]
  have hn : (NOT lit).toNat < s.watches.size := by
    have := hctx.ws.watchesSize
    have := validLit_lt (validLit_not hctx.valid)
    omega
  have hwlEq : ∀ l, WL s (NOT lit) st [] l = (if l = NOT lit then st.out else
      parseWatches (s.watches[l.toNat]!).data.toList ++ delayedFor st.delayed l) := by
    intro l; unfold WL; by_cases e : l = NOT lit
    · simp [e]
    · simp only [e, ite_false]; rfl
  have fw := final_watches s.watches (NOT lit) ((copyRest ws p q).1.shrink (copyRest ws p q).2)
    delayed st.out st.delayed hn hX hdel hW.delayedNe
    (fun x hx => by
      have := hW.delayedValid x hx
      have := hctx.ws.watchesSize
      rw [IDX_toNat] at *; omega)
    (fun l => hctx.ws.words l)
    (fun l => by rw [← hwlEq]; exact hW.wf l)
  simp only at fw
  have hent : ∀ l, s1.entries l = WL s (NOT lit) st [] l := by
    intro l
    show parseWatches (s1.watches[l.toNat]!).data.toList = _
    rw [ew, (fw.2 l).1, hwlEq]
  have hbins : ∀ a b, s1.BinWatched a b ↔ s.BinWatched a b := by
    intro a b
    show WEntry.bin b ∈ s1.entries a ↔ _
    rw [hent]; exact hW.bins a b
  have hbinsV : ∀ a b, s1.BinWatched a b ↔ (V s st).BinWatched a b := hbins
  have hDB : ∀ c, s1.InDB c ↔ (V s st).InDB c := inDB_transfer eLive eCl hbinsV
  have hA := hR.arena
  obtain ⟨ext, hext⟩ := hR.trail
  have hc1 : s1.Core := hsv.core hR.core
  have hext1 : s1.trailL = s.trailL ++ ext := by rw [eTr]; exact hext
  have hpersist : ∀ l, s.IsTrue l → s1.IsTrue l ∧ s1.lvl l = s.lvl l := by
    intro l hl; rw [eT, eL]; exact hR.persist l hl
  have hlvlT : ∀ l, s1.IsTrue l → s1.lvl l ≤ s.level.toNat := by
    intro l hl; rw [eT] at hl; rw [eL]; exact hR.lvl_true hctx.levelOK hl
  have hpush : ∀ p', s1.pushLevel p' = s.pushLevel p' := by
    intro p'; unfold pushLevel framesL; rw [hfrs.frameTrail]
  refine ⟨hfrs, hc1, ?lv, ?ws, by rw [ear]; exact hA.layout, ⟨ext, hext1⟩, hpersist,
    fun r => (eLive r).trans (hA.liveRef r), ?perm, ?w0, hbins, ?rs, ?roots, ?rsz, ?binImp, ?refs, ?invC,
    by rw [ea]; exact hbits, fun n hn ha => by
      rw [ea, efl]; rw [← hcold] at hact1
      have := hact1 n hn ha; exact this, by rw [ea]; exact hvs1, ?unfl, fun hG hA hD hU => by
      obtain ⟨a1, a2, a3, a4⟩ := hactR hG hA hD hU
      exact ⟨by rw [ea, efl]; exact a1, by rw [ea, efl]; exact a2, by rw [ea, efl, eq1, esc, est]; exact a3,
        (UnitsOK.congr (s := { st.s with asg := st.a }) eun efr.importLit efr.importBits efr.exportMap efr.vars ea (fun _ => by rw [efl]) a4.2)⟩, ?sz⟩
  case sz =>
    obtain ⟨⟨z1, -, z3, z4, z5, z6, z7⟩, ⟨a1, a2, a3, a4⟩⟩ := hsz1
    have hinit : (PS.init s cold).s = cold := rfl
    have hinitA : (PS.init s cold).a = s.asg := rfl
    rw [hinit] at z1 z3 z4 z5 z6 z7; rw [hinitA] at a1 a2 a3 a4
    have c1 : cold.size = s.size := by rw [← hcold]
    have c3 : cold.flags = s.flags := by rw [← hcold]
    have c4 : cold.queue = s.queue := by rw [← hcold]
    have c6 : cold.scores = s.scores := by rw [← hcold]
    rw [c3] at z3; rw [c4] at z4 z5; rw [c6] at z6 z7
    refine ⟨by simp only at hfsz; rw [hfsz, z1, c1], by rw [ea, a1]; exact Nat.le_refl _, by rw [ea, a2]; exact Nat.le_refl _,
      by rw [ea, a3]; exact Nat.le_refl _, by rw [ea, a4]; exact Nat.le_refl _, by rw [ew, fw.1]; simp,
      by rw [hfrs.marks]; exact Nat.le_refl _, by rw [efl]; exact z3, by rw [eq1]; exact z4, by rw [eq1]; exact z5,
      by rw [esc]; exact z6, by rw [esc]; exact z7⟩
  case lv =>
    have hL := hctx.levelOK
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hfrs.frameUsed, hfrs.frameTrail]; exact hL.usz,
      hL.uin.congr hfrs.frameUsed hfrs.levels, ?_⟩
    · intro l hl; rw [hfrs.level]; exact hlvlT l hl
    · intro p' l hp
      rw [hpush]
      rw [hext1] at hp
      by_cases hpl : p' < s.trailL.length
      · rw [List.getElem?_append_left hpl] at hp
        have hl0 : s.IsTrue l := hctx.core.trailTrue l (List.mem_of_getElem? hp)
        rw [(hpersist l hl0).2]; exact hL.pushLe p' l hp
      · have hmem : l ∈ s1.trailL := by rw [hext1]; exact List.mem_of_getElem? hp
        have hl1 := hc1.trailTrue l hmem
        rw [hL.pushLevel_cur (by have := hL.propLe; omega)]
        exact hlvlT l hl1
    · unfold framesL; rw [hfrs.frameTrail]; exact hL.sorted
    · unfold framesL; rw [hfrs.frameTrail, hfrs.level]; exact hL.len
    · unfold framesL; rw [hfrs.frameTrail, hfrs.propagate]; exact hL.framesLe
    · rw [hfrs.propagate, hext1]; have := hL.propLe; simp; omega
    · unfold framesL; rw [hfrs.frameTrail]; exact hL.strict
    · intro f hf; unfold framesL at hf; rw [hfrs.frameTrail] at hf
      rw [hext1]; have := hL.framesLt f hf; simp; omega
    · rw [hfrs.frameTrail]; exact hL.frames0
    · rw [hfrs.frameDecision, hfrs.frameTrail]; exact hL.fsz
    · exact DecOK.congr (t := s1) (s := V s st) (by rw [ea]; rfl) hfrs.frameTrail hfrs.frameDecision hfrs.level
        hJ.2.2.2.2.1
    · exact TPos.congr (t := s1) (s := V s st) (by rw [ea]; rfl) hJ.2.2.2.2.2
  case ws =>
    have hwsa := hW.wsa
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a b => by
      rw [hent, hent, hW.binc, hW.binc]; exact hctx.ws.binCnt a b, fun l hl => by
      rw [hent]; exact hW.high hctx.ws (validLit_lt (validLit_not hctx.valid)) l
        (by rw [hfrs.vars] at hl; exact hl)⟩
    · intro l; show WordsOK (s1.watches[l.toNat]!).data.toList; rw [ew]; exact (fw.2 l).2
    · intro l b r hm
      rw [hent] at hm
      obtain ⟨h1, h2⟩ := hwsa.refOK l b r hm
      unfold refsL lit0 lit1 clauseL; rw [ear]
      exact ⟨h1, h2⟩
    · intro r hl
      have hl' : r ∈ st.arena.chain 0 st.arena.sizeWards ∧ st.arena.garbage r = false := by
        unfold LiveRef refsL at hl; rw [ear] at hl; exact hl
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hwsa.live r hl'.1 hl'.2
      unfold lit0 lit1 clauseL ValidLit
      rw [ear, hent, hent, hfrs.vars]
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · intro a b hab
      have hab' : WEntry.bin b ∈ WL s (NOT lit) st [] a := by rw [← hent]; exact hab
      obtain ⟨h1, h2, h3, h4⟩ := hwsa.bin a b hab'
      unfold ValidLit; rw [hfrs.vars]
      exact ⟨by show WEntry.bin a ∈ s1.entries b; rw [hent]; exact h1, h2, h3, h4⟩
    · rw [ed]; simp [U32Vec.clear, U32Vec.size_shrink]
    · rw [ew, fw.1, hfrs.vars]; exact hctx.ws.watchesSize
    · rw [hfrs.vars]; exact hctx.ws.varsBound
  case perm =>
    intro r hl
    rw [eCl]; exact hA.perm r hl.1
  case w0 =>
    intro r hl
    rw [ear]; exact hA.word0 r hl.1
  case rs => exact reasonOK_transfer ea eLive eCl hbinsV hJ.1
  case roots => exact rootImplied_transfer ea hJ.2.1
  case rsz =>
    have := hJ.2.2.1; unfold ReasonSizes at *; rw [ea, hfrs.vars, eTr]; exact this
  case binImp => exact hJ.2.2.2.1.congr (by rw [ea]; rfl)
  case refs => unfold refsL; rw [ear]; exact hA.chain
  case invC =>
    intro c hc
    rw [hsv.invSAt]
    exact hR.inv c ((hDB c).mp hc)
  case unfl =>
    intro h0
    rw [ea]
    exact hU (by intro e; apply h0; rw [← hlv', e]; rfl)


theorem PropOutB.dbrel {Φ : (Nat → Bool) → Prop} {s0 : Solver} {i : Nat} {lit : Lit} {s1 : Solver}
    {res : Option CRef} (h : PropOutB Φ s0 i lit s1 res) : DBRel s0 s1 :=
  ⟨h.live, h.perm, h.word0, h.bins, h.persist, h.refs⟩

/-- Without unflushed units every trail literal is above the root level. -/
theorem trail_lvl_pos {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (hu : s.asg.unflushed = 0)
    {l : Lit} (hl : l ∈ s.trailL) : s.lvl l ≠ 0 := by
  have hc := (ufCount_iff s).mp hs.rsizes.ufc
  rw [hu] at hc
  have h0 : s.trailL.countP (fun l => s.lvl l == 0) = 0 := hc
  rw [List.countP_eq_zero] at h0
  intro e; exact h0 l hl (by simp [e])

theorem propLitB_step {Φ : (Nat → Bool) → Prop} {s : Solver} {i : Nat} (hs : SInv Φ s)
    (hi : i < s.asg.trail.size) (hinv : ∀ c, s.InDB c → s.InvSAt 0 c) :
    PropOutB Φ s 0 (s.asg.trail.get! i) (s.propagateLiteral none true (s.asg.trail.get! i)).1
      (s.propagateLiteral none true (s.asg.trail.get! i)).2 ∧
    SInv Φ (s.propagateLiteral none true (s.asg.trail.get! i)).1 := by
  have hat := trailL_getElem? s i hi
  have htt := hs.core.trailTrue _ (List.mem_of_getElem? hat)
  have hctx : CtxS s 0 (s.asg.trail.get! i) :=
    ⟨hs.core, hs.levelOK, hs.ws, hs.layout, hinv, hs.rsizes.valid htt, htt, Nat.zero_le _⟩
  have po := propagateLiteralB_spec (Φ := Φ) hctx ⟨hs.reasons, hs.roots, hs.db, hs.rsizes, hs.binImp, hs.levelOK.dec, hs.levelOK.tpos⟩
  exact ⟨po, po.core, po.levelOK, po.ws, po.layout, po.reasons, po.roots, po.rsizes,
    po.dbrel.dbImplied hs.db, po.binImp⟩

/-! ### Propagating a literal does not read or write the propagation pointer -/

theorem markFixedLiteral_setProp (s : Solver) (P : Nat) (l : Lit) :
    ({ s with propagate := P } : Solver).markFixedLiteral l = { s.markFixedLiteral l with propagate := P } := by
  unfold markFixedLiteral deactivateVariable
  dsimp only [setVarFlag]
  by_cases h : s.scores.contains (IDX l) = true
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false, Bool.false_eq_true]; rfl

theorem assign_setProp (s : Solver) (P : Nat) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32) :
    ({ s with propagate := P } : Solver).assign probing k bb x rr = { s.assign probing k bb x rr with propagate := P } := by
  rw [assign_eq_withAssign, assign_eq_withAssign]
  by_cases h : (k == 0) = true
  · rw [ite_eq_left h, ite_eq_left h, markFixedLiteral_setProp]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- The watch-loop result with the propagation pointer of its solver set to `P`. -/
def PropResult.withProp (r : PropResult) (P : Nat) : PropResult := { r with s := { r.s with propagate := P } }

theorem ite_setProp (c : Prop) [Decidable c] (s : Solver) (P : Nat) (l : Lit) :
    (if c then ({ s with propagate := P } : Solver).markFixedLiteral l else { s with propagate := P }) =
      { (if c then s.markFixedLiteral l else s) with propagate := P } := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h, markFixedLiteral_setProp]
  · rw [ite_eq_right h, ite_eq_right h]

theorem propLoop_setProp (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32)
    (notLit : Lit) (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec)
    (s : Solver) (ticks : UInt64) (res : Option CRef) (P : Nat) :
    (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).withProp P =
      propLoop ignore beyond probing jump level notLit ws p q a arena delayed { s with propagate := P } ticks res := by
  rw [propLoop.eq_def ignore beyond probing jump level notLit ws p q a arena delayed { s with propagate := P } ticks res,
    propLoop.eq_def ignore beyond probing jump level notLit ws p q a arena delayed s ticks res]
  simp only [apply_dite (fun r => PropResult.withProp r P), apply_ite (fun r => PropResult.withProp r P)]
  repeat' (apply dite_congr rfl <;> intro)
  all_goals first
    | rfl
    | exact propLoop_setProp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | (rw [ite_setProp _ s P]; exact propLoop_setProp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
termination_by ws.size - p
decreasing_by all_goals (simp only [WVec.size_set!]; omega)

theorem propagateLiteral_eqG (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    s.propagateLiteral ig b lit =
      propFinish ((s.watches.set! (NOT lit).toNat WVec.empty)) (NOT lit)
        (propLoop ig b s.probing (s.options.jumpreasons != 0 && s.classification.bigbig)
          (s.asg.aLevel.get! (IDX lit).toNat) (NOT lit) (s.watches[(NOT lit).toNat]!) 0 0 s.asg
          s.arena s.delayed { s with asg := {}, arena := {}, delayed := .empty, watches := #[] }
          (1 + cacheLines (UInt64.ofNat (s.watches[(NOT lit).toNat]!).size)) none) := rfl

theorem propagateLiteral_setProp (s : Solver) (P : Nat) (ig : Option Ref) (b : Bool) (lit : Lit) :
    ({ s with propagate := P } : Solver).propagateLiteral ig b lit =
      ({ (s.propagateLiteral ig b lit).1 with propagate := P }, (s.propagateLiteral ig b lit).2) := by
  rw [propagateLiteral_eqG, propagateLiteral_eqG]
  show propFinish ((s.watches.set! (NOT lit).toNat WVec.empty)) (NOT lit)
        (propLoop ig b s.probing (s.options.jumpreasons != 0 && s.classification.bigbig)
          (s.asg.aLevel.get! (IDX lit).toNat) (NOT lit) (s.watches[(NOT lit).toNat]!) 0 0 s.asg
          s.arena s.delayed { ({ s with asg := {}, arena := {}, delayed := .empty, watches := #[] } : Solver) with propagate := P }
          (1 + cacheLines (UInt64.ofNat (s.watches[(NOT lit).toNat]!).size)) none) = _
  rw [← propLoop_setProp]
  generalize propLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = r
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := r
  rfl

theorem propagateLiteral_propagate (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    (s.propagateLiteral ig b lit).1.propagate = s.propagate :=
  congrArg (fun x : Solver × Option CRef => x.1.propagate) (propagateLiteral_setProp s s.propagate ig b lit)

theorem Frame.unprop {r s : Solver} {X Y : Nat} (h : Frame { r with propagate := X } { s with propagate := Y })
    (hp : r.propagate = s.propagate) : Frame r s :=
  ⟨h.vars, h.level, h.frameTrail, hp, h.importLit, h.options, h.inconsistent, h.clause, h.watching, h.probing,
    h.importBits, h.overflowed, h.outOfResources, h.notPorted, h.marks, h.lastLearned, h.exportMap,
    h.frameDecision, h.analyzed, h.extend, h.extended, h.eliminated, h.etrail, h.frameUsed, h.levels,
    h.shrinkable⟩

theorem DBRel.unprop {r s : Solver} {X Y : Nat} (h : DBRel { s with propagate := X } { r with propagate := Y }) :
    DBRel s r :=
  ⟨h.live, h.perm, h.word0, h.bins, h.persist, h.refs⟩

theorem DBRel.setProp (s : Solver) (X : Nat) : DBRel s { s with propagate := X } :=
  ⟨fun _ => Iff.rfl, fun _ _ => List.Perm.refl _, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ h => ⟨h, rfl⟩, rfl⟩

theorem PropFalseAt.mono {s : Solver} {Q P : Nat} {w : Lit} {k : Nat} (h : s.PropFalseAt Q w k) (hq : Q ≤ P) :
    s.PropFalseAt P w k :=
  ⟨h.1, h.2.imp (fun ⟨p, h1, h2, h3⟩ => ⟨p, h1, by omega, h3⟩) id⟩

/-- The watch invariant is antitone in the pointer. -/
theorem InvSAt.anti {s : Solver} {P Q : Nat} {c : List Lit} (h : s.InvSAt P c) (hq : Q ≤ P) : s.InvSAt Q c :=
  ⟨fun w0 w1 rest hc k0 k1 h0 h1 => h.1 w0 w1 rest hc k0 k1 (h0.mono hq) (h1.mono hq),
    fun w0 w1 rest hc k hk hl => h.2.1 w0 w1 rest hc k (hk.mono hq) hl,
    fun w0 w1 x rest hc k hk hl => h.2.2 w0 w1 x rest hc k (hk.mono hq) hl⟩

/-- `propagate_literals_beyond_conflicts` keeps the invariants of the state with the propagation
  pointer moved to the end of the trail, and the watch invariant at pointer `0` (for the root-level
  literals only). Moving the pointer is needed after a decision taken while the pointer is not at
  the end of the trail (on the `notPorted` path, after a conflict in
  `kissat_backtrack_propagate_and_flush_trail`). -/
theorem propagateBeyondLoop_spec {Φ : (Nat → Bool) → Prop} {K : Solver → Prop} (hb : BeyondHooks K)
    (s : Solver) (hs : K s) (i : Nat) :
    SInv Φ { s with propagate := s.trailL.length } → (∀ c, s.InDB c → s.InvSAt 0 c) → i ≤ s.trailL.length →
    SInv Φ { (propagateBeyondLoop hb s hs i).1 with
      propagate := (propagateBeyondLoop hb s hs i).1.trailL.length } ∧
    Frame (propagateBeyondLoop hb s hs i).1 s ∧
    BitsShrink (propagateBeyondLoop hb s hs i).1.asg s.asg ∧ DBRel s (propagateBeyondLoop hb s hs i).1 ∧
    (∀ c, (propagateBeyondLoop hb s hs i).1.InDB c → (propagateBeyondLoop hb s hs i).1.InvSAt 0 c) ∧
    (s.asg.unflushed = 0 → (propagateBeyondLoop hb s hs i).1.asg.unflushed = 0) ∧
    i ≤ (propagateBeyondLoop hb s hs i).2 ∧
    (propagateBeyondLoop hb s hs i).2 = (propagateBeyondLoop hb s hs i).1.trailL.length ∧
    ActStep s (propagateBeyondLoop hb s hs i).1 ∧ SzMono (propagateBeyondLoop hb s hs i).1 s := by
  fun_induction propagateBeyondLoop hb s hs i with
  | case1 s hs i hi lit ih =>
    intro hS hinv hil
    obtain ⟨po, hs'⟩ := propLitB_step (s := { s with propagate := s.trailL.length }) hS hi hinv
    have po' : PropOutB Φ { s with propagate := s.trailL.length } 0 lit
        (({ s with propagate := s.trailL.length } : Solver).propagateLiteral none true lit).1
        (({ s with propagate := s.trailL.length } : Solver).propagateLiteral none true lit).2 := po
    have hs'' : SInv Φ (({ s with propagate := s.trailL.length } : Solver).propagateLiteral none true lit).1 := hs'
    rw [propagateLiteral_setProp] at po' hs''
    obtain ⟨ext, hext⟩ := po'.trail
    have hext' : (s.propagateLiteral none true lit).1.trailL = s.trailL ++ ext := hext
    have hp := propagateLiteral_propagate s none true lit
    have hSr : SInv Φ { (s.propagateLiteral none true lit).1 with
        propagate := (s.propagateLiteral none true lit).1.trailL.length } :=
      hs''.setProp (by show s.trailL.length ≤ _; rw [hext']; simp) (Nat.le_refl _)
    have hlen : s.asg.trail.size = s.trailL.length := (length_trailL s).symm
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ih hSr (fun c hc => po'.invC c hc)
      (by rw [hext']; simp; omega)
    have hdb : DBRel s (s.propagateLiteral none true lit).1 := DBRel.unprop po'.dbrel
    have hfr : Frame (s.propagateLiteral none true lit).1 s := Frame.unprop po'.frame hp
    have hact : ActStep s (s.propagateLiteral none true lit).1 :=
      (ActStep.of_key (s := s) (t := { s with propagate := s.trailL.length }) rfl).trans_db
        (po'.actR.key_right (c := (s.propagateLiteral none true lit).1) rfl) (DBRel.setProp s _) rfl
    refine ⟨h1, h2.trans hfr, (show BitsShrink (s.propagateLiteral none true lit).1.asg s.asg from po'.bits).trans h3, hdb.trans h4, h5,
      fun hu => h6 ?_, by omega, h8, hact.trans_db h9 hdb hfr.vars,
      h10.trans (show SzMono (s.propagateLiteral none true lit).1 s from sz_cast po'.sz)⟩
    have hlit : s.lvl lit ≠ 0 := trail_lvl_pos (s := { s with propagate := s.trailL.length }) hS hu
      (List.mem_of_getElem? (trailL_getElem? s i hi))
    exact (po'.unfl hlit).trans hu
  | case2 s hs i hi =>
    intro hS hinv hil
    refine ⟨hS, Frame.refl _, BitsShrink.refl _, DBRel.refl _, hinv, id, Nat.le_refl _, ?_, ActStep.refl _,
      SzMono.refl _⟩
    have := length_trailL s
    simp only at hi ⊢
    omega

end Solver
end LeanKissat
