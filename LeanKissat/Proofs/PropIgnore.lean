import LeanKissat.Proofs.Warmup
import LeanKissat.Proofs.PropOW

/-!
# Propagation ignoring a clause (`kissat_probing_propagate` with a candidate)

Vivification propagates with its candidate clause ignored: when the candidate would become a
unit or a conflict, its watch is kept and nothing happens. `PS.stepI` is the specification step
with an ignored clause; it is `PS.step` or keeps the entry (`stepI_cases`).

As for propagation beyond conflicts (`PropBeyond`), the full watch invariant is only kept for the
root-level literals (pointer `0`). For a clause other than the ignored one an ignoring step is a
plain step (`stepI_eq_step_of`), so such a clause keeps the one-watch form of the watch invariant
(`OWC`, `PropOW`): a false propagated watch has a true literal of the clause of level at most its
push level (`run_owI`, `PPOut.ow`).
-/

namespace LeanKissat
namespace Solver
open Arena

namespace PS

/-- `step` with the large clause `ig` ignored when it would propagate or conflict. -/
def stepI (ig : Option Ref) (probing jump : Bool) (level : UInt32) (notLit : Lit) (st : PS) :
    WEntry → PS
  | .bin blocking => step probing jump level notLit st (.bin blocking)
  | .large blocking ref =>
    let v := st.a.values.get! blocking.toNat
    if vTrue v then { st with out := st.out ++ [.large blocking ref] }
    else if st.arena.garbage ref then st
    else
    let arena := st.arena
    let other := arena.lit ref 0 ^^^ arena.lit ref 1 ^^^ notLit
    let otherValue := st.a.values.get! other.toNat
    if vTrue otherValue then { st with out := st.out ++ [.large other ref] }
    else
    let size := (arena.size ref).toNat
    let searched := (arena.searched ref).toNat
    let r := Solver.findReplacement arena st.a.values ref searched size
    let r := if r < size then r else
      let r' := Solver.findReplacement arena st.a.values ref 2 searched
      if r' < searched then r' else size
    if r < size then
      let replacement := arena.lit ref r
      { st with
        arena := arena.replaceArena ref r other notLit,
        delayed := st.delayed ++ [(replacement, other, ref)] }
    else if ig == some ref then { st with out := st.out ++ [.large blocking ref] }
    else if otherValue != 0 then
      { st with out := st.out ++ [.large blocking ref], res := some (.large ref) }
    else
      let alevel := Solver.asgAssignmentLevel arena st.a.aLevel other ref 0 size 0
      let s := if alevel == 0 then st.s.markFixedLiteral other else st.s
      { st with out := st.out ++ [.large blocking ref], s := s,
                a := st.a.assign probing alevel false other ref }

/-- `run` with `stepI`. -/
def runI (ig : Option Ref) (probing jump : Bool) (level : UInt32) (notLit : Lit) : PS → List WEntry → PS
  | st, [] => st
  | st, e :: es =>
    if st.res.isSome then { st with out := st.out ++ e :: es }
    else runI ig probing jump level notLit (stepI ig probing jump level notLit st e) es

theorem runI_of_res {ig : Option Ref} {probing jump : Bool} {level : UInt32} {notLit : Lit} (st : PS)
    (h : st.res.isSome) (es : List WEntry) :
    runI ig probing jump level notLit st es = { st with out := st.out ++ es } := by
  cases es with
  | nil => simp [runI]
  | cons e es => simp [runI, h]

theorem runI_cons_none {ig : Option Ref} {probing jump : Bool} {level : UInt32} {notLit : Lit} (st : PS)
    (h : st.res = none) (e : WEntry) (es : List WEntry) :
    runI ig probing jump level notLit st (e :: es) = runI ig probing jump level notLit (stepI ig probing jump level notLit st e) es := by
  simp [runI, h]

/-- An ignoring step is a plain step (which conflicts on the ignored clause only if it had
  conflicted before) or keeps the entry. -/
theorem stepI_cases (ig : Option Ref) (probing jump : Bool) (lv : UInt32) (notLit : Lit) (st : PS)
    (e : WEntry) :
    (stepI ig probing jump lv notLit st e = step probing jump lv notLit st e ∧
      (∀ r, ig = some r → (step probing jump lv notLit st e).res = some (.large r) → st.res = some (.large r)) ∧
      ∀ b r, ig = some r → e = .large b r → (step probing jump lv notLit st e).a = st.a) ∨
    stepI ig probing jump lv notLit st e = { st with out := st.out ++ [e] } := by
  cases e with
  | bin b =>
    left
    refine ⟨rfl, fun r _ h => ?_, fun _ _ _ e => by cases e⟩
    unfold step at h; simp only at h
    split at h
    · exact h
    split at h
    · simp at h
    · exact h
  | large b ref =>
    unfold stepI step
    simp only
    by_cases h1 : vTrue (st.a.values.get! b.toNat) = true
    · rw [ite_eq_left h1, ite_eq_left h1]; exact Or.inl ⟨rfl, fun _ _ h => h, fun _ _ _ _ => rfl⟩
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : st.arena.garbage ref = true
    · rw [ite_eq_left h2, ite_eq_left h2]; exact Or.inl ⟨rfl, fun _ _ h => h, fun _ _ _ _ => rfl⟩
    rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : vTrue (st.a.values.get! (st.arena.lit ref 0 ^^^ st.arena.lit ref 1 ^^^ notLit).toNat) = true
    · rw [ite_eq_left h3, ite_eq_left h3]; exact Or.inl ⟨rfl, fun _ _ h => h, fun _ _ _ _ => rfl⟩
    rw [ite_eq_right h3, ite_eq_right h3]
    generalize (if findReplacement st.arena st.a.values ref (st.arena.searched ref).toNat
        (st.arena.size ref).toNat < (st.arena.size ref).toNat then
        findReplacement st.arena st.a.values ref (st.arena.searched ref).toNat (st.arena.size ref).toNat
      else if findReplacement st.arena st.a.values ref 2 (st.arena.searched ref).toNat <
        (st.arena.searched ref).toNat then findReplacement st.arena st.a.values ref 2 (st.arena.searched ref).toNat
      else (st.arena.size ref).toNat) = R
    by_cases hR : R < (st.arena.size ref).toNat
    · rw [ite_eq_left hR, ite_eq_left hR]; exact Or.inl ⟨rfl, fun _ _ h => h, fun _ _ _ _ => rfl⟩
    rw [ite_eq_right hR, ite_eq_right hR]
    by_cases hig : (ig == some ref) = true
    · rw [ite_eq_left hig]; exact Or.inr rfl
    rw [ite_eq_right hig]
    refine Or.inl ⟨rfl, fun r hr h => ?_, fun b' r hr e => ?_⟩
    · split at h
      · simp only [Option.some.injEq, CRef.large.injEq] at h
        subst hr; subst h; simp at hig
      · exact h
    · simp only [WEntry.large.injEq] at e
      obtain ⟨_, rfl⟩ := e
      subst hr; simp at hig

/-- A step on an entry that is not of the ignored clause is a plain step. -/
theorem stepI_eq_step_of (ig : Option Ref) (probing jump : Bool) (lv : UInt32) (notLit : Lit) (st : PS)
    (e : WEntry) (h : ∀ b x, e = .large b x → ig ≠ some x) :
    stepI ig probing jump lv notLit st e = step probing jump lv notLit st e := by
  cases e with
  | bin b => rfl
  | large b x =>
    have hf : (ig == some x) = false := by simpa using h b x rfl
    unfold stepI step
    simp only [hf, Bool.false_eq_true, ↓reduceIte]

end PS

/-! ### The propagation loop with an ignored clause -/

theorem propLoopI_spec (ig : Option Ref) (probing jump : Bool) (level : UInt32) (notLit : Lit) (W0 : List UInt32)
    (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (dl : U32Vec) (s : Solver) (ticks : UInt64)
    (res : Option CRef) :
    ∀ (out : List WEntry) (dlist : List (Lit × Lit × Ref)),
    LoopRel W0 ws p q out → dl.view = flatDelayed dlist →
    Corr (propLoop ig false probing jump level notLit ws p q a arena dl s ticks res)
      (PS.runI ig probing jump level notLit ⟨out, a, arena, dlist, s, res⟩ (parseWatches (W0.drop p))) := by
  fun_induction propLoop ig false probing jump level notLit ws p q a arena dl s ticks res
  case case1 ws p q a arena dl s ticks res hp hres =>
    intro out dlist hrel hdl
    have hs : res.isSome := by simpa using hres
    rw [PS.runI_of_res _ (by simpa using hs)]
    refine ⟨rfl, rfl, rfl, rfl, hdl, ?_⟩
    simp only
    rw [copyRest_spec ws p q hrel.qp, hrel.take, hrel.drop, encode_append,
      encode_parse _ hrel.ok]
  case case12 ws p q a arena dl s ticks res hp =>
    intro out dlist hrel hdl
    have hpw : W0.length ≤ p := by have := hrel.size_eq; omega
    rw [List.drop_eq_nil_of_le hpw]
    simp only [parseWatches, PS.runI]
    refine ⟨rfl, rfl, rfl, rfl, hdl, ?_⟩
    simp only
    rw [copyRest_spec ws p q hrel.qp, hrel.take, hrel.drop, List.drop_eq_nil_of_le hpw,
      List.append_nil]
  case case2 ws p q a arena dl s ticks res hp hres head blocking bv hb ws' hv ih =>
    intro out dlist hrel hdl
    have hres' : res = none := by simpa using hres
    rw [hrel.parse_bin hp hb, PS.runI_cons_none _ hres']
    have hstep : PS.stepI ig probing jump level notLit ⟨out, a, arena, dlist, s, res⟩ (.bin (watchLit ws[p])) =
        ⟨out ++ [.bin (watchLit ws[p])], a, arena, dlist, s, res⟩ := by
      simp only [PS.stepI, PS.step]; rw [ite_eq_left hv]
    rw [hstep]
    exact ih _ _ (hrel.bin hp hb) hdl
  case case3 ws p q a arena dl s ticks res hp hres head blocking bv hb ws' hv hf s' ih =>
    intro out dlist hrel hdl
    have hres' : res = none := by simpa using hres
    rw [hrel.parse_bin hp hb, PS.runI_cons_none _ hres']
    have hstep : PS.stepI ig probing jump level notLit ⟨out, a, arena, dlist, s, res⟩ (.bin (watchLit ws[p])) =
        ⟨out ++ [.bin (watchLit ws[p])], a, arena, dlist, s', some .binConflict⟩ := by
      simp only [PS.stepI, PS.step]; rw [ite_eq_right hv, ite_eq_left hf]
    rw [hstep]
    exact ih _ _ (hrel.bin hp hb) hdl
  case case4 ws p q a arena dl s ticks res hp hres head blocking bv hb ws' hv hf oidx reason s' a' ih =>
    intro out dlist hrel hdl
    have hres' : res = none := by simpa using hres
    rw [hrel.parse_bin hp hb, PS.runI_cons_none _ hres']
    have hstep : PS.stepI ig probing jump level notLit ⟨out, a, arena, dlist, s, res⟩ (.bin (watchLit ws[p])) =
        ⟨out ++ [.bin (watchLit ws[p])], a', arena, dlist, s', res⟩ := by
      simp only [PS.stepI, PS.step]; rw [ite_eq_right hv, ite_eq_right hf]; rfl
    rw [hstep]
    exact ih _ _ (hrel.bin hp hb) hdl
  case case5 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ih =>
    intro out dlist hrel hdl
    have hres' : res = none := by simpa using hres
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runI_cons_none _ hres']
    have hstep : PS.stepI ig probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out ++ [.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))], a, arena, dlist, s, res⟩ := by
      simp only [PS.stepI]; rw [ite_eq_left hv]
    rw [hstep]
    exact ih _ _ (hrel.large_same hp hb') hdl
  case case6 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg ih =>
    intro out dlist hrel hdl
    have hres' : res = none := by simpa using hres
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runI_cons_none _ hres']
    have hstep : PS.stepI ig probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out, a, arena, dlist, s, res⟩ := by
      simp only [PS.stepI]; rw [ite_eq_right hv, ite_eq_left hg]
    rw [hstep]
    have : q' - 2 = q := by simp [q']
    rw [this] at ih
    exact ih _ _ (hrel.large_drop hp hb') hdl
  case case7 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov ws'' ih =>
    intro out dlist hrel hdl
    have hres' : res = none := by simpa using hres
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runI_cons_none _ hres']
    have hstep : PS.stepI ig probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out ++ [.large other (watchRef (ws.get! (p + 1)))], a, arena, dlist, s, res⟩ := by
      simp only [PS.stepI]; rw [ite_eq_right hv, ite_eq_right hg, ite_eq_left hov]
    rw [hstep]
    have : q' - 2 = q := by simp [q']
    simp only [ws'', this] at ih
    exact ih _ _ (hrel.large_keep hp hb' other) hdl
  case case8 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov size searched r0 r hr replacement arena' dl' ih =>
    intro out dlist hrel hdl
    have hres' : res = none := by simpa using hres
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runI_cons_none _ hres']
    have hstep : PS.stepI ig probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out, a, arena', dlist ++ [(replacement, other, ref)], s, res⟩ := by
      simp only [PS.stepI]; rw [ite_eq_right hv, ite_eq_right hg, ite_eq_right hov]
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
    intro out dlist hrel hdl
    have hres' : res = none := by simpa using hres
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runI_cons_none _ hres']
    have hstep : PS.stepI ig probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out ++ [.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))], a, arena, dlist, s, res⟩ := by
      simp only [PS.stepI]; rw [ite_eq_right hv, ite_eq_right hg, ite_eq_right hov]
      have hr' := hr; simp only [r, r0, size, searched, ref, tail, dite_eq_ite] at hr'
      rw [ite_eq_right hr', ite_eq_left hig]
    rw [hstep]
    exact ih _ _ (hrel.large_same hp hb') hdl
  case case10 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov size searched r0 r hr hig hov0 ih =>
    intro out dlist hrel hdl
    have hres' : res = none := by simpa using hres
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runI_cons_none _ hres']
    have hstep : PS.stepI ig probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out ++ [.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))], a, arena, dlist, s,
          some (.large ref)⟩ := by
      simp only [PS.stepI]; rw [ite_eq_right hv, ite_eq_right hg, ite_eq_right hov]
      have hr' := hr; simp only [r, r0, size, searched, ref, tail, dite_eq_ite] at hr'
      rw [ite_eq_right hr', ite_eq_right hig, ite_eq_left hov0]
    rw [hstep]
    exact ih _ _ (hrel.large_same hp hb') hdl
  case case11 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov size searched r0 r hr hig hov0 alevel s' a' ih =>
    intro out dlist hrel hdl
    have hres' : res = none := by simpa using hres
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨_, _, _, _, hparse, _, _⟩ := hrel.large_common hp hb'
    rw [hparse, PS.runI_cons_none _ hres']
    have hstep : PS.stepI ig probing jump level notLit ⟨out, a, arena, dlist, s, res⟩
        (.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))) =
        ⟨out ++ [.large (watchLit ws[p]) (watchRef (ws.get! (p + 1)))], a', arena, dlist, s', res⟩ := by
      simp only [PS.stepI]; rw [ite_eq_right hv, ite_eq_right hg, ite_eq_right hov]
      have hr' := hr; simp only [r, r0, size, searched, ref, tail, dite_eq_ite] at hr'
      rw [ite_eq_right hr', ite_eq_right hig, ite_eq_right hov0]; rfl
    rw [hstep]
    exact ih _ _ (hrel.large_same hp hb') hdl

/-! ### Frame facts of the ignoring run -/

namespace PS

theorem stepI_frame (ig : Option Ref) (probing jump : Bool) (lv : UInt32) (notLit : Lit) (st : PS) (e : WEntry) :
    Frame (stepI ig probing jump lv notLit st e).s st.s := by
  rcases stepI_cases ig probing jump lv notLit st e with ⟨h, _⟩ | h <;> rw [h]
  · exact step_frame _ _ _ _ _ _
  · exact Frame.refl _

theorem stepI_bits (ig : Option Ref) (probing jump : Bool) (lv : UInt32) (notLit : Lit) (st : PS) (e : WEntry) :
    BitsShrink (stepI ig probing jump lv notLit st e).a st.a := by
  rcases stepI_cases ig probing jump lv notLit st e with ⟨h, _⟩ | h <;> rw [h]
  · exact step_bits _ _ _ _ _ _
  · exact BitsShrink.refl _

theorem stepI_active (ig : Option Ref) (probing jump : Bool) (lv : UInt32) (notLit : Lit) (st : PS) (e : WEntry)
    (n : Nat) (hsz : 2 * n ≤ st.a.values.size) (h : ActOK st.s.flags st.a.values n) :
    ActOK (stepI ig probing jump lv notLit st e).s.flags (stepI ig probing jump lv notLit st e).a.values n ∧
    (stepI ig probing jump lv notLit st e).a.values.size = st.a.values.size := by
  rcases stepI_cases ig probing jump lv notLit st e with ⟨he, _⟩ | he <;> rw [he]
  · exact step_active _ _ _ _ _ _ n hsz h
  · exact ⟨h, rfl⟩

theorem stepI_sz (ig : Option Ref) (probing jump : Bool) (lv : UInt32) (notLit : Lit) (st : PS) (e : WEntry) :
    PSz (stepI ig probing jump lv notLit st e).s st.s ∧ ASz (stepI ig probing jump lv notLit st e).a st.a := by
  rcases stepI_cases ig probing jump lv notLit st e with ⟨he, _⟩ | he <;> rw [he]
  · exact step_sz _ _ _ _ _ _
  · exact ⟨PSz.refl _, ASz.refl _⟩

theorem runI_frame (ig : Option Ref) (probing jump : Bool) (lv : UInt32) (notLit : Lit) :
    ∀ (es : List WEntry) (st : PS), Frame (runI ig probing jump lv notLit st es).s st.s := by
  intro es
  induction es with
  | nil => intro st; exact Frame.refl _
  | cons e es ih =>
    intro st; unfold runI; split
    · exact Frame.refl _
    · exact (ih _).trans (stepI_frame _ _ _ _ _ _ _)

theorem runI_bits (ig : Option Ref) (probing jump : Bool) (lv : UInt32) (notLit : Lit) :
    ∀ (es : List WEntry) (st : PS), BitsShrink (runI ig probing jump lv notLit st es).a st.a := by
  intro es
  induction es with
  | nil => intro st; exact BitsShrink.refl _
  | cons e es ih =>
    intro st; unfold runI; split
    · exact BitsShrink.refl _
    · exact (stepI_bits _ _ _ _ _ _ _).trans (ih _)

theorem runI_active (ig : Option Ref) (probing jump : Bool) (lv : UInt32) (notLit : Lit) (n : Nat) :
    ∀ (es : List WEntry) (st : PS), 2 * n ≤ st.a.values.size → ActOK st.s.flags st.a.values n →
      ActOK (runI ig probing jump lv notLit st es).s.flags (runI ig probing jump lv notLit st es).a.values n ∧
      (runI ig probing jump lv notLit st es).a.values.size = st.a.values.size := by
  intro es
  induction es with
  | nil => intro st _ h; exact ⟨h, rfl⟩
  | cons e es ih =>
    intro st hsz h
    unfold runI; split
    · exact ⟨h, rfl⟩
    · obtain ⟨h1, h2⟩ := stepI_active ig probing jump lv notLit st e n hsz h
      obtain ⟨g1, g2⟩ := ih _ (by rw [h2]; exact hsz) h1
      exact ⟨g1, g2.trans h2⟩

theorem runI_sz (ig : Option Ref) (probing jump : Bool) (lv : UInt32) (notLit : Lit) :
    ∀ (es : List WEntry) (st : PS), PSz (runI ig probing jump lv notLit st es).s st.s ∧
      ASz (runI ig probing jump lv notLit st es).a st.a := by
  intro es; induction es with
  | nil => intro st; exact ⟨PSz.refl _, ASz.refl _⟩
  | cons e es ih =>
    intro st; unfold runI; split
    · exact ⟨PSz.refl _, ASz.refl _⟩
    · obtain ⟨h1, h2⟩ := ih (stepI ig probing jump lv notLit st e)
      obtain ⟨g1, g2⟩ := stepI_sz ig probing jump lv notLit st e
      exact ⟨h1.trans g1, h2.trans g2⟩

end PS

/-- Keep entry `e` (no visit condition is needed beyond conflicts). -/
theorem RunInv.keepB {s0 : Solver} {i : Nat} {n : Lit} {st : PS} {d : List WEntry}
    (h : RunInv s0 i n st d true) (e : WEntry) (st' : PS) (ha : st'.a = st.a) (har : st'.arena = st.arena) :
    RunInv s0 i n st' (d ++ [e]) true := by
  have hV : V s0 st' = V s0 st := by simp [V, ha, har]
  refine ⟨?_, ?_, ?_, ?_, har ▸ h.arena, ?_, fun hb => absurd hb (by simp), ?_, ?_,
    fun hb => absurd hb (by simp)⟩ <;> (try rw [hV])
  · exact h.core
  · exact h.trail
  · exact h.extLevel
  · exact h.persist
  · exact h.inv
  · intro r hr' hn; rw [har]
    exact h.untouched r hr' (fun b hb => hn b (List.mem_append_left _ hb))
  · exact h.frames

/-! ### Binary reasons derived from binary clauses -/

/-- The clause `[x, y]` follows from the binary clauses `B` (as a semantic consequence). -/
def BinDer (B : Lit → Lit → Prop) (x y : Lit) : Prop :=
  ∀ τ : Lit → Bool, (∀ z, τ (NOT z) = !τ z) → (∀ a b, B a b → τ a = true ∨ τ b = true) →
    τ x = true ∨ τ y = true

theorem BinDer.of_bin {B : Lit → Lit → Prop} {x y : Lit} (h : B x y) : BinDer B x y :=
  fun _ _ hB => hB x y h

theorem BinDer.resolve {B : Lit → Lit → Prop} {x o r : Lit} (h1 : BinDer B x o) (h2 : BinDer B (NOT o) r) :
    BinDer B x r := by
  intro τ hn hB
  rcases h1 τ hn hB with h | h
  · exact Or.inl h
  · rcases h2 τ hn hB with h' | h'
    · rw [hn, h] at h'; simp at h'
    · exact Or.inr h'

theorem BinDer.mono {B B' : Lit → Lit → Prop} (hm : ∀ a b, B a b → B' a b) {x y : Lit} (h : BinDer B x y) :
    BinDer B' x y := fun τ hn hB => h τ hn (fun a b hab => hB a b (hm a b hab))

/-- Binary reasons of a state follow from the binary clauses `B`. -/
def BinRsnOK (s : Solver) (B : Lit → Lit → Prop) : Prop :=
  ∀ l, s.IsTrue l → 0 < s.lvl l → s.binOf l = true → BinDer B l (s.reasonOf l)

/-- The literals assigned by a round from `s0` (propagating a literal of level `L`): of level at
  least `L`, with a derived binary reason or a large reason. -/
structure NewInv (s0 : Solver) (L : Nat) (ig : Option Ref) (st : PS) : Prop where
  new : ∀ l, (V s0 st).IsTrue l → ¬ s0.IsTrue l → L ≤ (V s0 st).lvl l ∧
    (((V s0 st).binOf l = true ∧ BinDer s0.BinWatched l ((V s0 st).reasonOf l)) ∨
     ((V s0 st).binOf l = false ∧ (V s0 st).reasonOf l ∈ s0.refsL ∧ ∀ x, ig = some x → (V s0 st).reasonOf l ≠ x))
  old : ∀ l, s0.IsTrue l → (V s0 st).binOf l = s0.binOf l ∧ (V s0 st).reasonOf l = s0.reasonOf l

theorem NewInv.congr {s0 : Solver} {L : Nat} {ig : Option Ref} {st st' : PS} (h : NewInv s0 L ig st)
    (ha : st'.a = st.a) : NewInv s0 L ig st' := by
  have e : ∀ x, (V s0 st').IsTrue x = (V s0 st).IsTrue x := fun x => by simp [V, IsTrue, ha]
  have e2 : (V s0 st').lvl = (V s0 st).lvl := by funext x; simp [V, lvl, ha]
  have e3 : (V s0 st').binOf = (V s0 st).binOf := by funext x; simp [V, binOf, isBinaryReason, abit, abits, ha]
  have e4 : (V s0 st').reasonOf = (V s0 st).reasonOf := by funext x; simp [V, reasonOf, reasonIdx, ha]
  refine ⟨fun l hl hn => ?_, fun l hl => ?_⟩
  · rw [e] at hl; rw [e2, e3, e4]; exact h.new l hl hn
  · rw [e3, e4]; exact h.old l hl

theorem BinRsnOK.congrV {s0 : Solver} {st st' : PS} (h : BinRsnOK (V s0 st) s0.BinWatched) (ha : st'.a = st.a) :
    BinRsnOK (V s0 st') s0.BinWatched := by
  have hv : V s0 st' = { V s0 st with arena := st'.arena } := by simp [V, ha]
  rw [hv]; exact h

theorem newInv_init (s0 : Solver) (L : Nat) (ig : Option Ref) (cold : Solver) : NewInv s0 L ig (PS.init s0 cold) :=
  ⟨fun _ hl hn => absurd hl hn, fun _ _ => ⟨rfl, rfl⟩⟩

theorem newInv_assign {s0 : Solver} {L : Nat} {ig : Option Ref} {st : PS} (hN : NewInv s0 L ig st)
    (hB : BinRsnOK (V s0 st) s0.BinWatched) (hc : (V s0 st).Core) (hrs : (V s0 st).ReasonSizes)
    (hpers : ∀ l, s0.IsTrue l → (V s0 st).IsTrue l)
    {probing : Bool} {k : UInt32} {bb : Bool} {x : Lit} {rr : UInt32}
    (hx : (V s0 st).ValidLit x) (hun : ¬ (V s0 st).IsTrue x ∧ ¬ (V s0 st).IsFalse x) (hk : k ≠ 0)
    (hL : L ≤ k.toNat)
    (hnew : (bb = true ∧ BinDer s0.BinWatched x rr) ∨ (bb = false ∧ rr ∈ s0.refsL ∧ ∀ y, ig = some y → rr ≠ y))
    (st' : PS) (ha : st'.a = st.a.assign probing k bb x rr) (har : st'.arena = st.arena) :
    NewInv s0 L ig st' ∧ BinRsnOK (V s0 st') s0.BinWatched := by
  have hV : V s0 st' = (V s0 st).withAssign probing k bb x rr := by simp [V, withAssign, ha, har]
  suffices (∀ l, (V s0 st').IsTrue l → ¬ s0.IsTrue l → L ≤ (V s0 st').lvl l ∧
    (((V s0 st').binOf l = true ∧ BinDer s0.BinWatched l ((V s0 st').reasonOf l)) ∨
     ((V s0 st').binOf l = false ∧ (V s0 st').reasonOf l ∈ s0.refsL ∧
       ∀ y, ig = some y → (V s0 st').reasonOf l ≠ y))) ∧
    (∀ l, s0.IsTrue l → (V s0 st').binOf l = s0.binOf l ∧ (V s0 st').reasonOf l = s0.reasonOf l) ∧
    BinRsnOK (V s0 st') s0.BinWatched from ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  rw [hV]
  obtain ⟨hN, hNo⟩ := hN
  generalize V s0 st = W at hN hNo hB hc hrs hpers hx hun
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
  have hnx : ¬ s0.IsTrue x := fun h => hun.1 (hpers x h)
  refine ⟨fun l hl hn0 => ?_, fun l hl => ?_, fun l hl hlv hb => ?_⟩
  · by_cases e : l = x
    · subst e
      rw [hlvx, assign_binOf_self hrs hx hk, assign_reasonOf_self hrs hx hk]
      exact ⟨hL, hnew⟩
    · obtain ⟨hl', hidx⟩ := hold l hl e
      rw [hlvl l hidx, assign_binOf_ne l hidx, assign_reasonOf_ne l hidx]
      exact hN l hl' hn0
  · have hl' := hpers l hl
    have hidx : IDX l ≠ IDX x := by
      intro e
      rcases (IDX_eq_iff l x).mp e with e | e
      · subst e; exact hun.1 hl'
      · subst e; have := (hc.valCons (NOT x)).1.mp hl'; rw [NOT_NOT] at this; exact hun.2 this
    rw [assign_binOf_ne l hidx, assign_reasonOf_ne l hidx]
    exact hNo l hl
  · by_cases e : l = x
    · subst e
      rw [assign_binOf_self hrs hx hk] at hb
      rw [assign_reasonOf_self hrs hx hk]
      rcases hnew with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · rw [h] at hb; simp at hb
    · obtain ⟨hl', hidx⟩ := hold l hl e
      rw [hlvl l hidx] at hlv
      rw [assign_binOf_ne l hidx] at hb
      rw [assign_reasonOf_ne l hidx]
      exact hB l hl' hlv hb

/-- A propagation step above the root level keeps `NewInv` and the derived binary reasons. -/
theorem new_step {Φ : (Nat → Bool) → Prop} {s0 : Solver} {bey : Bool} {i : Nat} {lit : Lit} {st : PS}
    {done rest : List WEntry} {e : WEntry} (H : StepHyp s0 i lit st done rest e bey) (hj : JustInv Φ s0 st)
    (probing jump : Bool) {lv : UInt32} (hlv : lv.toNat = s0.lvl lit) (h0 : lv ≠ 0)
    {ig : Option Ref} (hN : NewInv s0 lv.toNat ig st) (hB : BinRsnOK (V s0 st) s0.BinWatched)
    (hE : ∀ b r, e = .large b r → ∀ y, ig = some y → r ≠ y) :
    NewInv s0 lv.toNat ig (PS.step probing jump lv (NOT lit) st e) ∧
    BinRsnOK (V s0 (PS.step probing jump lv (NOT lit) st e)) s0.BinWatched := by
  have hc := H.run.core
  have hrs := hj.2.2.1
  have hpers : ∀ l, s0.IsTrue l → (V s0 st).IsTrue l := fun l h => (H.run.persist l h).1
  have hk0 : lv.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.mp (by simpa using e))
  obtain ⟨hlitT, hlitL⟩ := H.run.persist lit H.ctx.litTrue
  cases e with
  | bin b =>
    have hbw : s0.BinWatched (NOT lit) b := H.mem
    obtain ⟨hbw', _, hvb, _⟩ := H.ctx.ws.bin _ _ hbw
    unfold PS.step; simp only
    split
    · exact ⟨hN.congr rfl, hB.congrV rfl⟩
    split
    · exact ⟨hN.congr rfl, hB.congrV rfl⟩
    rename_i h1 h2
    have hun : ¬ (V s0 st).IsTrue b ∧ ¬ (V s0 st).IsFalse b :=
      ⟨fun h => h1 ((isTrue_iff_vTrue _ _).mp h), fun h => h2 ((isFalse_iff_vFalse _ _).mp h)⟩
    have hd0 : BinDer s0.BinWatched b (NOT lit) := BinDer.of_bin hbw'
    refine newInv_assign hN hB hc hrs hpers hvb hun h0 (Nat.le_refl _) (Or.inl ⟨rfl, ?_⟩) _ rfl rfl
    split
    · rename_i hj'
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hj'
      have hbl : (V s0 st).binOf lit = true := by
        unfold binOf isBinaryReason abit abits
        show (st.a.aBits.get! (IDX lit).toNat &&& ABits.binary != 0) = true
        rw [← IDX_NOT lit]; simpa using hj'.2
      have hpos : 0 < (V s0 st).lvl lit := by rw [hlitL, ← hlv]; omega
      have hr := hB lit hlitT hpos hbl
      have e : st.a.aReason.get! (IDX (NOT lit)).toNat = (V s0 st).reasonOf lit := by
        unfold reasonOf reasonIdx; rw [IDX_NOT]; rfl
      rw [e]
      exact hd0.resolve (by rw [NOT_NOT]; exact hr)
    · exact hd0
  | large b r =>
    unfold PS.step; simp only
    by_cases hbt : vTrue (st.a.values.get! b.toNat) = true
    · rw [ite_eq_left hbt]; exact ⟨hN.congr rfl, hB.congrV rfl⟩
    rw [ite_eq_right hbt]
    have hr0 := (H.ctx.ws.refOK _ _ _ H.mem).1
    have hgeq : st.arena.garbage r = s0.arena.garbage r := by
      unfold garbage flag; rw [H.run.arena.word0 r hr0]
    by_cases hg : st.arena.garbage r = true
    · rw [ite_eq_left hg]; exact ⟨hN.congr rfl, hB.congrV rfl⟩
    rw [ite_eq_right hg]
    have F := H.largeFacts (by rw [← hgeq]; simpa using hg)
    by_cases hot : vTrue (st.a.values.get! (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit).toNat) = true
    · rw [ite_eq_left hot]; exact ⟨hN.congr rfl, hB.congrV rfl⟩
    rw [ite_eq_right hot]
    generalize (if findReplacement st.arena st.a.values r (st.arena.searched r).toNat
        (st.arena.size r).toNat < (st.arena.size r).toNat then
        findReplacement st.arena st.a.values r (st.arena.searched r).toNat (st.arena.size r).toNat
      else if findReplacement st.arena st.a.values r 2 (st.arena.searched r).toNat <
        (st.arena.searched r).toNat then findReplacement st.arena st.a.values r 2 (st.arena.searched r).toNat
      else (st.arena.size r).toNat) = R
    by_cases hR : R < (st.arena.size r).toNat
    · rw [ite_eq_left hR]; exact ⟨hN.congr rfl, hB.congrV rfl⟩
    rw [ite_eq_right hR]
    split
    · exact ⟨hN.congr rfl, hB.congrV rfl⟩
    rename_i h1
    generalize hother : st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit = other at hot h1 ⊢
    have hw := F.watch
    rw [hother] at hw
    have hne := F.ne01
    have hsz := F.size3
    have hmem : other ∈ st.arena.litsL r := by
      rcases hw with ⟨_, h⟩ | ⟨_, h⟩
      · rw [← h]; exact lit_mem_litsL _ _ _ (by omega)
      · rw [← h]; exact lit_mem_litsL _ _ _ (by omega)
    have hv0 : st.a.values.get! other.toNat = 0 := by simpa using h1
    have hun : ¬ (V s0 st).IsTrue other ∧ ¬ (V s0 st).IsFalse other := by
      constructor
      · intro h; have : st.a.values.get! other.toNat = VAL_TRUE := h; rw [hv0] at this; simp [VAL_TRUE] at this
      · intro h; have : st.a.values.get! other.toNat = VAL_FALSE := h; rw [hv0] at this; simp [VAL_FALSE] at this
    have hlvN : (st.a.aLevel.get! (IDX (NOT lit)).toNat).toNat = lv.toNat := by
      have e2 := hc.lvlVar lit
      unfold lvl at hlitL e2
      show ((V s0 st).asg.aLevel.get! (IDX (NOT lit)).toNat).toNat = _
      rw [e2, hlitL, hlv]; rfl
    obtain ⟨_, hle⟩ := le_asgAssignmentLevel st.arena st.a.aLevel other r 0 (st.arena.size r).toNat 0
    have hL : lv.toNat ≤ (asgAssignmentLevel st.arena st.a.aLevel other r 0 (st.arena.size r).toNat 0).toNat := by
      rcases hw with ⟨h0', h1'⟩ | ⟨h1', h0'⟩
      · have := hle 0 (Nat.le_refl _) (by omega) (by rw [← h1']; exact hne)
        rw [h0'] at this
        have := UInt32.le_iff_toNat_le.mp this
        rw [hlvN] at this; exact this
      · have := hle 1 (by omega) (by omega) (by rw [← h0']; exact Ne.symm hne)
        rw [h1'] at this
        have := UInt32.le_iff_toNat_le.mp this
        rw [hlvN] at this; exact this
    have hk : asgAssignmentLevel st.arena st.a.aLevel other r 0 (st.arena.size r).toNat 0 ≠ 0 := by
      intro e; rw [e] at hL; simp at hL; omega
    exact newInv_assign hN hB hc hrs hpers (F.valid other hmem) hun hk hL (Or.inr ⟨rfl, hr0, hE b r rfl⟩) _ rfl rfl

/-! ### Conflicts -/

theorem step_conflictOK {s0 : Solver} {bey : Bool} {i : Nat} {lit : Lit} {st : PS} {done rest : List WEntry}
    {e : WEntry} (H : StepHyp s0 i lit st done rest e bey) (probing jump : Bool) (lv : UInt32)
    (hres : st.res = none) (c : CRef) (hc : (PS.step probing jump lv (NOT lit) st e).res = some c) :
    ConflictOK (V s0 (PS.step probing jump lv (NOT lit) st e)) (PS.step probing jump lv (NOT lit) st e).s c := by
  cases e with
  | bin b =>
    have hbw : s0.BinWatched (NOT lit) b := H.mem
    unfold PS.step at hc ⊢; simp only at hc ⊢
    by_cases h1 : vTrue (st.a.values.get! b.toNat) = true
    · rw [ite_eq_left h1] at hc; simp [hres] at hc
    rw [ite_eq_right h1] at hc ⊢
    by_cases h2 : vFalse (st.a.values.get! b.toNat) = true
    · rw [ite_eq_left h2] at hc ⊢
      simp only [Option.some.injEq] at hc; subst hc
      exact ⟨hbw, H.notLitFalse, (isFalse_iff_vFalse _ _).mpr h2⟩
    · rw [ite_eq_right h2] at hc; simp [hres] at hc
  | large b r =>
    unfold PS.step at hc ⊢; simp only at hc ⊢
    by_cases hbt : vTrue (st.a.values.get! b.toNat) = true
    · rw [ite_eq_left hbt] at hc; simp [hres] at hc
    rw [ite_eq_right hbt] at hc ⊢
    have hr0 := (H.ctx.ws.refOK _ _ _ H.mem).1
    have hgeq : st.arena.garbage r = s0.arena.garbage r := by
      unfold garbage flag; rw [H.run.arena.word0 r hr0]
    by_cases hg : st.arena.garbage r = true
    · rw [ite_eq_left hg] at hc; simp [hres] at hc
    rw [ite_eq_right hg] at hc ⊢
    have F := H.largeFacts (by rw [← hgeq]; simpa using hg)
    by_cases hot : vTrue (st.a.values.get! (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit).toNat) = true
    · rw [ite_eq_left hot] at hc; simp [hres] at hc
    rw [ite_eq_right hot] at hc ⊢
    have SS := search_spec st.arena st.a.values r _ _ F.searched2 F.searchedLt
    simp only at SS
    generalize (if findReplacement st.arena st.a.values r (st.arena.searched r).toNat
        (st.arena.size r).toNat < (st.arena.size r).toNat then
        findReplacement st.arena st.a.values r (st.arena.searched r).toNat (st.arena.size r).toNat
      else if findReplacement st.arena st.a.values r 2 (st.arena.searched r).toNat <
        (st.arena.searched r).toNat then findReplacement st.arena st.a.values r 2 (st.arena.searched r).toNat
      else (st.arena.size r).toNat) = R at SS hc ⊢
    by_cases hR : R < (st.arena.size r).toNat
    · rw [ite_eq_left hR] at hc; simp [hres] at hc
    rw [ite_eq_right hR] at hc ⊢
    have hall := SS.2 hR
    by_cases h1 : (st.a.values.get! (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit).toNat != 0) = true
    · rw [ite_eq_left h1] at hc ⊢
      simp only [Option.some.injEq] at hc; subst hc
      refine ⟨(H.run.arena.liveRef r).mpr F.live0, ?_⟩
      intro x hx
      have hx' : x ∈ st.arena.litsL r := hx
      unfold litsL at hx'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx'
      have hk := List.mem_range.mp hk
      by_cases e : st.arena.lit r k = st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit
      · rw [e]; exact value_false_of H.run.core h1 hot
      · exact F.false_except H hall k hk e
    · rw [ite_eq_right h1] at hc; simp [hres] at hc

/-- A conflict found by an ignoring run: a database clause other than the ignored one, with all
  literals false. -/
def ConfI (s0 : Solver) (ig : Option Ref) (st : PS) : Prop :=
  ∀ c, st.res = some c → ConflictOK (V s0 st) st.s c ∧ ∀ r, ig = some r → c ≠ .large r

/-! ### The ignoring run -/

theorem run_allI {Φ : (Nat → Bool) → Prop} {s0 : Solver} {i : Nat} {lit : Lit}
    (hctx : CtxS s0 i lit) (hjc : JCtx Φ s0) (ig : Option Ref) (probing jump : Bool)
    {lv : UInt32} (hlv : lv.toNat = s0.lvl lit) (h0 : lv ≠ 0) :
    ∀ (es : List WEntry) (st : PS) (done : List WEntry), RunInv s0 i (NOT lit) st done true →
    WSInv s0 (NOT lit) st es → JustInv Φ s0 st → NewInv s0 lv.toNat ig st → BinRsnOK (V s0 st) s0.BinWatched →
    ConfI s0 ig st → s0.entries (NOT lit) = done ++ es →
    RunInv s0 i (NOT lit) (PS.runI ig probing jump lv (NOT lit) st es) (done ++ es) true ∧
    WSInv s0 (NOT lit) (PS.runI ig probing jump lv (NOT lit) st es) [] ∧
    JustInv Φ s0 (PS.runI ig probing jump lv (NOT lit) st es) ∧
    (PS.runI ig probing jump lv (NOT lit) st es).a.unflushed = st.a.unflushed ∧
    NewInv s0 lv.toNat ig (PS.runI ig probing jump lv (NOT lit) st es) ∧
    BinRsnOK (V s0 (PS.runI ig probing jump lv (NOT lit) st es)) s0.BinWatched ∧
    ConfI s0 ig (PS.runI ig probing jump lv (NOT lit) st es) := by
  have hlv' : lv.toNat ≤ s0.level.toNat := by
    rw [hlv]; exact hctx.levelOK.trueLe lit hctx.litTrue
  intro es
  induction es with
  | nil => intro st done h hw hj hN hB hC _; simpa [PS.runI] using ⟨h, hw, hj, hN, hB, hC⟩
  | cons e es ih =>
    intro st done h hw hj hN hB hC hsplit
    by_cases hres : st.res.isSome
    · rw [PS.runI_of_res st hres]
      exact ⟨h.extend_conflict hres _ _ rfl rfl rfl rfl, hw.flush, hj.same rfl rfl, rfl, hN.congr rfl,
        hB.congrV rfl, fun c hc => hC c hc⟩
    · have hres' : st.res = none := by simpa using hres
      rw [PS.runI_cons_none st hres']
      have H : StepHyp s0 i lit st done es e true := ⟨hctx, h, fun h => absurd h (by simp), hsplit⟩
      rcases PS.stepI_cases ig probing jump lv (NOT lit) st e with ⟨he, hig, hia⟩ | he
      · rw [he]
        have hstep : RunInv s0 i (NOT lit) (PS.step probing jump lv (NOT lit) st e) (done ++ [e]) true := by
          cases e with
          | bin b => exact step_bin H probing jump hlv'
          | large b r => exact step_large H probing jump lv
        have hNB : NewInv s0 lv.toNat ig (PS.step probing jump lv (NOT lit) st e) ∧
            BinRsnOK (V s0 (PS.step probing jump lv (NOT lit) st e)) s0.BinWatched := by
          cases e with
          | bin b => exact new_step H hj probing jump hlv h0 hN hB (fun _ _ e => by cases e)
          | large b r =>
            by_cases hy : ig = some r
            · have ha := hia b r hy rfl
              exact ⟨hN.congr ha, hB.congrV ha⟩
            · refine new_step H hj probing jump hlv h0 hN hB (fun b' r' e y hy' => ?_)
              simp only [WEntry.large.injEq] at e
              obtain ⟨_, rfl⟩ := e
              intro hr; subst hr; exact hy hy'
        obtain ⟨n1, n2⟩ := hNB
        have hC' : ConfI s0 ig (PS.step probing jump lv (NOT lit) st e) := by
          intro c hc
          refine ⟨step_conflictOK H probing jump lv hres' c hc, fun r hr e' => ?_⟩
          subst e'
          have := hig r hr hc; rw [hres'] at this; simp at this
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih _ _ hstep (ws_step H hw probing jump lv)
          (just_step H hj hjc probing jump hlv) n1 n2 hC' (by rw [hsplit]; simp)
        refine ⟨by simpa using a1, a2, a3, a4.trans (step_unflushed H probing jump hlv h0), a5, a6, a7⟩
      · rw [he]
        have hC' : ConfI s0 ig { st with out := st.out ++ [e] } := by
          intro c hc; simp [hres'] at hc
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih { st with out := st.out ++ [e] } _ (h.keepB e _ rfl rfl) (hw.move { st with out := st.out ++ [e] } rfl rfl rfl)
          (hj.same rfl rfl) (hN.congr rfl) (hB.congrV rfl) hC' (by rw [hsplit]; simp)
        exact ⟨by simpa using a1, a2, a3, a4, a5, a6, a7⟩

theorem run_actI {s0 : Solver} {i : Nat} {lit : Lit} (hctx : CtxS s0 i lit) (hG : DBAct s0) (ig : Option Ref)
    (probing jump : Bool) {lv : UInt32} (hlv : lv.toNat = s0.lvl lit) :
    ∀ (es : List WEntry) (st : PS) (done : List WEntry), RunInv s0 i (NOT lit) st done true →
    s0.entries (NOT lit) = done ++ es → ActRun s0 st →
    ActRun s0 (PS.runI ig probing jump lv (NOT lit) st es) := by
  have hlv' : lv.toNat ≤ s0.level.toNat := by
    rw [hlv]; exact hctx.levelOK.trueLe lit hctx.litTrue
  intro es
  induction es with
  | nil => intro st done _ _ hA; exact hA
  | cons e es ih =>
    intro st done h hsplit hA
    by_cases hres : st.res.isSome
    · rw [PS.runI_of_res st hres]; exact hA
    · have hres' : st.res = none := by simpa using hres
      rw [PS.runI_cons_none st hres']
      have H : StepHyp s0 i lit st done es e true := ⟨hctx, h, fun h => absurd h (by simp), hsplit⟩
      rcases PS.stepI_cases ig probing jump lv (NOT lit) st e with ⟨he, _⟩ | he
      · rw [he]
        have hstep : RunInv s0 i (NOT lit) (PS.step probing jump lv (NOT lit) st e) (done ++ [e]) true := by
          cases e with
          | bin b => exact step_bin H probing jump hlv'
          | large b r => exact step_large H probing jump lv
        exact ih _ _ hstep (by rw [hsplit]; simp) (act_step H hA hG probing jump lv)
      · rw [he]
        exact ih { st with out := st.out ++ [e] } _ (h.keepB e _ rfl rfl) (by rw [hsplit]; simp) hA

/-- The one-watch invariant of a clause other than the ignored one through an ignoring run. -/
theorem run_owI {s0 : Solver} {j : Nat} {lit : Lit} (hctx : CtxS s0 j lit) (ig : Option Ref)
    (probing jump : Bool) {lv : UInt32} (hlv : lv.toNat ≤ s0.level.toNat) {i : Nat}
    (hi : i ≤ s0.trailL.length) {r : Ref} (hr : r ∈ s0.refsL) (hig : ∀ x, ig = some x → r ≠ x) :
    ∀ (es : List WEntry) (st : PS) (done : List WEntry), RunInv s0 j (NOT lit) st done true →
    RunOW s0 i (NOT lit) r st done → s0.entries (NOT lit) = done ++ es →
    RunOW s0 i (NOT lit) r (PS.runI ig probing jump lv (NOT lit) st es) (done ++ es) := by
  intro es
  induction es with
  | nil => intro st done _ O _; simpa [PS.runI] using O
  | cons e es ih =>
    intro st done h O hsplit
    by_cases hres : st.res.isSome
    · rw [PS.runI_of_res st hres]
      exact O.extend hres _ _ rfl rfl rfl
    · have hres' : st.res = none := by simpa using hres
      rw [PS.runI_cons_none st hres']
      have H : StepHyp s0 j lit st done es e true := ⟨hctx, h, fun h => absurd h (by simp), hsplit⟩
      have hstep : RunInv s0 j (NOT lit) (PS.step probing jump lv (NOT lit) st e) (done ++ [e]) true := by
        cases e with
        | bin b => exact step_bin H probing jump hlv
        | large b x => exact step_large H probing jump lv
      have ostep : RunOW s0 i (NOT lit) r (PS.step probing jump lv (NOT lit) st e) (done ++ [e]) := by
        cases e with
        | bin b => exact ow_step_bin H O hi probing jump lv
        | large b x => exact ow_step_large H O hr hi probing jump lv
      have hsplit' : s0.entries (NOT lit) = (done ++ [e]) ++ es := by rw [hsplit]; simp
      by_cases hx : ∃ b x, e = .large b x ∧ ig = some x
      · obtain ⟨b, x, rfl, hx⟩ := hx
        rcases PS.stepI_cases ig probing jump lv (NOT lit) st (.large b x) with ⟨he, _⟩ | he
        · rw [he]; simpa using ih _ _ hstep ostep hsplit'
        · rw [he]
          have := ih { st with out := st.out ++ [.large b x] } _ (h.keepB _ _ rfl rfl)
            (O.keep _ _ rfl rfl id (fun b' e' _ => by
              simp only [WEntry.large.injEq] at e'; exact absurd e'.2.symm (hig x hx))) hsplit'
          simpa using this
      · rw [PS.stepI_eq_step_of ig probing jump lv (NOT lit) st e (fun b x he hx' => hx ⟨b, x, he, hx'⟩)]
        simpa using ih _ _ hstep ostep hsplit'

/-! ### Propagating one literal -/

theorem propagateLiteralI_eq (s : Solver) (ig : Option Ref) (lit : Lit) :
    s.propagateLiteral ig false lit =
      propFinish ((s.watches.set! (NOT lit).toNat WVec.empty)) (NOT lit)
        (propLoop ig false s.probing (s.options.jumpreasons != 0 && s.classification.bigbig)
          (s.asg.aLevel.get! (IDX lit).toNat) (NOT lit) (s.watches[(NOT lit).toNat]!) 0 0 s.asg
          s.arena s.delayed { s with asg := {}, arena := {}, delayed := .empty, watches := #[] }
          (1 + cacheLines (UInt64.ofNat (s.watches[(NOT lit).toNat]!).size)) none) := rfl

/-- The outcome of propagating one literal beyond conflicts. -/
structure PropOutI (Φ : (Nat → Bool) → Prop) (s0 : Solver) (i : Nat) (lit : Lit) (ig : Option Ref) (s1 : Solver)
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
  unfl : s1.asg.unflushed = s0.asg.unflushed
  actR : ActStep s0 s1
  conflict : ∀ c, res = some c → ConflictOK s1 s1 c ∧ ∀ r, ig = some r → c ≠ .large r
  newLits : ∀ l, s1.IsTrue l → ¬ s0.IsTrue l → s0.lvl lit ≤ s1.lvl l ∧
    ((s1.binOf l = true ∧ BinDer s0.BinWatched l (s1.reasonOf l)) ∨
      (s1.binOf l = false ∧ s1.reasonOf l ∈ s0.refsL ∧ ∀ y, ig = some y → s1.reasonOf l ≠ y))
  binOK : BinRsnOK s1 s0.BinWatched
  oldLits : ∀ l, s0.IsTrue l → s1.binOf l = s0.binOf l ∧ s1.reasonOf l = s0.reasonOf l
  /-- the one-watch property of a live clause other than the ignored one, at the position `q` of
    the literal on the current level, and after it without conflict -/
  ow : ∀ q r, s0.trailL[q]? = some lit → s0.pushLevel q = s0.level.toNat → s0.LiveRef r →
    (∀ x, ig = some x → r ≠ x) → s0.OWC q (s0.clauseL r) →
    s1.OWC q (s1.clauseL r) ∧ (res = none → s1.OWC (q + 1) (s1.clauseL r))
  sz : SzMono s1 s0

theorem propagateLiteralI_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {i : Nat} {lit : Lit}
    (hctx : CtxS s i lit) (hjc : JCtx Φ s) (ig : Option Ref) (hbo : BinRsnOK s s.BinWatched) (hl0 : s.lvl lit ≠ 0) :
    PropOutI Φ s i lit ig (s.propagateLiteral ig false lit).1 (s.propagateLiteral ig false lit).2 := by
  rw [propagateLiteralI_eq]
  generalize (s.options.jumpreasons != 0 && s.classification.bigbig) = jump
  generalize hcold : ({ s with asg := {}, arena := {}, delayed := .empty, watches := #[] } : Solver) = cold
  have hprob : cold.probing = s.probing := by rw [← hcold]
  generalize hlv : s.asg.aLevel.get! (IDX lit).toNat = lv
  have hlv' : lv.toNat = s.lvl lit := by rw [← hlv]; rfl
  have hlv0 : lv ≠ 0 := by intro e; apply hl0; rw [← hlv', e]; rfl
  -- the spec run
  have hrel : LoopRel (s.watches[(NOT lit).toNat]!).data.toList (s.watches[(NOT lit).toNat]!) 0 0 [] :=
    ⟨rfl, Nat.le_refl _, Nat.zero_le _, rfl, by simp only [List.drop_zero]; exact hctx.ws.words (NOT lit), by simp [encodeWatches]⟩
  have hdl0 : s.delayed.view = flatDelayed [] := by
    apply List.eq_nil_of_length_eq_zero; simp [hctx.ws.delayed]
  have hcorr := propLoopI_spec ig s.probing jump lv (NOT lit) _ _ 0 0 s.asg s.arena s.delayed cold
    (1 + cacheLines (UInt64.ofNat (s.watches[(NOT lit).toNat]!).size)) none [] [] hrel hdl0
  simp only [List.drop_zero] at hcorr
  have hentries : parseWatches (s.watches[(NOT lit).toNat]!).data.toList = s.entries (NOT lit) := rfl
  rw [hentries] at hcorr
  have hinit : (⟨[], s.asg, s.arena, [], cold, none⟩ : PS) = PS.init s cold := rfl
  rw [hinit] at hcorr
  obtain ⟨hR, hW, hJ, hU, hNw, hBo, hCf⟩ := run_allI hctx hjc ig s.probing jump hlv' hlv0 (s.entries (NOT lit))
    (PS.init s cold) [] (RunInv.init hctx cold true) (WSInv.init s hctx.ws (NOT lit) cold) (JustInv.init hjc cold)
    (newInv_init s _ ig cold) hbo (fun c hc => by simp [PS.init] at hc) rfl
  simp only [List.nil_append] at hR
  have hfr := PS.runI_frame ig s.probing jump lv (NOT lit) (s.entries (NOT lit)) (PS.init s cold)
  have hbits := PS.runI_bits ig s.probing jump lv (NOT lit) (s.entries (NOT lit)) (PS.init s cold)
  have hact := PS.runI_active ig s.probing jump lv (NOT lit)
  have hvs1 := (hact 0 (s.entries (NOT lit)) (PS.init s cold) (by omega) (fun v hv => absurd hv (by omega))).2
  have hact1 := fun n hn ha => (hact n (s.entries (NOT lit)) (PS.init s cold) hn ha).1
  have hactR : DBAct s → ActF s.flags s.asg s.vars.toNat → DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable →
      UnitsOK s → ActRun s (PS.runI ig s.probing jump lv (NOT lit) (PS.init s cold) (s.entries (NOT lit))) := by
    intro hG hA hD hU
    refine run_actI hctx hG ig s.probing jump hlv' (s.entries (NOT lit)) (PS.init s cold) []
      (RunInv.init hctx cold true) rfl ?_
    rw [← hcold]; exact ⟨hA, NSame.refl _ _ _, hD, rfl, hU.congr rfl rfl rfl rfl rfl rfl (fun _ => rfl)⟩
  have hOW : ∀ q r, s.trailL[q]? = some lit → s.LiveRef r → (∀ x, ig = some x → r ≠ x) →
      s.OWC q (s.clauseL r) →
      RunOW s q (NOT lit) r (PS.runI ig s.probing jump lv (NOT lit) (PS.init s cold) (s.entries (NOT lit)))
        (s.entries (NOT lit)) := by
    intro q r hq hl hig how
    have hlvle : lv.toNat ≤ s.level.toNat := by rw [hlv']; exact hctx.levelOK.trueLe lit hctx.litTrue
    have := run_owI hctx ig s.probing jump hlvle (i := q) (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hq).1)
      hl.1 hig (s.entries (NOT lit)) (PS.init s cold) [] (RunInv.init hctx cold true)
      (RunOW.init s q (NOT lit) r cold how) rfl
    simpa using this
  have hsz1 := PS.runI_sz ig s.probing jump lv (NOT lit) (s.entries (NOT lit)) (PS.init s cold)
  generalize PS.runI ig s.probing jump lv (NOT lit) (PS.init s cold) (s.entries (NOT lit)) = st
    at hcorr hR hW hJ hU hNw hBo hCf hfr hbits hvs1 hact1 hactR hOW hsz1
  have hfr' : Frame st.s s := by
    refine hfr.trans ?_
    rw [← hcold]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize propLoop ig false s.probing jump lv (NOT lit) (s.watches[(NOT lit).toNat]!) 0 0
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
        (UnitsOK.congr (s := { st.s with asg := st.a }) eun efr.importLit efr.importBits efr.exportMap efr.vars ea (fun _ => by rw [efl]) a4.2)⟩,
    ?conf, ?newL, ?bok, ?oldL, ?ow, ?sz⟩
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
      UsedIn.congr hfrs.frameUsed hfrs.levels hL.uin, ?_⟩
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
    rw [ea]; exact hU
  case conf =>
    intro c hc
    obtain ⟨this, hne⟩ := hCf c hc
    refine ⟨?_, hne⟩
    cases c with
    | binConflict =>
      obtain ⟨h1, h2, h3⟩ := this
      refine ⟨?_, ?_, ?_⟩ <;> simp only [ec0, ec1]
      · exact (hbins _ _).mpr h1
      · rw [eF]; exact h2
      · rw [eF]; exact h3
    | large r =>
      obtain ⟨h1, h2⟩ := this
      refine ⟨(eLive r).mpr h1, fun x hx => ?_⟩
      rw [eF]; rw [eCl] at hx; exact h2 x hx
  case newL =>
    have eB : s1.binOf = (V s st).binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, ea, V]
    have eR : s1.reasonOf = (V s st).reasonOf := by funext l; simp [reasonOf, reasonIdx, ea, V]
    intro l hl hn
    rw [eT] at hl; rw [eL, eB, eR, ← hlv']
    exact hNw.new l hl hn
  case oldL =>
    have eB : s1.binOf = (V s st).binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, ea, V]
    have eR : s1.reasonOf = (V s st).reasonOf := by funext l; simp [reasonOf, reasonIdx, ea, V]
    intro l hl
    rw [eB, eR]; exact hNw.old l hl
  case bok =>
    have eB : s1.binOf = (V s st).binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, ea, V]
    have eR : s1.reasonOf = (V s st).reasonOf := by funext l; simp [reasonOf, reasonIdx, ea, V]
    intro l hl hlv hb
    rw [eT] at hl; rw [eL] at hlv; rw [eB] at hb; rw [eR]
    exact hBo l hl hlv hb
  case ow =>
    intro q r hq hpl hl hig how
    have O := hOW q r hq hl hig how
    have ha1 : s1.asg = (V s st).asg := ea
    refine ⟨?_, fun hres => ?_⟩
    · rw [eCl]; exact owc_congr ha1 hfrs.frameTrail O.ow
    · rw [eCl]; exact owc_congr ha1 hfrs.frameTrail (O.next hctx hR hres hq hpl hl)


/-! ### The ignoring trail loop -/

theorem PropOutI.dbrel {Φ : (Nat → Bool) → Prop} {s0 : Solver} {i : Nat} {lit : Lit} {ig : Option Ref} {s1 : Solver}
    {res : Option CRef} (h : PropOutI Φ s0 i lit ig s1 res) : DBRel s0 s1 :=
  ⟨h.live, h.perm, h.word0, h.bins, h.persist, h.refs⟩

theorem propLitI_step {Φ : (Nat → Bool) → Prop} {s : Solver} {i : Nat} (hs : SInv Φ s)
    (hi : i < s.asg.trail.size) (hinv : ∀ c, s.InDB c → s.InvSAt 0 c) (ig : Option Ref)
    (hbo : BinRsnOK s s.BinWatched) (hl0 : s.lvl (s.asg.trail.get! i) ≠ 0) :
    PropOutI Φ s 0 (s.asg.trail.get! i) ig (s.propagateLiteral ig false (s.asg.trail.get! i)).1
      (s.propagateLiteral ig false (s.asg.trail.get! i)).2 ∧
    SInv Φ (s.propagateLiteral ig false (s.asg.trail.get! i)).1 := by
  have hat := trailL_getElem? s i hi
  have htt := hs.core.trailTrue _ (List.mem_of_getElem? hat)
  have hctx : CtxS s 0 (s.asg.trail.get! i) :=
    ⟨hs.core, hs.levelOK, hs.ws, hs.layout, hinv, hs.rsizes.valid htt, htt, Nat.zero_le _⟩
  have po := propagateLiteralI_spec (Φ := Φ) hctx ⟨hs.reasons, hs.roots, hs.db, hs.rsizes, hs.binImp, hs.levelOK.dec, hs.levelOK.tpos⟩ ig hbo hl0
  exact ⟨po, po.core, po.levelOK, po.ws, po.layout, po.reasons, po.roots, po.rsizes,
    po.dbrel.dbImplied hs.db, po.binImp⟩

/-- The outcome of the ignoring trail loop from position `i` of `s`. -/
structure TLOut (Φ : (Nat → Bool) → Prop) (s : Solver) (i : Nat) (ig : Option Ref) (t : Solver)
    (res : Option CRef) (j : Nat) : Prop where
  inv : SInv Φ t
  frame : Frame t s
  bits : BitsShrink t.asg s.asg
  db : DBRel s t
  r0 : ∀ c, t.InDB c → t.InvSAt 0 c
  unfl : t.asg.unflushed = 0
  ij : i ≤ j
  jle : j ≤ t.trailL.length
  done : res = none → j = t.trailL.length
  act : ActStep s t
  bok : BinRsnOK t t.BinWatched
  top : ∀ l ∈ t.trailL.drop i, t.lvl l = s.level.toNat
  newR : ∀ l, t.IsTrue l → ¬ s.IsTrue l → t.binOf l = true ∨ (t.binOf l = false ∧ t.reasonOf l ∈ s.refsL)
  newL : ∀ l, t.IsTrue l → ¬ s.IsTrue l → s.level.toNat ≤ t.lvl l
  newNR : ∀ l, t.IsTrue l → ¬ s.IsTrue l → t.binOf l = false → ∀ x, ig = some x → t.reasonOf l ≠ x
  conf : ∀ c, res = some c → ConflictOK t t c ∧ ∀ x, ig = some x → c ≠ .large x
  trail : ∃ ext, t.trailL = s.trailL ++ ext
  oldR : ∀ l, s.IsTrue l → t.binOf l = s.binOf l ∧ t.reasonOf l = s.reasonOf l
  /-- the one-watch property of a live clause other than the ignored one: at the end without
    conflict, at a position not before `i` otherwise -/
  ow : ∀ r, s.LiveRef r → (∀ x, ig = some x → r ≠ x) → s.propagate ≤ i → s.OWC i (s.clauseL r) →
    ∃ q, i ≤ q ∧ (res = none → q = j) ∧ t.OWC q (t.clauseL r)
  sz : SzMono t s

theorem mem_drop_of_getElem? {α : Type} {L : List α} {i : Nat} {x : α} (h : L[i]? = some x) : x ∈ L.drop i := by
  rw [List.mem_iff_getElem?]; exact ⟨0, by rw [List.getElem?_drop, Nat.add_zero]; exact h⟩

theorem mem_drop_of_succ {α : Type} {L : List α} {i : Nat} {x : α} (h : x ∈ L.drop (i + 1)) : x ∈ L.drop i := by
  rw [List.mem_iff_getElem?] at h ⊢
  obtain ⟨j, hj⟩ := h
  exact ⟨j + 1, by rw [List.getElem?_drop] at hj ⊢; rw [← hj]; congr 1; omega⟩

/-- Literals added to the trail above the root level were unassigned. -/
theorem ext_new {Φ : (Nat → Bool) → Prop} {s s' : Solver} {ext : List Lit} (hs' : SInv Φ s')
    (hc : s.Core) (hext : s'.trailL = s.trailL ++ ext) (hu' : s'.asg.unflushed = 0)
    (hpers : ∀ l, s.IsTrue l → s'.lvl l = s.lvl l) : ∀ l ∈ ext, ¬ s.IsTrue l := by
  intro l hl ht
  have hm : l ∈ s'.trailL := by rw [hext]; exact List.mem_append_right _ hl
  have h0 := trail_lvl_pos hs' hu' hm
  rw [hpers l ht] at h0
  rcases hc.trueOnTrail l ht with h | h
  · have hnd := hs'.rsizes.nodup
    rw [hext, List.map_append, List.nodup_append] at hnd
    exact hnd.2.2 _ (List.mem_map_of_mem h) _ (List.mem_map_of_mem hl) rfl
  · exact h0 h

theorem binOK_congr {s : Solver} {B B' : Lit → Lit → Prop} (h : BinRsnOK s B) (hb : ∀ a b, B a b ↔ B' a b) :
    BinRsnOK s B' := fun l h1 h2 h3 => (h l h1 h2 h3).mono (fun a b hab => (hb a b).mp hab)

theorem propagateTrailLoopI_spec {Φ : (Nat → Bool) → Prop} (bound : Nat) (ig : Option Ref) (s : Solver) (i : Nat) :
    SInv Φ s → bound = s.vars.toNat → (∀ c, s.InDB c → s.InvSAt 0 c) → s.asg.unflushed = 0 →
    BinRsnOK s s.BinWatched → i ≤ s.trailL.length → (∀ l ∈ s.trailL.drop i, s.lvl l = s.level.toNat) →
    TLOut Φ s i ig (propagateTrailLoopG bound ig s i).1 (propagateTrailLoopG bound ig s i).2.1
      (propagateTrailLoopG bound ig s i).2.2 := by
  fun_induction propagateTrailLoopG bound ig s i with
  | case1 s i hi lit s' res hpl hres =>
    intro hs hb hinv hu hbo hil htop
    show TLOut Φ s i ig s' res (i + 1)
    obtain ⟨po, hs'⟩ := propLitI_step hs hi.1 hinv ig hbo (by
      have := trail_lvl_pos hs hu (List.mem_of_getElem? (trailL_getElem? s i hi.1)); exact this)
    simp only [lit, hpl] at po hs'
    obtain ⟨ext, hext⟩ := po.trail
    have hu' : s'.asg.unflushed = 0 := by rw [po.unfl, hu]
    have hlit : s.lvl (s.asg.trail.get! i) = s.level.toNat :=
      htop _ (mem_drop_of_getElem? (trailL_getElem? s i hi.1))
    have hnew := ext_new hs' hs.core hext hu' (fun l h => (po.persist l h).2)
    refine ⟨hs', po.frame, po.bits, po.dbrel, po.invC, hu', Nat.le_succ _, ?_, fun h => by simp [h] at hres,
      po.actR, binOK_congr po.binOK (fun a b => (po.bins a b).symm), ?_, fun l h1 h2 => ?_,
      fun l h1 h2 => by have := (po.newLits l h1 h2).1; rw [hlit] at this; exact this,
      fun l h1 h2 hb x hx => by
        rcases (po.newLits l h1 h2).2 with ⟨h, _⟩ | h
        · rw [h] at hb; simp at hb
        · exact h.2.2 x hx, po.conflict,
      ⟨ext, hext⟩, po.oldLits, fun r hl hig hp how => ⟨i, Nat.le_refl _, fun h => by simp [h] at hres,
        (po.ow i r (trailL_getElem? s i hi.1) (hs.levelOK.pushLevel_cur hp) hl hig how).1⟩, po.sz⟩
    · rw [hext, List.length_append]; have := length_trailL s; omega
    · intro l hl
      rw [hext, List.drop_append_of_le_length (by have := length_trailL s; omega)] at hl
      rcases List.mem_append.mp hl with hl | hl
      · have ht := hs.core.trailTrue l (List.mem_of_mem_drop hl)
        rw [(po.persist l ht).2]; exact htop l hl
      · have h1 := (po.newLits l (hs'.core.trailTrue l (by rw [hext]; exact List.mem_append_right _ hl))
          (hnew l hl)).1
        have h2 := hs'.levelOK.trueLe l (hs'.core.trailTrue l (by rw [hext]; exact List.mem_append_right _ hl))
        rw [po.frame.level] at h2
        rw [hlit] at h1; omega
    · rcases (po.newLits l h1 h2).2 with ⟨h, _⟩ | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, h.2.1⟩
  | case2 s i hi lit s' res hpl hres ih =>
    intro hs hb hinv hu hbo hil htop
    obtain ⟨po, hs'⟩ := propLitI_step hs hi.1 hinv ig hbo (by
      have := trail_lvl_pos hs hu (List.mem_of_getElem? (trailL_getElem? s i hi.1)); exact this)
    simp only [lit, hpl] at po hs'
    obtain ⟨ext, hext⟩ := po.trail
    have hu' : s'.asg.unflushed = 0 := by rw [po.unfl, hu]
    have hlitm : s.trailL[i]? = some (s.asg.trail.get! i) := trailL_getElem? s i hi.1
    have hlit : s.lvl (s.asg.trail.get! i) = s.level.toNat := htop _ (mem_drop_of_getElem? hlitm)
    have hnew := ext_new hs' hs.core hext hu' (fun l h => (po.persist l h).2)
    have hlen : i < s.trailL.length := by have := length_trailL s; omega
    have hlv' : s'.level = s.level := po.frame.level
    have htop' : ∀ l ∈ s'.trailL.drop (i + 1), s'.lvl l = s'.level.toNat := by
      intro l hl
      rw [hlv']
      rw [hext, List.drop_append_of_le_length (by omega)] at hl
      rcases List.mem_append.mp hl with hl | hl
      · have ht := hs.core.trailTrue l (List.mem_of_mem_drop hl)
        rw [(po.persist l ht).2]; exact htop l (mem_drop_of_succ hl)
      · have h1 := (po.newLits l (hs'.core.trailTrue l (by rw [hext]; exact List.mem_append_right _ hl))
          (hnew l hl)).1
        have h2 := hs'.levelOK.trueLe l (hs'.core.trailTrue l (by rw [hext]; exact List.mem_append_right _ hl))
        rw [po.frame.level] at h2
        rw [hlit] at h1; omega
    have I := ih hs' (by rw [po.frame.vars]; exact hb) po.invC hu'
      (binOK_congr po.binOK (fun a b => (po.bins a b).symm)) (by rw [hext, List.length_append]; omega) htop'
    obtain ⟨ext2, hext2⟩ := I.trail
    refine ⟨I.inv, I.frame.trans po.frame, po.bits.trans I.bits, po.dbrel.trans I.db, I.r0, I.unfl,
      by have := I.ij; omega, I.jle, I.done, po.actR.trans_db I.act po.dbrel po.frame.vars, I.bok, ?_,
      fun l h1 h2 => ?_, fun l h1 h2 => ?_, fun l h1 h2 hb x hx => ?_, I.conf,
      ⟨ext ++ ext2, by rw [hext2, hext, List.append_assoc]⟩, fun l hl => ?_, ?_, I.sz.trans po.sz⟩
    · intro l hl
      rw [← hlv']
      have hdrop : (propagateTrailLoopG bound ig s' (i + 1)).1.trailL.drop i =
          s.asg.trail.get! i :: (propagateTrailLoopG bound ig s' (i + 1)).1.trailL.drop (i + 1) := by
        rw [hext2, hext, List.append_assoc, List.drop_append_of_le_length (by omega),
          List.drop_append_of_le_length (by omega)]
        rw [List.drop_eq_getElem_cons hlen]
        have : s.trailL[i] = s.asg.trail.get! i := by
          have := hlitm; rw [List.getElem?_eq_getElem hlen] at this; exact Option.some.inj this
        rw [this]; rfl
      rw [hdrop] at hl
      rcases List.mem_cons.mp hl with rfl | hl
      · have ht := hs.core.trailTrue _ (List.mem_of_getElem? hlitm)
        rw [((po.dbrel.trans I.db).persist _ ht).2, hlit, hlv']
      · exact I.top l hl
    · by_cases h3 : s'.IsTrue l
      · obtain ⟨o1, o2⟩ := I.oldR l h3
        rw [o1, o2]
        rcases (po.newLits l h3 h2).2 with ⟨h, _⟩ | h
        · exact Or.inl h
        · exact Or.inr ⟨h.1, h.2.1⟩
      · rcases I.newR l h1 h3 with h | ⟨h, h'⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, by rw [← po.refs]; exact h'⟩
    · by_cases h3 : s'.IsTrue l
      · rw [(I.db.persist l h3).2]
        have := (po.newLits l h3 h2).1; rw [hlit] at this; exact this
      · have := I.newL l h1 h3; rw [po.frame.level] at this; exact this
    · by_cases h3 : s'.IsTrue l
      · obtain ⟨o1, o2⟩ := I.oldR l h3
        rw [o1] at hb; rw [o2]
        rcases (po.newLits l h3 h2).2 with ⟨h, _⟩ | h
        · rw [h] at hb; simp at hb
        · exact h.2.2 x hx
      · exact I.newNR l h1 h3 hb x hx
    · obtain ⟨o1, o2⟩ := po.oldLits l hl
      obtain ⟨o3, o4⟩ := I.oldR l (po.persist l hl).1
      exact ⟨o3.trans o1, o4.trans o2⟩
    · intro r hl hig hp how
      have hres0 : res = none := by
        cases res with
        | none => rfl
        | some _ => simp at hres
      have h1 := (po.ow i r hlitm (hs.levelOK.pushLevel_cur hp) hl hig how).2 hres0
      obtain ⟨q, hq1, hq2, hq3⟩ := I.ow r ((po.live r).mpr hl) hig (by rw [po.frame.propagate]; omega) h1
      exact ⟨q, by omega, hq2, hq3⟩
  | case3 s i hi =>
    intro hs hb hinv hu hbo hil htop
    have hlen : i = s.trailL.length := by
      have := hs.trail_le
      have := length_trailL s
      subst hb
      omega
    refine ⟨hs, Frame.refl _, BitsShrink.refl _, DBRel.refl _, hinv, hu, Nat.le_refl _, hil, fun _ => hlen,
      ActStep.refl _, hbo, htop, fun l h1 h2 => absurd h1 h2, fun l h1 h2 => absurd h1 h2,
      fun l h1 h2 => absurd h1 h2, fun c hc => by simp at hc, ⟨[], by simp⟩,
      fun _ _ => ⟨rfl, rfl⟩, fun r _ _ _ how => ⟨i, Nat.le_refl _, fun _ => rfl, how⟩, SzMono.refl _⟩

/-! ### `kissat_probing_propagate` with an ignored clause above the root level -/

theorem uct_pos (x : Solver) (c : Option CRef) (f : Bool) (hl : x.level ≠ 0) :
    x.updateConflictsAndTrail c f false = x := by
  cases c <;> simp [updateConflictsAndTrail, hl]

theorem DBRel.congr' {a b a' b' : Solver} (h : DBRel a b) (h1 : a'.asg = a.asg) (h2 : a'.arena = a.arena)
    (h3 : a'.watches = a.watches) (h4 : b'.asg = b.asg) (h5 : b'.arena = b.arena) (h6 : b'.watches = b.watches) :
    DBRel a' b' := by
  have eLa : ∀ r, a'.LiveRef r ↔ a.LiveRef r := by intro r; unfold LiveRef refsL; rw [h2]
  have eLb : ∀ r, b'.LiveRef r ↔ b.LiveRef r := by intro r; unfold LiveRef refsL; rw [h5]
  refine ⟨fun r => (eLb r).trans ((h.live r).trans (eLa r).symm), fun r hr => ?_, fun r hr => ?_,
    fun x y => ?_, fun l hl => ?_, ?_⟩
  · have := h.perm r ((eLa r).mp hr); unfold clauseL at *; rw [h5, h2]; exact this
  · rw [h5, h2]; exact h.word0 r ((eLa r).mp hr)
  · unfold BinWatched entries watchesOf; rw [h6, h3]; exact h.bins x y
  · have hl' : a.IsTrue l := by unfold IsTrue at *; rw [← h1]; exact hl
    obtain ⟨g1, g2⟩ := h.persist l hl'
    unfold IsTrue lvl at *; rw [h4, h1]; exact ⟨g1, g2⟩
  · unfold refsL; rw [h5, h2]; exact h.refs

/-- The outcome of probing propagation ignoring `cand` from `s`. -/
structure PPOut (Φ : (Nat → Bool) → Prop) (s : Solver) (cand : Ref) (t : Solver) (c : Option CRef) : Prop where
  inv : SInv Φ t
  level : t.level = s.level
  frameTrail : t.frameTrail = s.frameTrail
  frameDecision : t.frameDecision = s.frameDecision
  analyzed : t.analyzed = s.analyzed
  clause : t.clause = s.clause
  marks : t.marks = s.marks
  ll : t.lastLearned = s.lastLearned
  flg : Flg t = Flg s
  outOfResources : t.outOfResources = s.outOfResources
  bits : BitsShrink t.asg s.asg
  db : DBRel s t
  r0 : ∀ c, t.InDB c → t.InvSAt 0 c
  unfl : t.asg.unflushed = 0
  propGe : s.propagate ≤ t.propagate
  done : c = none → t.propagate = t.trailL.length
  act : ActStep s t
  bok : BinRsnOK t t.BinWatched
  top : ∀ l ∈ t.trailL.drop s.propagate, t.lvl l = s.level.toNat
  newR : ∀ l, t.IsTrue l → ¬ s.IsTrue l → t.binOf l = true ∨ (t.binOf l = false ∧ t.reasonOf l ∈ s.refsL)
  newL : ∀ l, t.IsTrue l → ¬ s.IsTrue l → s.level.toNat ≤ t.lvl l
  newNR : ∀ l, t.IsTrue l → ¬ s.IsTrue l → t.binOf l = false → t.reasonOf l ≠ cand
  oldR : ∀ l, s.IsTrue l → t.binOf l = s.binOf l ∧ t.reasonOf l = s.reasonOf l
  conf : ∀ x, c = some x → ConflictOK t t x ∧ x ≠ .large cand
  trail : ∃ ext, t.trailL = s.trailL ++ ext
  levels : t.levels = s.levels
  shrinkable : t.shrinkable = s.shrinkable
  /-- the one-watch property of a live clause other than `cand`: at the end without conflict, at
    a position not before the propagation pointer of `s` otherwise -/
  ow : ∀ r, s.LiveRef r → r ≠ cand → s.OWC s.propagate (s.clauseL r) →
    ∃ q, s.propagate ≤ q ∧ (c = none → q = t.trailL.length) ∧ t.OWC q (t.clauseL r)
  sz : SzMono t s

theorem probingPropI_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (cand : Ref) (hs : SInv Φ s)
    (hr0 : ∀ c, s.InDB c → s.InvSAt 0 c) (hu : s.asg.unflushed = 0) (hbo : BinRsnOK s s.BinWatched)
    (hl : s.level ≠ 0) (htop : ∀ l ∈ s.trailL.drop s.propagate, s.lvl l = s.level.toNat) :
    PPOut Φ s cand (s.probingPropagateG (some cand) true).1 (s.probingPropagateG (some cand) true).2 := by
  unfold probingPropagateG
  dsimp only
  have hs1 : SFr ({ s with ticks := 0 } : Solver) s := by sf_rfl
  have T := propagateTrailLoopI_spec (Φ := Φ) ({ s with ticks := 0 } : Solver).vars.toNat (some cand)
    { s with ticks := 0 } s.propagate (hs1.same.sinv hs) rfl hr0 hu hbo hs.levelOK.propLe htop
  generalize propagateTrailLoopG _ (some cand) { s with ticks := 0 } s.propagate = R at T ⊢
  obtain ⟨s2, c, i⟩ := R
  dsimp only at T ⊢
  have hl2 : s2.level = s.level := T.frame.level
  rw [uct_pos _ c true (by show s2.level ≠ 0; rw [hl2]; exact hl)]
  have hp2 : s2.propagate = s.propagate := T.frame.propagate
  have hS : SInv Φ ({ s2 with propagate := i } : Solver) := T.inv.setProp (by rw [hp2]; exact T.ij) T.jle
  have hfl : Flg s2 = Flg s := (frame_flg T.frame).trans rfl
  refine ⟨Same.sinv (s := { s2 with propagate := i }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hS, hl2, T.frame.frameTrail, T.frame.frameDecision,
    T.frame.analyzed, T.frame.clause, T.frame.marks, T.frame.lastLearned, hfl, T.frame.outOfResources, T.bits,
    T.db.congr' rfl rfl rfl rfl rfl rfl,
    T.r0, T.unfl, T.ij, T.done, T.act, T.bok, T.top, T.newR, T.newL,
    fun l h1 h2 hb => T.newNR l h1 h2 hb cand rfl, T.oldR,
    fun x hx => ⟨(T.conf x hx).1, (T.conf x hx).2 cand rfl⟩, T.trail, T.frame.levels, T.frame.shrinkable,
    fun r hl hne how => ?_, ?_⟩
  rotate_left
  · exact SzMono.trans (b := s2) (by sz_rfl) (T.sz.trans (by sz_rfl))
  obtain ⟨q, h1, h2, h3⟩ := T.ow r hl (fun x hx => (Option.some.inj hx) ▸ hne) (Nat.le_refl _)
    (owc_congr rfl rfl how)
  exact ⟨q, h1, fun hc => (h2 hc).trans (T.done hc), owc_congr rfl rfl h3⟩

end Solver
end LeanKissat
