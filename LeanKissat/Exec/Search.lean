import LeanKissat.Exec.FrameProbe
import LeanKissat.Exec.ElimProg
import LeanKissat.Proofs.PreSpec

/-!
# `kissat_search` with the invariants of the search loop

The search loop `searchLoopN` recurses on a measure whose decrease relies on the search
invariants, so it takes them as an (erased) argument. `search` derives them from `SearchPre`, the
invariant of the state handed to `kissat_search`.
-/

namespace LeanKissat
namespace Solver

/-- What `kissat_search` needs from the state it is called on (erased at runtime). -/
def SearchPre (s : Solver) : Prop :=
  (¬ Flagged s → s.inconsistent = false → (∃ Φ, SearchInv Φ s) ∧ (∃ o : Options, s.options = o.clamp) ∧
    s.level = 0 ∧ s.propagate = s.trailL.length ∧ s.firstReducible = INVALID_REF) ∧
  s.stable = false ∧ s.largeClausesWatchedAfterBinaryClauses = false

/-- The specification of `kissat_preprocess` on `s` with result `r`: 20 refutes `Φ`; on 0 the state
  is flagged or a consistent, propagated root state with the search invariant for a formula that
  continues `Φ` (`Cont`: the extension stack after substitution), with the options and the mode
  of `s` and no live redundant large clause. -/
def PreAt (Φ : (Nat → Bool) → Prop) (s : Solver) (r : UInt32 × Solver) : Prop :=
  SearchInv Φ s → s.inconsistent = false → s.level = 0 → s.propagate = s.trailL.length →
    s.firstReducible = INVALID_REF → s.largeClausesWatchedAfterBinaryClauses = false →
    (r.1 = 20 → ¬ ∃ β, Φ β) ∧ (r.1 = 0 ∨ r.1 = 20) ∧
    (r.1 = 0 → Flagged r.2 ∨ ∃ Φ', SearchInv Φ' r.2 ∧ Cont Φ s Φ' r.2 ∧ r.2.inconsistent = false ∧
      r.2.options = s.options ∧ r.2.stable = s.stable ∧ r.2.level = 0 ∧ r.2.propagate = r.2.trailL.length ∧
      r.2.firstReducible = INVALID_REF)

/-- What `kissat_search` needs from preprocessing: its precondition holds on the states of
  `PreState`, a flagged state is left alone, and the result meets `PreAt`. -/
structure PreOK {I : Solver → Prop} (P : Procedures I) : Prop where
  pin : ∀ s, PreState s → P.preIn s
  flagged : ∀ s h, Flagged s → P.preprocess s h = (0, s)
  spec : ∀ Φ s h, PreAt Φ s (P.preprocess s h)

theorem classify_stable (s : Solver) : s.classify.stable = s.stable := by
  unfold classify; dsimp only; split <;> rfl

theorem luckyIf_flagged {x : Solver} (hf : Flagged x) (b : Bool) :
    (if b then x.luckyP else (0, x)) = (0, x) := by
  split
  · exact lucky_flagged x hf
  · rfl

theorem luckyIf_pre {Φ : (Nat → Bool) → Prop} {x : Solver} (hx : SearchInv Φ x) (hc : x.inconsistent = false)
    (h0 : x.level = 0) (hp : x.propagate = x.trailL.length) (hfr : x.firstReducible = INVALID_REF)
    (b : Bool) {r : UInt32} {t : Solver} (e : (if b then x.luckyP else (0, x)) = (r, t)) (hr : r = 0)
    (hnf : ¬ Flagged t) : SearchInv Φ t ∧ t.inconsistent = false ∧ t.options = x.options ∧ t.stable = x.stable ∧
      t.level = 0 ∧ t.propagate = t.trailL.length ∧ t.firstReducible = INVALID_REF ∧
      t.largeClausesWatchedAfterBinaryClauses = x.largeClausesWatchedAfterBinaryClauses := by
  split at e
  · have L := lucky_spec hx hp h0 hfr
    rw [e] at L
    rcases L.2.2 hr with hf | ⟨a1, _, a3, a4, a5, a6, a7, a8, a9⟩
    · exact absurd hf hnf
    · exact ⟨a1, a3 hc, a4, a5, a6, a7, a8.trans hfr, a9⟩
  · cases e; exact ⟨hx, hc, rfl, rfl, h0, hp, hfr, rfl⟩

/-- `kissat_lucky` when the option `b` is set (`luckyearly`, `luckylate`). -/
def luckyIf (b : Bool) (s : Solver) (h : LuckyPre s) : UInt32 × Solver :=
  if b then s.lucky h else (0, s)

theorem luckyIf_eqP (b : Bool) (s : Solver) (h : LuckyPre s) :
    luckyIf b s h = if b then s.luckyP else (0, s) := by
  unfold luckyIf; rw [lucky_eqP]

theorem luckyPre_early {s : Solver} (h : SearchPre s) : LuckyPre s := by
  intro hi hf
  obtain ⟨⟨Φ, hS⟩, -, h0, hp, hfr⟩ := h.1 (Flagged.of_bool (by simp [hf])) hi
  exact luckyPre_of hS hp h0 hfr hi hf

/-- The state after `luckyearly` meets the precondition of preprocessing. -/
theorem preState_early {s : Solver} (h : SearchPre s) (hi : ¬ s.inconsistent = true)
    {r1 : UInt32} {s1 : Solver} (h1 : (if s.options.luckyearly != 0 then s.luckyP else (0, s)) = (r1, s1))
    (e1 : ¬ (r1 != 0) = true) : PreState s1 := by
  intro hn1
  have r1z : r1 = 0 := by simpa using e1
  have hn : ¬ Flagged s := fun f => by rw [luckyIf_flagged f] at h1; cases h1; exact hn1 f
  have hc : s.inconsistent = false := by simpa using hi
  obtain ⟨⟨Φ, hS⟩, ⟨o, ho⟩, h0, hp, hfr⟩ := h.1 hn hc
  obtain ⟨a1, a2, a3, -, a5, a6, a7, a8⟩ := luckyIf_pre hS hc h0 hp hfr _ h1 r1z hn1
  exact ⟨Φ, a1, a2, a5, a6, a7, a8.trans h.2.2, o, a3.trans ho⟩

/-- The state after preprocessing (or after `luckyearly` if preprocessing does not run), unless
  flagged. -/
theorem pre_out {P : Procedures StepInv} (hpre : PreOK P) {s : Solver} (h : SearchPre s)
    (hi : ¬ s.inconsistent = true)
    {r1 : UInt32} {s1 : Solver} (h1 : (if s.options.luckyearly != 0 then s.luckyP else (0, s)) = (r1, s1))
    (e1 : ¬ (r1 != 0) = true) {hc : P.preIn s1}
    {r2 : UInt32} {s2 : Solver} (h2 : (if s1.options.preprocess != 0 && s1.options.probe != 0 &&
      s1.options.preprocessprobe != 0 then P.preprocess s1 hc else (0, s1)) = (r2, s2))
    (e2 : ¬ (r2 != 0) = true) (hn2 : ¬ Flagged s2) :
    ∃ Φ', SearchInv Φ' s2 ∧ s2.inconsistent = false ∧ s2.options = s.options ∧ s2.stable = s.stable ∧
      s2.level = 0 ∧ s2.propagate = s2.trailL.length ∧ s2.firstReducible = INVALID_REF ∧
      ∃ o : Options, s.options = o.clamp := by
  have r1z : r1 = 0 := by simpa using e1
  have r2z : r2 = 0 := by simpa using e2
  have hn1 : ¬ Flagged s1 := by
    intro f
    split at h2
    · rw [hpre.flagged s1 hc f] at h2; cases h2; exact hn2 f
    · cases h2; exact hn2 f
  have hn : ¬ Flagged s := fun f => by rw [luckyIf_flagged f] at h1; cases h1; exact hn1 f
  have hc' : s.inconsistent = false := by simpa using hi
  obtain ⟨⟨Φ, hS⟩, ho, h0, hp, hfr⟩ := h.1 hn hc'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := luckyIf_pre hS hc' h0 hp hfr _ h1 r1z hn1
  split at h2
  · have := hpre.spec Φ s1 hc a1 a2 a5 a6 a7 (a8.trans h.2.2)
    rw [h2] at this
    rcases this.2.2 r2z with f | ⟨Φ', b1, -, b3, b4, b5, b6, b7, b8⟩
    · exact absurd f hn2
    · exact ⟨Φ', b1, b3, b4.trans a3, b5.trans a4, b6, b7, b8, ho⟩
  · cases h2; exact ⟨Φ, a1, a2, a3, a4, a5, a6, a7, ho⟩

theorem luckyPre_late {P : Procedures StepInv} (hpre : PreOK P)
    {s : Solver} (h : SearchPre s) (hi : ¬ s.inconsistent = true)
    {r1 : UInt32} {s1 : Solver} (h1 : (if s.options.luckyearly != 0 then s.luckyP else (0, s)) = (r1, s1))
    (e1 : ¬ (r1 != 0) = true) {hc : P.preIn s1}
    {r2 : UInt32} {s2 : Solver} (h2 : (if s1.options.preprocess != 0 && s1.options.probe != 0 &&
      s1.options.preprocessprobe != 0 then P.preprocess s1 hc else (0, s1)) = (r2, s2))
    (e2 : ¬ (r2 != 0) = true) : LuckyPre s2 := by
  intro hc2 hf2
  obtain ⟨Φ', b1, -, -, -, b5, b6, b7, -⟩ := pre_out hpre h hi h1 e1 h2 e2 (Flagged.of_bool (by simp [hf2]))
  exact luckyPre_of b1 b6 b5 b7 hc2 hf2

/-- The state at the start of the search loop satisfies the loop invariant (unless flagged). -/
theorem search_loop_pre {P : Procedures StepInv} (hpre : PreOK P)
    {s : Solver} (h : SearchPre s) (hi : ¬ s.inconsistent = true)
    {r1 : UInt32} {s1 : Solver} (h1 : (if s.options.luckyearly != 0 then s.luckyP else (0, s)) = (r1, s1))
    (e1 : ¬ (r1 != 0) = true) {hc : P.preIn s1}
    {r2 : UInt32} {s2 : Solver} (h2 : (if s1.options.preprocess != 0 && s1.options.probe != 0 &&
      s1.options.preprocessprobe != 0 then P.preprocess s1 hc else (0, s1)) = (r2, s2))
    (e2 : ¬ (r2 != 0) = true)
    {r3 : UInt32} {s3 : Solver} (h3 : (if s2.options.luckylate != 0 then s2.luckyP else (0, s2)) = (r3, s3))
    (e3 : ¬ (r3 != 0) = true) :
    ¬ Flagged s3.classify.startSearch → LoopInv s3.classify.startSearch := by
  intro hnf
  have hfm := (startSearch_fm s3.classify).trans (classify_fm s3)
  have hn3 : ¬ Flagged s3 := fun f => hnf (hfm.flagged f)
  have r3z : r3 = 0 := by simpa using e3
  have hn2 : ¬ Flagged s2 := by
    intro f
    rw [luckyIf_flagged f] at h3
    cases h3; exact hn3 f
  obtain ⟨Φ', b1, b2, b3, b4, b5, b6, b7, o, ho⟩ := pre_out hpre h hi h1 e1 h2 e2 hn2
  obtain ⟨c1, c2, c3, c4, -, -, -, -⟩ := luckyIf_pre b1 b2 b5 b6 b7 _ h3 r3z hn3
  have hsf := (startSearch_sf s3.classify (by rw [(classify_sf s3).same.vars]; exact c1.inv.ws.varsBound)
    (by rw [classify_stable, c4, b4]; exact h.2.1)).trans
    (classify_sf s3)
  exact ⟨⟨Φ', hsf.searchInv c1⟩, by rw [Flg.inconsistent hsf.flg]; exact c2,
    o, by rw [hsf.same.options, c3, b3, ho]⟩

/-- Port of `kissat_search` (search.c). -/
def search (P : Procedures StepInv) (hP : ∀ Φ, ProcsOK Φ P) (hG : ProcsProg P)
    (hpre : PreOK P) (s : Solver) (h : SearchPre s) :
    UInt32 × Solver :=
  if hi : s.inconsistent then (20, s) else
  match h1 : luckyIf (s.options.luckyearly != 0) s (luckyPre_early h) with
  | (res, s1) =>
    if e1 : res != 0 then (res, s1) else
    match h2 : (if s1.options.preprocess != 0 && s1.options.probe != 0 && s1.options.preprocessprobe != 0 then
        P.preprocess s1 (hpre.pin s1 (preState_early h hi ((luckyIf_eqP _ _ _).symm.trans h1) e1))
        else (0, s1)) with
    | (res, s2) =>
      if e2 : res != 0 then (res, s2) else
      match h3 : luckyIf (s2.options.luckylate != 0) s2
          (luckyPre_late hpre h hi ((luckyIf_eqP _ _ _).symm.trans h1) e1 h2 e2) with
      | (res, s3) =>
        if e3 : res != 0 then (res, s3) else
        let s4 := s3.classify
        if s4.searching then
          let s5 := s4.startSearch
          match searchLoopN P hP hG s5 (search_loop_pre hpre h hi ((luckyIf_eqP _ _ _).symm.trans h1) e1 h2 e2
              ((luckyIf_eqP _ _ _).symm.trans h3) e3) with
          | (r, s') => (r, s'.stopSearch)
        else (0, s4)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem search_flagged {P : Procedures StepInv} (hP : ∀ Φ, ProcsOK Φ P) (hG : ProcsProg P)
    (hpre : PreOK P) {s : Solver} (h : SearchPre s)
    (hf : Flagged s) (hi : s.inconsistent = false) : (search P hP hG hpre s h).1 = 0 := by
  unfold search
  split
  · rename_i e; rw [hi] at e; exact absurd e (by simp)
  split
  rename_i res s1 h1
  rw [luckyIf_eqP, luckyIf_flagged hf] at h1
  cases h1
  split
  · rename_i e; exact absurd e (by simp)
  split
  rename_i res s2 h2
  have hq : res = 0 ∧ Flagged s2 := by
    split at h2
    · rw [hpre.flagged s _ hf] at h2; cases h2; exact ⟨rfl, hf⟩
    · cases h2; exact ⟨rfl, hf⟩
  obtain ⟨hr, hf2⟩ := hq
  subst hr
  split
  · rename_i e; exact absurd e (by simp)
  split
  rename_i res s3 h3
  rw [luckyIf_eqP, luckyIf_flagged hf2] at h3
  cases h3
  split
  · rename_i e; exact absurd e (by simp)
  dsimp only
  split
  · have hfl := ((startSearch_fm s2.classify).trans (classify_fm s2)).flagged hf2
    generalize hl : searchLoopN P hP hG s2.classify.startSearch _ = R
    unfold searchLoopN at hl
    rw [dite_eq_left (by rcases hfl with e | e | e <;> simp [e])] at hl
    subst hl; rfl
  · rfl

/-- Preprocessing (if it runs) from the state after `luckyearly`. -/
theorem pre_step {Φ : (Nat → Bool) → Prop} {P : Procedures StepInv} (hpre : PreOK P) {s s1 : Solver} {b : Bool}
    {hc : P.preIn s1} {r2 : UInt32} {s2 : Solver} (h2 : (if b then P.preprocess s1 hc else (0, s1)) = (r2, s2))
    (G1 : Flagged s1 ∨ (SearchInv Φ s1 ∧ IMono s s1 ∧ s1.inconsistent = false ∧ s1.options = s.options ∧
      s1.stable = s.stable ∧ s1.level = 0 ∧ s1.propagate = s1.trailL.length ∧
      s1.firstReducible = INVALID_REF ∧ s1.largeClausesWatchedAfterBinaryClauses = false)) :
    (r2 = 20 → ¬ ∃ β, Φ β) ∧ (r2 = 0 ∨ r2 = 20) ∧
    (r2 = 0 → Flagged s2 ∨ ∃ Φ', SearchInv Φ' s2 ∧ Cont Φ s Φ' s2 ∧ s2.inconsistent = false ∧
      s2.options = s.options ∧ s2.stable = s.stable ∧ s2.level = 0 ∧ s2.propagate = s2.trailL.length ∧
      s2.firstReducible = INVALID_REF) := by
  split at h2
  · rcases G1 with hf | ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
    · rw [hpre.flagged s1 hc hf] at h2; cases h2
      exact ⟨fun e => by simp at e, Or.inl rfl, fun _ => Or.inl hf⟩
    · have := hpre.spec Φ s1 hc g1 g3 g6 g7 g8 g9
      rw [h2] at this
      obtain ⟨b1, b2, b3⟩ := this
      refine ⟨b1, b2, fun e => ?_⟩
      rcases b3 e with f | ⟨Φ', c1, c2, c3, c4, c5, c6, c7, c8⟩
      · exact Or.inl f
      · exact Or.inr ⟨Φ', c1, (g2.cont g1.inv.core).trans c2, c3, c4.trans g4, c5.trans g5, c6, c7, c8⟩
  · cases h2
    refine ⟨fun e => by simp at e, Or.inl rfl, fun _ => ?_⟩
    rcases G1 with hf | ⟨g1, g2, g3, g4, g5, g6, g7, g8, -⟩
    · exact Or.inl hf
    · exact Or.inr ⟨Φ, g1, g2.cont g1.inv.core, g3, g4, g5, g6, g7, g8⟩

/-- `kissat_search`: 20 refutes `Φ`, 10 ends in a satisfying state. -/
theorem kissatSearch_spec {Φ : (Nat → Bool) → Prop} {P : Procedures StepInv} (hP : ∀ Φ, ProcsOK Φ P) (hG : ProcsProg P)
    (hpre : PreOK P) {s : Solver} (h : SearchPre s)
    (hS : SearchInv Φ s) :
    ((search P hP hG hpre s h).1 = 20 → ¬ ∃ β, Φ β) ∧
    ((search P hP hG hpre s h).1 = 10 → ∃ Φ', SATState Φ' s (search P hP hG hpre s h).2) := by
  by_cases hfs : Flagged s ∧ s.inconsistent = false
  · rw [search_flagged hP hG hpre h hfs.1 hfs.2]; exact ⟨fun e => by simp at e, fun e => by simp at e⟩
  unfold search
  split
  · rename_i hi; exact ⟨fun _ => hS.incons hi, fun e => by simp at e⟩
  rename_i hi
  have hi' : s.inconsistent = false := by simpa using hi
  have hfr : s.firstReducible = INVALID_REF := (h.1 (fun hf => hfs ⟨hf, hi'⟩) hi').2.2.2.2
  have L1 : LuckyOut Φ s (if s.options.luckyearly != 0 then s.luckyP else (0, s)) := by
    by_cases hf : Flagged s
    · rw [luckyIf_flagged hf]; exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inl hf⟩
    obtain ⟨-, -, h0, hp, hfr⟩ := h.1 hf hi'
    split
    · exact lucky_spec hS hp h0 hfr
    · exact ⟨fun e => by simp at e, fun e => by simp at e,
        fun _ => Or.inr ⟨hS, IMono.refl _, id, rfl, rfl, h0, hp, rfl, rfl⟩⟩
  split
  rename_i r1 s1 h1
  rw [luckyIf_eqP] at h1
  rw [h1] at L1
  obtain ⟨a1, a2, a3⟩ := L1
  dsimp only at a1 a2 a3
  split
  · exact ⟨a2, fun e => ⟨Φ, a1 e⟩⟩
  rename_i e1
  have r1z : r1 = 0 := by simpa using e1
  have G1 : Flagged s1 ∨ (SearchInv Φ s1 ∧ IMono s s1 ∧ s1.inconsistent = false ∧ s1.options = s.options ∧
      s1.stable = s.stable ∧ s1.level = 0 ∧ s1.propagate = s1.trailL.length ∧
      s1.firstReducible = INVALID_REF ∧ s1.largeClausesWatchedAfterBinaryClauses = false) := by
    by_cases hf : Flagged s
    · rw [luckyIf_flagged hf] at h1; cases h1; exact Or.inl hf
    rcases a3 r1z with f | ⟨x, y, z, o, st, l0, lp, fr, lc⟩
    · exact Or.inl f
    · exact Or.inr ⟨x, y, z hi', o, st, l0, lp, fr.trans hfr, lc.trans h.2.2⟩
  split
  rename_i r2 s2 h2
  obtain ⟨d1, d2, d3⟩ := pre_step hpre h2 G1
  split
  · rename_i e2
    have h20 : r2 = 20 := by
      rcases d2 with e | e
      · rw [e] at e2; exact absurd e2 (by decide)
      · exact e
    exact ⟨fun _ => d1 h20, fun e => by
      have : r2 = 10 := e
      rw [h20] at this; exact absurd this (by decide)⟩
  rename_i e2
  have r2z : r2 = 0 := by simpa using e2
  have G2 : ∃ Φ', Flagged s2 ∨ (SearchInv Φ' s2 ∧ Cont Φ s Φ' s2 ∧ s2.inconsistent = false ∧
      s2.options = s.options ∧ s2.stable = s.stable ∧ s2.level = 0 ∧ s2.propagate = s2.trailL.length ∧
      s2.firstReducible = INVALID_REF) := by
    rcases d3 r2z with hf | ⟨Φ', x⟩
    · exact ⟨Φ, Or.inl hf⟩
    · exact ⟨Φ', Or.inr x⟩
  obtain ⟨Φ', G2⟩ := G2
  have L3 : LuckyOut Φ' s2 (if s2.options.luckylate != 0 then s2.luckyP else (0, s2)) := by
    rcases G2 with hf | ⟨g1, -, -, -, -, g6, g7, g8⟩
    · rw [luckyIf_flagged hf]; exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inl hf⟩
    · split
      · exact lucky_spec g1 g7 g6 g8
      · exact ⟨fun e => by simp at e, fun e => by simp at e,
          fun _ => Or.inr ⟨g1, IMono.refl _, id, rfl, rfl, g6, g7, rfl, rfl⟩⟩
  split
  rename_i r3 s3 h3
  rw [luckyIf_eqP] at h3
  rw [h3] at L3
  obtain ⟨c1, c2, c3⟩ := L3
  dsimp only at c1 c2 c3
  split
  · rename_i e3
    rcases G2 with hf | ⟨g1, g2, -⟩
    · rw [luckyIf_flagged hf] at h3; cases h3; exact absurd e3 (by decide)
    · exact ⟨fun e => g2.unsat (c2 e), fun e => ⟨Φ', (c1 e).trans_left g2.cov⟩⟩
  rename_i e3
  have r3z : r3 = 0 := by simpa using e3
  have G3 : Flagged s3 ∨ (SearchInv Φ' s3 ∧ CovRel s s3 ∧ ((¬ ∃ β, Φ' β) → ¬ ∃ β, Φ β) ∧
      s3.inconsistent = false ∧ s3.stable = s.stable) := by
    rcases G2 with hf | ⟨g1, g2, g3, -, g5, -⟩
    · rw [luckyIf_flagged hf] at h3; cases h3; exact Or.inl hf
    rcases c3 r3z with f | ⟨x, y, z, -, st, -, -, -, -⟩
    · exact Or.inl f
    · exact Or.inr ⟨x, g2.cov.trans (y.cov x.inv.core), g2.unsat, z g3, st.trans g5⟩
  dsimp only
  split
  · have hfm := (startSearch_fm s3.classify).trans (classify_fm s3)
    generalize hl : searchLoopN P hP hG s3.classify.startSearch _ = R
    obtain ⟨r, t⟩ := R
    rcases G3 with hf | ⟨h1', cv, un, hc, hst3⟩
    · unfold searchLoopN at hl
      rw [dite_eq_left (by rcases hfm.flagged hf with e | e | e <;> simp [e])] at hl
      cases hl
      exact ⟨fun e => by simp at e, fun e => by simp at e⟩
    · have hsf := (startSearch_sf s3.classify (by rw [(classify_sf s3).same.vars]; exact h1'.inv.ws.varsBound)
        (by rw [classify_stable, hst3]; exact h.2.1)).trans
        (classify_sf s3)
      have hu := hsf.searchInv h1'
      have l := searchLoopN_spec hP hG s3.classify.startSearch (search_loop_pre hpre h hi h1 e1 h2 e2 h3 e3) Φ' hu
        (by rw [Flg.inconsistent hsf.flg]; exact hc)
      rw [hl] at l
      obtain ⟨l1, l2⟩ := l
      exact ⟨fun e => un (l1 e), fun e => by
        obtain ⟨Φ'', hS'⟩ := l2 e
        exact ⟨Φ'', (hS'.trans_left (cv.trans (hsf.imono.cov hu.inv.core))).sfr (stopSearch_sf t hS'.unassigned)⟩⟩
  · exact ⟨fun e => by simp at e, fun e => by simp at e⟩

end Solver
end LeanKissat
