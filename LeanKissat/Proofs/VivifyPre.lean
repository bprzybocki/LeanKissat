import LeanKissat.Proofs.VivifyGarbage

/-!
# The steps of `vivify_clause` around the assumptions

The root-level literals of the candidate, the unit-reason check, the marks of the sorted literals,
the better implied literal and the reset of the analyzed literals.
-/

namespace LeanKissat
namespace Solver
open Arena Std.Do

/-! ### Root-level literals -/

theorem fixedPos {s : Solver} (hc : s.Core) (l : Lit) :
    vPos (s.fixedValue l) = true ↔ s.IsTrue l ∧ s.lvl l = 0 := by
  unfold fixedValue
  dsimp only
  by_cases h0 : s.value l = 0
  · rw [ite_eq_left (by simpa using h0)]
    have := (value_zero hc l).mp h0
    simp only [show vPos 0 = false by decide, Bool.false_eq_true, false_iff]
    exact fun h => this.1 h.1
  · rw [ite_eq_right (by simpa using h0)]
    by_cases h1 : s.level' l = 0
    · rw [ite_eq_right (by simpa using h1), vPos_value hc]
      exact ⟨fun h => ⟨h, (level'_zero s l).mp h1⟩, fun h => h.1⟩
    · rw [ite_eq_left (by simpa using h1)]
      simp only [show vPos 0 = false by decide, Bool.false_eq_true, false_iff]
      exact fun h => h1 ((level'_zero s l).mpr h.2)

theorem rootLits_none {s : Solver} (hc : s.Core) {lits : Array Lit} (h : s.vivifyRootLits lits = none) :
    ∃ l ∈ lits.toList, s.RootTrue l := by
  unfold vivifyRootLits at h
  split at h
  · rename_i ha
    obtain ⟨l, hl, hv⟩ := Array.any_eq_true'.mp ha
    exact ⟨l, Array.mem_toList_iff.mpr hl, (fixedPos hc l).mp hv⟩
  · simp at h

theorem rootLits_some {s : Solver} (hc : s.Core) {lits sorted : Array Lit} (h : s.vivifyRootLits lits = some sorted) :
    sorted.toList = lits.toList.filter (fun l => !vNeg (s.fixedValue l)) ∧ ∀ l ∈ lits.toList, ¬ s.RootTrue l := by
  unfold vivifyRootLits at h
  split at h
  · simp at h
  · rename_i ha
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨by simp, fun l hl hr => ha ?_⟩
    exact Array.any_eq_true'.mpr ⟨l, Array.mem_toList_iff.mp hl, (fixedPos hc l).mpr hr⟩

/-! ### The unit-reason check -/

theorem true_not_false {s : Solver} (hc : s.Core) {l : Lit} (ht : s.IsTrue l) : ¬ s.IsFalse l :=
  fun hf => (hc.valCons l).2 ⟨ht, hf⟩

theorem vNeg_vPos' : ∀ (v : UInt8), v ≠ 0 → vNeg v = false → vPos v = true := by decide

set_option linter.deprecated.syntax false in
theorem reasonUnit_spec (s : Solver) (hc : s.Core) (c : Ref) (lits : Array Lit) (hnd : lits.toList.Nodup)
    (hinv : ∀ l ∈ lits.toList, l ≠ INVALID_LIT) :
    (∀ u, s.vivifyReasonUnit c lits = some u → u ∈ lits.toList ∧ s.IsTrue u ∧ ∀ x ∈ lits.toList, x ≠ u → s.IsFalse x) ∧
    (s.vivifyReasonUnit c lits = none → ∀ l ∈ lits.toList, s.IsTrue l → (∀ x ∈ lits.toList, x ≠ l → s.IsFalse x) →
      s.isBinaryReason (IDX l) = true ∨ s.reasonIdx (IDX l) ≠ c) := by
  generalize h : s.vivifyReasonUnit c lits = r
  apply Id.of_wp_run_eq h
  mvcgen invariants
  · ⇓⟨xs, st⟩ => ⌜(st.1 = none ∧ ((st.2 = INVALID_LIT ∧ ∀ l ∈ xs.prefix, s.IsFalse l) ∨
        (st.2 ∈ xs.prefix ∧ s.IsTrue st.2 ∧ ∀ l ∈ xs.prefix, l ≠ st.2 → s.IsFalse l))) ∨
      (xs.suffix = [] ∧ st.1 = some none ∧ ∀ l ∈ lits.toList, s.IsTrue l → ∃ x ∈ lits.toList, x ≠ l ∧ ¬ s.IsFalse x)⌝
  case vc1 pref cur suff hL b unit v hneg ih =>
    have hf : s.IsFalse cur := (vNeg_value hc cur).mp hneg
    rcases ih with ⟨hn, ⟨h1, h2⟩ | ⟨h1, h2, h3⟩⟩ | ⟨hs, _⟩
    · left; refine ⟨by simp, Or.inl ⟨h1, fun l hl => ?_⟩⟩
      rcases List.mem_append.mp hl with hl | hl
      · exact h2 l hl
      · simp at hl; subst hl; exact hf
    · left; refine ⟨by simp, Or.inr ⟨List.mem_append_left _ h1, h2, fun l hl hne => ?_⟩⟩
      rcases List.mem_append.mp hl with hl | hl
      · exact h3 l hl hne
      · simp at hl; subst hl; exact hf
    · simp at hs
  case vc2 pref cur suff hL b unit v hneg hz ih =>
    have hcur : cur ∈ lits.toList := by rw [hL]; simp
    have hun := (value_zero hc cur).mp (by simpa using hz)
    right
    refine ⟨by simp, by simp, fun l _ hl => ⟨cur, hcur, fun e => by subst e; exact hun.1 hl, hun.2⟩⟩
  case vc3 pref cur suff hL b unit v hneg hz hu ih =>
    have hcur : cur ∈ lits.toList := by rw [hL]; simp
    have hct : s.IsTrue cur := (vPos_value hc cur).mp (vNeg_vPos' _ (by simpa using hz) (by simpa using hneg))
    right
    refine ⟨by simp, by simp, ?_⟩
    rcases ih with ⟨hn, ⟨h1, _⟩ | ⟨h1, h2, _⟩⟩ | ⟨hs, _⟩
    · simp [unit, h1] at hu
    · have hne : b.2 ≠ cur := by
        intro e
        rw [hL] at hnd
        exact (List.nodup_append.mp hnd).2.2 _ h1 _ (List.mem_cons_self) e
      have hb2 : b.2 ∈ lits.toList := by rw [hL]; exact List.mem_append_left _ h1
      intro l _ hl
      by_cases e : l = b.2
      · subst e; exact ⟨cur, hcur, Ne.symm hne, true_not_false hc hct⟩
      · exact ⟨b.2, hb2, Ne.symm e, true_not_false hc h2⟩
    · simp at hs
  case vc4 pref cur suff hL b unit v hneg hz hu ih =>
    have hct : s.IsTrue cur := (vPos_value hc cur).mp (vNeg_vPos' _ (by simpa using hz) (by simpa using hneg))
    rcases ih with ⟨hn, ⟨h1, h2⟩ | ⟨h1, _, _⟩⟩ | ⟨hs, _⟩
    · left; refine ⟨by simp, Or.inr ⟨by simp, hct, fun l hl hne => ?_⟩⟩
      rcases List.mem_append.mp hl with hl | hl
      · exact h2 l hl
      · simp at hl; exact absurd hl hne
    · exfalso; simp [unit] at hu; rw [hu] at h1
      exact hinv _ (by rw [hL]; exact List.mem_append_left _ h1) rfl
    · simp at hs
  case vc5 => exact Or.inl ⟨by simp, Or.inl ⟨by simp, by simp⟩⟩
  case vc6 st unit a ha ih =>
    rcases ih with ⟨hn, _⟩ | ⟨_, hs, hno⟩
    · rw [hn] at ha; simp at ha
    · rw [hs] at ha; simp at ha; subst ha
      refine ⟨fun u hu => by simp at hu, fun _ l hl ht hall => ?_⟩
      obtain ⟨x, hx, hxl, hxf⟩ := hno l hl ht
      exact absurd (hall x hx hxl) hxf
  case vc7 st unit hn hu ih =>
    refine ⟨fun u hu' => by simp at hu', fun l hl ht _ => ?_⟩
    rcases ih with ⟨_, ⟨_, h2⟩ | ⟨h1, _, _⟩⟩ | ⟨_, hs, _⟩
    · exact absurd (h2 l (by simpa using hl)) (true_not_false hc ht)
    · simp [unit] at hu; rw [hu] at h1; exact absurd rfl (hinv _ (by simpa using h1))
    · rw [hs] at hn; simp at hn
  case vc8 st unit hn hu idx hb ih =>
    refine ⟨fun u hu' => by simp at hu', fun l hl ht hall => ?_⟩
    rcases ih with ⟨_, ⟨h1, _⟩ | ⟨h1, h2, _⟩⟩ | ⟨_, hs, _⟩
    · simp [unit, h1] at hu
    · have : l = st.2 := Classical.byContradiction fun e =>
        true_not_false hc h2 (hall _ (by simpa using h1) (Ne.symm e))
      subst this; exact Or.inl hb
    · rw [hs] at hn; simp at hn
  case vc9 st unit hn hu idx hb hr ih =>
    refine ⟨fun u hu' => by simp at hu', fun l hl ht hall => ?_⟩
    rcases ih with ⟨_, ⟨h1, _⟩ | ⟨h1, h2, _⟩⟩ | ⟨_, hs, _⟩
    · simp [unit, h1] at hu
    · have : l = st.2 := Classical.byContradiction fun e =>
        true_not_false hc h2 (hall _ (by simpa using h1) (Ne.symm e))
      subst this; exact Or.inr (by simpa using hr)
    · rw [hs] at hn; simp at hn
  case vc10 st unit hn hu idx hb hr ih =>
    refine ⟨fun u hu' => ?_, fun h' => by simp at h'⟩
    simp at hu'; subst hu'
    rcases ih with ⟨_, ⟨h1, _⟩ | ⟨h1, h2, h3⟩⟩ | ⟨_, hs, _⟩
    · simp [unit, h1] at hu
    · exact ⟨by simpa using h1, h2, fun x hx hne => h3 x (by simpa using hx) hne⟩
    · rw [hs] at hn; simp at hn

/-! ### The better implied literal -/

set_option linter.deprecated.syntax false in
theorem betterImplied_spec (s : Solver) (hc : s.Core) (sorted : Array Lit) (hex : ∃ l ∈ sorted.toList, s.IsTrue l) :
    s.vivifyBetterImplied sorted ∈ sorted.toList ∧ s.IsTrue (s.vivifyBetterImplied sorted) := by
  generalize h : s.vivifyBetterImplied sorted = r
  apply Id.of_wp_run_eq h
  mvcgen invariants
  · ⇓⟨xs, st⟩ => ⌜(st.1 = INVALID_LIT ∧ st.2 = INVALID_TRAIL ∧ ∀ l ∈ xs.prefix, vPos (s.value l) = false) ∨
      (st.1 ∈ sorted.toList ∧ vPos (s.value st.1) = true)⌝
  case vc1 pref cur suff hL b best bt hn ih =>
    rcases ih with ⟨h1, h2, h3⟩ | h
    · left; refine ⟨h1, h2, fun l hl => ?_⟩
      rcases List.mem_append.mp hl with hl | hl
      · exact h3 l hl
      · simp at hl; subst hl; simpa using hn
    · exact Or.inr h
  case vc2 pref cur suff hL b best bt hn t hgt ih =>
    rcases ih with ⟨_, h2, _⟩ | h
    · exfalso; simp only [bt, h2, INVALID_TRAIL] at hgt
      exact absurd hgt (by have := UInt32.le_iff_toNat_le.mpr (show (s.trailIdx (IDX cur)).toNat ≤ (UInt32.ofNat 0xFFFFFFFF).toNat by
        have := (s.trailIdx (IDX cur)).toNat_lt; simp; omega); exact Nat.not_lt.mpr (UInt32.le_iff_toNat_le.mp this) ∘ UInt32.lt_iff_toNat_lt.mp)
    · exact Or.inr h
  case vc3 pref cur suff hL b best bt hn t hgt ih =>
    exact Or.inr ⟨by rw [hL]; simp, by simpa using hn⟩
  case vc4 => exact Or.inl ⟨trivial, trivial, by simp⟩
  case vc5 st ih =>
    rcases ih with ⟨_, _, h3⟩ | ⟨h1, h2⟩
    · obtain ⟨l, hl, ht⟩ := hex
      have := h3 l hl; rw [(vPos_value hc l).mpr ht] at this; simp at this
    · exact ⟨h1, (vPos_value hc _).mp h2⟩

/-! ### Marks of the sorted literals -/

/-- The positions of the literals of `L` and their negations. -/
def Touched (L : List Lit) (j : Nat) : Prop := ∃ lit ∈ L, j = lit.toNat ∨ j = (NOT lit).toNat

instance (L : List Lit) (j : Nat) : Decidable (Touched L j) := by unfold Touched; infer_instance

theorem markFold_mk : ∀ (L : List Lit) (m : ByteArray) (x : Lit),
    vPos ((L.foldl (fun m lit => (m.set! lit.toNat 1).set! (NOT lit).toNat 0xFF) m).get! x.toNat) = true →
    x ∈ L ∨ vPos (m.get! x.toNat) = true := by
  intro L
  induction L with
  | nil => intro m x h; exact Or.inr h
  | cons lit L ih =>
    intro m x h
    simp only [List.foldl_cons] at h
    rcases ih _ x h with h1 | h1
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · rw [ByteArray.get!_set!, ByteArray.get!_set!] at h1
      split at h1
      · simp [vPos] at h1
      · split at h1
        · rename_i e
          exact Or.inl (by rw [UInt32.toNat_inj.mp e.1]; simp)
        · exact Or.inr h1

theorem markFold_untouched : ∀ (L : List Lit) (m : ByteArray) (j : Nat), ¬ Touched L j →
    (L.foldl (fun m lit => (m.set! lit.toNat 1).set! (NOT lit).toNat 0xFF) m).get! j = m.get! j := by
  intro L
  induction L with
  | nil => intro m j _; rfl
  | cons lit L ih =>
    intro m j hT
    simp only [List.foldl_cons]
    rw [ih _ j (fun ⟨l, hl, e⟩ => hT ⟨l, List.mem_cons_of_mem _ hl, e⟩)]
    rw [ByteArray.get!_set!, ByteArray.get!_set!]
    rw [ite_eq_right (fun e => hT ⟨lit, by simp, Or.inr e.1.symm⟩),
      ite_eq_right (fun e => hT ⟨lit, by simp, Or.inl e.1.symm⟩)]

theorem get!_set0 (m : ByteArray) (i j : Nat) : (m.set! i 0).get! j = if i = j then 0 else m.get! j := by
  rw [ByteArray.get!_set!]
  by_cases e : i = j
  · subst e; rw [ite_eq_left rfl]; split
    · rfl
    · rename_i h1; exact ByteArray.get!_oob _ _ (by simpa using h1)
  · rw [ite_eq_right e, ite_eq_right (fun h => e h.1)]

theorem unmarkFold : ∀ (L : List Lit) (m : ByteArray) (j : Nat),
    (L.foldl (fun m lit => (m.set! lit.toNat 0).set! (NOT lit).toNat 0) m).get! j =
      if Touched L j then 0 else m.get! j := by
  intro L
  induction L with
  | nil => intro m j; simp [Touched]
  | cons lit L ih =>
    intro m j
    simp only [List.foldl_cons]
    rw [ih, get!_set0, get!_set0]
    by_cases hT : Touched L j
    · rw [ite_eq_left hT, ite_eq_left (let ⟨l, hl, e⟩ := hT; ⟨l, List.mem_cons_of_mem _ hl, e⟩)]
    · rw [ite_eq_right hT]
      by_cases e1 : (NOT lit).toNat = j
      · rw [ite_eq_left e1, ite_eq_left ⟨lit, by simp, Or.inr e1.symm⟩]
      · rw [ite_eq_right e1]
        by_cases e2 : lit.toNat = j
        · rw [ite_eq_left e2, ite_eq_left ⟨lit, by simp, Or.inl e2.symm⟩]
        · rw [ite_eq_right e2, ite_eq_right (fun ⟨l, hl, e⟩ => by
            rcases List.mem_cons.mp hl with rfl | hl'
            · rcases e with e | e
              · exact e2 e.symm
              · exact e1 e.symm
            · exact hT ⟨l, hl', e⟩)]

theorem markSorted_mk (s : Solver) (sorted : Array Lit) (hm : MarksClean s) (x : Lit)
    (h : vPos ((s.vivifyMarkSorted sorted).mark x) = true) : x ∈ sorted.toList := by
  unfold vivifyMarkSorted mark at h
  rw [← Array.foldl_toList] at h
  rcases markFold_mk _ _ x h with h1 | h1
  · exact h1
  · rw [hm.1] at h1; simp [vPos] at h1

theorem setFold_size : ∀ (L : List Lit) (m : ByteArray) (a b : UInt8),
    (L.foldl (fun m lit => (m.set! lit.toNat a).set! (NOT lit).toNat b) m).size = m.size := by
  intro L
  induction L with
  | nil => intro m a b; rfl
  | cons x L ih => intro m a b; simp only [List.foldl_cons]; rw [ih]; simp

theorem unmark_clean (s : Solver) (sorted : Array Lit) (hm : MarksClean s) {t : Solver}
    (ht : t.marks = (s.vivifyMarkSorted sorted).marks) (hv : t.vars = s.vars) :
    MarksClean (t.vivifyUnmarkSorted sorted) := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold vivifyUnmarkSorted
    show (sorted.foldl _ t.marks).get! j = 0
    rw [← Array.foldl_toList, unmarkFold]
    split
    · rfl
    · rename_i hT
      rw [ht]; unfold vivifyMarkSorted; dsimp only
      rw [← Array.foldl_toList, markFold_untouched _ _ _ hT]; exact hm.1 j
  · unfold vivifyUnmarkSorted
    show 2 * t.vars.toNat ≤ (sorted.foldl _ t.marks).size
    rw [← Array.foldl_toList, setFold_size, ht, hv]; unfold vivifyMarkSorted; dsimp only
    rw [← Array.foldl_toList, setFold_size]; exact hm.2

/-! ### Resetting the analyzed literals -/

theorem resetFold_spec (an : U32Vec) : ∀ (L : List Nat) (u : Solver),
    let f := L.foldl (fun s i => s.setABit (IDX (an.get! i)) ABits.analyzed false) u
    AF f u ∧ (∃ a, f = { u with asg := a }) ∧
    (∀ v, f.abit v ABits.analyzed = true → u.abit v ABits.analyzed = true ∧ ∀ i ∈ L, IDX (an.get! i) ≠ v) ∧
    (∀ v b, AnaBit b → b ≠ ABits.analyzed → f.abit v b = u.abit v b) := by
  intro L
  induction L with
  | nil => intro u; exact ⟨AF.refl u, ⟨u.asg, rfl⟩, fun v h => ⟨h, by simp⟩, fun _ _ _ _ => rfl⟩
  | cons i L ih =>
    intro u
    simp only [List.foldl_cons]
    obtain ⟨a1, ⟨a, ea⟩, a3, a4⟩ := ih (u.setABit (IDX (an.get! i)) ABits.analyzed false)
    refine ⟨a1.trans (setABit_af u _ _ false (by decide)), ⟨a, by rw [ea]; rfl⟩, fun v hv => ?_,
      fun v b hb hb' => by rw [a4 v b hb hb', setABit_analyzed_other u _ v false b hb' hb]⟩
    obtain ⟨b1, b2⟩ := a3 v hv
    obtain ⟨c1, c2⟩ := setABit_analyzed_false u _ v b1
    exact ⟨c2, fun j hj => by
      rcases List.mem_cons.mp hj with rfl | hj
      · exact c1
      · exact b2 j hj⟩

theorem af_with_ac (u : Solver) (A C : U32Vec) : AF { u with analyzed := A, clause := C } u :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, Arena.Same.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h, rfl⟩,
   fun _ _ => rfl⟩

theorem reset_spec (s : Solver) (hana : ANA s) :
    AF s.resetVivifyAnalyzed s ∧ (∃ a, s.resetVivifyAnalyzed =
      { s with asg := a, analyzed := s.analyzed.clear, clause := s.clause.clear }) ∧
    (∀ v, s.resetVivifyAnalyzed.abit v ABits.analyzed = false) ∧
    (∀ v b, AnaBit b → b ≠ ABits.analyzed → s.resetVivifyAnalyzed.abit v b = s.abit v b) := by
  obtain ⟨a1, ⟨a, ea⟩, a3, a4⟩ := resetFold_spec s.analyzed (List.range s.analyzed.size) s
  unfold resetVivifyAnalyzed
  dsimp only
  generalize (List.range s.analyzed.size).foldl (fun s_1 i => s_1.setABit (IDX (s.analyzed.get! i)) ABits.analyzed false) s = f at a1 ea a3 a4 ⊢
  subst ea
  refine ⟨(af_with_ac _ _ _).trans a1, ⟨a, rfl⟩, fun v => ?_, a4⟩
  show ({ s with asg := a } : Solver).abit v ABits.analyzed = false
  cases hv : ({ s with asg := a } : Solver).abit v ABits.analyzed with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨b1, b2⟩ := a3 v hv
    obtain ⟨z, hz, hzv⟩ := hana v b1
    obtain ⟨q, hq, hqz⟩ := U32Vec.mem_view_pos _ _ hz
    exact b2 q (List.mem_range.mpr hq) (by rw [hqz]; exact hzv)

end Solver
end LeanKissat
