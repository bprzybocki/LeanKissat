import LeanKissat.Proofs.VivifyLearn

/-!
# Instantiation

When the assumptions of `vivify_clause` neither conflict nor imply a literal, the last sorted
literal (false on the last level, as the negation of its decision) is assumed true instead.
`conflict_negDec`: a conflict implies the negations of the decisions; resolving with the candidate
shows the candidate without the instantiated literal (and its root-level false literals) implied.
The candidate is replaced by a binary clause (`instBinary_spec`) or shrunken in place
(`instLarge_spec`, with the loop `instFilter`). `vivifyInstantiate_spec`: every outcome is an `OOut`.
-/

namespace LeanKissat
namespace Solver
open Arena Std.Do

/-! ### The literal loop of `large_strengthen_after_instantiation` -/

/-- The literals kept by `instFilter` at the positions `[i, n)` of `ref` in `s0`. -/
def ifl (s0 : Solver) (ref : Ref) (remove : Lit) (i n : Nat) : List Lit :=
  ((List.range' i (n - i)).map (s0.arena.lit ref)).filter (fun x => x != remove && !vNeg (s0.fixedValue x))

theorem ifl_succ_drop (s0 : Solver) (ref : Ref) (remove : Lit) {i n : Nat} (hi : i < n)
    (h : (s0.arena.lit ref i != remove && !vNeg (s0.fixedValue (s0.arena.lit ref i))) = false) :
    ifl s0 ref remove i n = ifl s0 ref remove (i + 1) n := by
  unfold ifl
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.filter_cons]
  simp only [h]; rfl

theorem ifl_succ (s0 : Solver) (ref : Ref) (remove : Lit) {i n : Nat} (hi : i < n)
    (h : (s0.arena.lit ref i != remove && !vNeg (s0.fixedValue (s0.arena.lit ref i))) = true) :
    ifl s0 ref remove i n = s0.arena.lit ref i :: ifl s0 ref remove (i + 1) n := by
  unfold ifl
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.filter_cons]
  simp only [h]; rfl

theorem ifl_end (s0 : Solver) (ref : Ref) (remove : Lit) {i n : Nat} (hi : ¬ i < n) : ifl s0 ref remove i n = [] := by
  unfold ifl; rw [show n - i = 0 by omega]; rfl

theorem ifl_length_le (s0 : Solver) (ref : Ref) (remove : Lit) (i n : Nat) : (ifl s0 ref remove i n).length ≤ n - i := by
  unfold ifl
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem instFilter_spec (s0 : Solver) (ref : Ref) (remove : Lit) (irr : Bool) (n : Nat)
    (hn : litPos ref n ≤ s0.arena.words.size) :
    ∀ (t : Solver) (i m : Nat), m ≤ i → t.arena.words.size = s0.arena.words.size →
    (∀ k, i ≤ k → k < n → t.arena.lit ref k = s0.arena.lit ref k) → t.asg = s0.asg →
    (t.instFilter ref remove irr i n m).2 = m + (ifl s0 ref remove i n).length ∧
    (t.instFilter ref remove irr i n m).1.arena.words.size = s0.arena.words.size ∧
    (∀ j, (∀ k, m ≤ k → k < (t.instFilter ref remove irr i n m).2 → j ≠ litPos ref k) →
      (t.instFilter ref remove irr i n m).1.arena.words.get! j = t.arena.words.get! j) ∧
    (∀ k (hk : k < (ifl s0 ref remove i n).length),
      (t.instFilter ref remove irr i n m).1.arena.lit ref (m + k) = (ifl s0 ref remove i n)[k]) ∧
    stripAF (t.instFilter ref remove irr i n m).1 = stripAF t ∧
    actF (t.instFilter ref remove irr i n m).1.flags = actF t.flags ∧
    fxS (t.instFilter ref remove irr i n m).1.flags = fxS t.flags := by
  intro t i m
  fun_induction instFilter t ref remove irr i n m with
  | case1 t i m hi lit hrem ih =>
    simp only [dite_eq_ite] at ih
    intro hm hsz hlit hasg
    have hlo : lit = s0.arena.lit ref i := hlit i (Nat.le_refl _) hi
    have hr : lit = remove := by simpa using hrem
    have hd : (s0.arena.lit ref i != remove && !vNeg (s0.fixedValue (s0.arena.lit ref i))) = false := by
      rw [← hlo, hr]; simp
    rw [ifl_succ_drop s0 ref remove hi hd]
    have e : stripAF (if irr = true then t.markRemovedLiteral lit else t) = stripAF t ∧
        (if irr = true then t.markRemovedLiteral lit else t).arena = t.arena ∧
        (if irr = true then t.markRemovedLiteral lit else t).asg = t.asg ∧
        actF (if irr = true then t.markRemovedLiteral lit else t).flags = actF t.flags ∧
        fxS (if irr = true then t.markRemovedLiteral lit else t).flags = fxS t.flags := by
      cases irr
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · have h1 := strip_markRemovedLiteral t lit
        exact ⟨stripAF_of_strip h1, by have := congrArg Solver.arena h1; exact this,
          by have := congrArg Solver.asg h1; exact this, actF_markRemovedLiteral t lit, fxS_markRemovedLiteral t lit⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ih (by omega) (by rw [e2]; exact hsz)
      (fun k hk1 hk2 => by rw [e2]; exact hlit k (by omega) hk2) (by rw [e3]; exact hasg)
    refine ⟨r1, r2, fun j hj => by rw [r3 j hj, e2], r4, r5.trans e1, r6.trans e4, r7.trans e5⟩
  | case2 t i m hi lit hrem hfx t1 t2 ih =>
    intro hm hsz hlit hasg
    have hlo : lit = s0.arena.lit ref i := hlit i (Nat.le_refl _) hi
    have hk' : (s0.arena.lit ref i != remove && !vNeg (s0.fixedValue (s0.arena.lit ref i))) = true := by
      rw [← hlo, ← fixedValue_congr hasg]; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
      exact ⟨by simpa using hrem, by simpa using hfx⟩
    have ht1a : t1.arena = t.arena.setLit ref m lit := rfl
    have ht2 : t2.arena = t1.arena ∧ t2.asg = t1.asg ∧ stripAF t2 = stripAF t1 ∧ actF t2.flags = actF t1.flags ∧
        fxS t2.flags = fxS t1.flags := by
      show (if irr then t1.markAddedLiteral lit else t1).arena = _ ∧ _
      cases irr
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨markAddedLiteral_arena _ _, markAddedLiteral_asg _ _, rfl, actF_markAddedLiteral _ _,
          fxS_markAddedLiteral _ _⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := ht2
    have hmn : litPos ref m < s0.arena.words.size := by
      have := ifl_length_le s0 ref remove i n; unfold litPos at *; omega
    have hsz2 : t2.arena.words.size = s0.arena.words.size := by
      rw [e1, ht1a]; simp [setLit, hsz]
    have hlit2 : ∀ k, i + 1 ≤ k → k < n → t2.arena.lit ref k = s0.arena.lit ref k := by
      intro k hk1 hk2
      rw [e1, ht1a]; unfold Arena.lit Arena.setLit
      rw [U32Vec.get!_set!_ne _ _ _ _ (fun e => by have := litPos_inj e; omega)]
      exact hlit k (by omega) hk2
    have hasg2 : t2.asg = s0.asg := by rw [e2]; exact hasg
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ih (by omega) hsz2 hlit2 hasg2
    rw [ifl_succ s0 ref remove hi hk']
    refine ⟨by rw [r1]; simp; omega, r2, fun j hj => ?_, fun k hk => ?_, r5.trans (e3.trans rfl), r6.trans e4,
      r7.trans e5⟩
    · rw [r3 j (fun k hk1 hk2 => hj k (by omega) hk2), e1, ht1a]
      unfold Arena.setLit
      rw [U32Vec.get!_set!_ne _ _ _ _ (fun e => hj m (Nat.le_refl _) (by rw [r1]; omega) e.symm)]
    · cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        have := r3 (litPos ref m) (fun k hk1 _ e => by have := litPos_inj e; omega)
        unfold Arena.lit; rw [this, e1, ht1a]; unfold Arena.setLit
        rw [U32Vec.get!_set!_self _ _ _ (by rw [hsz]; exact hmn), hlo]; rfl
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [show m + (k + 1) = (m + 1) + k by omega]
        exact r4 k (by simpa using hk)
  | case3 t i m hi lit hrem hfx ih =>
    intro hm hsz hlit hasg
    have hlo : lit = s0.arena.lit ref i := hlit i (Nat.le_refl _) hi
    have hd : (s0.arena.lit ref i != remove && !vNeg (s0.fixedValue (s0.arena.lit ref i))) = false := by
      rw [← hlo, ← fixedValue_congr hasg]; simp at hfx; simp [hfx]
    rw [ifl_succ_drop s0 ref remove hi hd]
    exact ih (by omega) hsz (fun k hk1 hk2 => hlit k (by omega) hk2) hasg
  | case4 t i m hi =>
    intro _ hsz _ _
    rw [ifl_end s0 ref remove hi]
    exact ⟨rfl, hsz, fun _ _ => rfl, fun k hk => absurd hk (by simp), rfl, rfl, rfl⟩


/-! ### The semantics of a conflict after instantiation -/

/-- Every false literal is derivable from the negated decisions. -/
theorem derFalse_negDec {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) :
    ∀ y, t.IsFalse y → t.DerFalse (negDec t t.level.toNat) y := by
  have hs := h.inv
  have hc := hs.core
  suffices H : ∀ n, ∀ y, t.IsFalse y → t.trailL.idxOf (NOT y) = n → t.DerFalse (negDec t t.level.toNat) y from
    fun y hy => H _ y hy rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro y hy hn
  have ht : t.IsTrue (NOT y) := not_true_of_false hc hy
  by_cases h0 : t.lvl y = 0
  · exact .root hy h0
  have hl0 : 0 < t.lvl (NOT y) := by rw [hc.lvlVar]; omega
  have hle := hs.levelOK.trueLe _ ht
  rcases hs.reasons (NOT y) ht hl0 with ⟨hb, hd⟩ | ⟨hb, hante, hrl, _⟩ | ⟨hb, hlive, _, hall, _⟩
  · have hfd := h.dr (NOT y) ht hl0 hb hd
    apply DerFalse.inK
    refine List.mem_map.mpr ⟨t.lvl (NOT y) - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [show t.lvl (NOT y) - 1 + 1 = t.lvl (NOT y) by omega, hfd, NOT_NOT]
  · refine .reason (A := [t.reasonOf (NOT y)]) ⟨ht, hl0, Or.inl ⟨hb, rfl⟩⟩ (fun x hx => ?_)
    simp only [List.mem_singleton] at hx; subst hx
    obtain ⟨hxf, _, hbef⟩ := hante
    have hlt := Before.idx_lt hs (hbef hrl)
    exact ih _ (by rw [← hn]; exact hlt) _ hxf rfl
  · refine .reason (A := (t.clauseL (t.reasonOf (NOT y))).filter (fun x => x != NOT y))
      ⟨ht, hl0, Or.inr ⟨hb, ref_ne_decision hs hlive.1, hlive.1,
        ⟨_, Or.inl ⟨_, hlive, rfl⟩, fun x hx => Or.inr (Or.inl hx)⟩, fun x => ?_⟩⟩ (fun x hx => ?_)
    · simp [List.mem_filter]
    · obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      have hne : x ≠ NOT y := by simpa using hx2
      obtain ⟨hxf, _, hbef⟩ := hall x hx1 hne
      by_cases hx0 : t.lvl x = 0
      · exact .root hxf hx0
      · have hlt := Before.idx_lt hs (hbef (by omega))
        exact ih _ (by rw [← hn]; exact hlt) _ hxf rfl

/-- A conflict implies the negations of the decisions. -/
theorem conflict_negDec {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) {c : CRef}
    (hc : ConflictOK t t c) : Implied Φ (negDec t t.level.toNat) := by
  have hs := h.inv
  refine implied_of_derFalse hs.db hs.binImp hs.roots hs.core.valCons hs.core.lvlVar (hc.implied hs.db)
    (fun y hy => derFalse_negDec h y ?_)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  exact hc.lit_false' (List.mem_range.mp hk)

/-- After a conflict on the instantiated literal `lit` (the decision of the last level), a clause
  containing the negations of the other decisions and the literals of the candidate other than
  `lit` and the root-level false ones is implied. -/
theorem inst_implied {Φ : (Nat → Bool) → Prop} {s0 p : Solver} (h : VB Φ s0 p) {c : CRef} (hc : ConflictOK p p c)
    {cand : Ref} (hcand : p.LiveRef cand) {lit : Lit} {K : List Lit}
    (hn : p.frameDecision.get! p.level.toNat = lit)
    (hK1 : ∀ j, 1 ≤ j → j < p.level.toNat → NOT (p.frameDecision.get! j) ∈ K)
    (hK2 : ∀ y ∈ p.clauseL cand, y ≠ lit → y ∈ K ∨ (p.IsFalse y ∧ p.lvl y = 0)) : Implied Φ K := by
  have hs := h.inv
  intro β hβ
  obtain ⟨x, hx, hv⟩ := conflict_negDec h hc β hβ
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hj' := List.mem_range.mp hj
  by_cases hjn : j + 1 < p.level.toNat
  · exact ⟨_, hK1 (j + 1) (by omega) hjn, hv⟩
  have hjn' : j + 1 = p.level.toNat := by omega
  rw [hjn', hn, litVal_NOT] at hv
  obtain ⟨y, hy, hyv⟩ := hs.db _ (Or.inl ⟨cand, hcand, rfl⟩) β hβ
  have hyl : y ≠ lit := fun e => by rw [e] at hyv; rw [hyv] at hv; simp at hv
  rcases hK2 y hy hyl with hk | ⟨hf, h0⟩
  · exact ⟨y, hk, hyv⟩
  · exfalso
    obtain ⟨z, hz, hzv⟩ := hs.roots (NOT y) (not_true_of_false hs.core hf) (by rw [hs.core.lvlVar]; exact h0) β hβ
    simp only [List.mem_singleton] at hz; subst hz
    rw [litVal_NOT, hyv] at hzv; simp at hzv


/-- With as many levels as sorted literals, the sorted literals are the negated decisions. -/
theorem sorted_negDec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit}
    {conflict : Option CRef} {red : Bool} {u : Solver} (hI : OIn Φ s0 cand sorted INVALID_LIT conflict none red u)
    (hn : u.level.toNat = sorted.size) :
    ∀ y ∈ sorted.toList, ∃ j, 1 ≤ j ∧ j ≤ u.level.toNat ∧ y = NOT (u.frameDecision.get! j) := by
  have hV := hI.vb
  have hM : ∀ x ∈ negDec u u.level.toNat, x ∈ sorted.toList := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hj
    exact hI.ivt rfl (j + 1) (by omega) (by rw [hn]; simp; omega)
  have hnd : (negDec u u.level.toNat).Nodup := by
    apply List.pairwise_map.mpr
    refine List.nodup_range.imp_of_mem (fun {a b} ha hb hab e => hab ?_)
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    have e' : u.frameDecision.get! (a + 1) = u.frameDecision.get! (b + 1) := by
      have := congrArg NOT e; simpa [NOT_NOT] using this
    have l1 := (hV.fd (a + 1) (by omega) (by omega)).2
    have l2 := (hV.fd (b + 1) (by omega) (by omega)).2
    rw [e'] at l1; omega
  intro y hy
  by_cases hyM : y ∈ negDec u u.level.toNat
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hyM
    exact ⟨j + 1, by omega, by have := List.mem_range.mp hj; omega, rfl⟩
  · exfalso
    have hle := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨hyM, hnd⟩)
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact hy; exact hM x hx)
    simp [negDec] at hle; omega

/-- With as many levels as sorted literals, the last sorted literal is false on the last level:
  the sorted literals are the negated decisions of distinct levels, and the others are on lower
  levels. -/
theorem inst_last {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit}
    {conflict : Option CRef} {red : Bool} {u : Solver} (hI : OIn Φ s0 cand sorted INVALID_LIT conflict none red u)
    (hn : u.level.toNat = sorted.size) :
    u.IsFalse sorted.back! ∧ u.lvl sorted.back! = u.level.toNat := by
  have hV := hI.vb
  have hc := hV.inv.core
  have hdec := sorted_negDec hI hn
  have hsz := hI.ssz
  -- every sorted literal is false on the level of its decision
  have hfl : ∀ y ∈ sorted.toList, u.IsFalse y ∧ 1 ≤ u.lvl y ∧ u.lvl y ≤ u.level.toNat ∧
      y = NOT (u.frameDecision.get! (u.lvl y)) := by
    intro y hy
    obtain ⟨j, hj1, hj2, rfl⟩ := hdec y hy
    obtain ⟨t1, t2⟩ := hV.fd j hj1 hj2
    have e : u.lvl (NOT (u.frameDecision.get! j)) = j := by rw [hc.lvlVar]; exact t2
    exact ⟨false_of_not_true hc (by rw [NOT_NOT]; exact t1), by omega, by omega, by rw [e]⟩
  have hne : sorted.toList ≠ [] := by intro e; rw [← Array.length_toList, e] at hsz; simp at hsz
  have hback : sorted.back! = sorted.toList.getLast hne := by
    rw [List.getLast_eq_getElem]
    simp only [Array.back!, Array.length_toList, Array.getElem_toList]
    exact getElem!_pos sorted (sorted.size - 1) (by omega)
  have hmem : sorted.back! ∈ sorted.toList := by rw [hback]; exact List.getLast_mem hne
  obtain ⟨f1, f2, f3, _⟩ := hfl _ hmem
  refine ⟨f1, ?_⟩
  apply Nat.le_antisymm f3
  apply Nat.not_lt.mp
  intro hlt
  -- otherwise every sorted literal is a negated decision below the last level
  have hsub : ∀ y ∈ sorted.toList, y ∈ negDec u (u.level.toNat - 1) := by
    intro y hy
    obtain ⟨g1, g2, g3, g4⟩ := hfl y hy
    have hlow : u.lvl y < u.level.toNat := by
      have hy' := hy
      rw [← List.dropLast_concat_getLast hne] at hy'
      rcases List.mem_append.mp hy' with h | h
      · rw [hn]; exact hI.ilast rfl hn y h
      · simp only [List.mem_singleton] at h; rw [h, ← hback]; exact hlt
    exact List.mem_map.mpr ⟨u.lvl y - 1, List.mem_range.mpr (by omega), by
      rw [show u.lvl y - 1 + 1 = u.lvl y by omega]; exact g4.symm⟩
  have := hI.snd.length_le_of_subset hsub
  rw [negDec_length] at this; simp at this; omega

/-! ### The level of the instantiation -/

set_option linter.deprecated.syntax false in
theorem shrinkable_false (s : Solver) (sorted : Array Lit) (conflict : Bool)
    (h : s.vivifyShrinkable sorted conflict = false) :
    s.clause.size = sorted.size ∨ ∀ l ∈ sorted.toList, s.value l ≠ 0 ∧ (vPos (s.value l) = true → conflict = false) ∧
      (vPos (s.value l) = false → s.reasonIdx (IDX l) = DECISION_REASON) := by
  generalize hr : s.vivifyShrinkable sorted conflict = r at h
  revert h
  unfold vivifyShrinkable at hr
  apply Id.of_wp_run_eq hr
  mvcgen invariants
  · ⇓⟨xs, st⟩ => ⌜(st.1 = none ∧ ∀ l ∈ xs.prefix, s.value l ≠ 0 ∧ (vPos (s.value l) = true → conflict = false) ∧
      (vPos (s.value l) = false → s.reasonIdx (IDX l) = DECISION_REASON)) ∨ (xs.suffix = [] ∧ st.1 = some true)⌝
  case vc1 hsz => left; simpa using hsz
  case vc5 hne pref cur suff hL b cI v hz hp hc hci ih =>
    left; refine ⟨trivial, fun l hl => ?_⟩
    rcases ih with ⟨_, ih⟩ | ⟨hs, _⟩
    · rcases List.mem_append.mp hl with hl | hl
      · exact ih l hl
      · simp at hl; subst hl
        exact ⟨fun e => hz (by simp [v, e]), fun _ => by simpa using hc, fun e => by simp [v] at hp; rw [hp] at e; simp at e⟩
    · simp at hs
  case vc8 hne pref cur suff hL b cI v hz hp idx ha hd ih =>
    left; refine ⟨trivial, fun l hl => ?_⟩
    rcases ih with ⟨_, ih⟩ | ⟨hs, _⟩
    · rcases List.mem_append.mp hl with hl | hl
      · exact ih l hl
      · simp at hl; subst hl
        exact ⟨fun e => hz (by simp [v, e]), fun e => absurd e (by simpa [v] using hp), fun _ => by simpa using hd⟩
    · simp at hs
  case vc9 => left; simp
  case vc10 hne r a ha ih =>
    intro hf
    rcases ih with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [h1] at ha; simp at ha
    · rw [h2] at ha; simp at ha; rw [ha] at hf; exact absurd hf (by decide)
  case vc11 hne r hn ih =>
    right
    rcases ih with ⟨_, h2⟩ | ⟨_, h2⟩
    · simpa using h2
    · rw [h2] at hn; simp at hn
  all_goals (right; simp)

/-- In the instantiation branch the level is the number of sorted literals: the assumptions do
  not exceed it, and the sorted literals are negated decisions of distinct levels. -/
theorem inst_level {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit}
    {conflict : Option CRef} {red : Bool} {u : Solver} (hI : OIn Φ s0 cand sorted INVALID_LIT conflict none red u)
    (hshr : u.vivifyShrinkable sorted conflict.isSome = false) : u.level.toNat = sorted.size := by
  have hV := hI.vb
  have hs := hV.inv
  have hc := hs.core
  apply Nat.le_antisymm (hI.ilev rfl)
  rcases shrinkable_false u sorted conflict.isSome hshr with he | hall
  · obtain ⟨_, hdec⟩ := hI.cdec rfl rfl
    have hsub : ∀ y ∈ u.clause.view, y ∈ negDec u u.level.toNat := by
      intro y hy
      obtain ⟨a1, a2, a3, a4⟩ := hdec y hy
      have hfd := hV.dec_fd (not_true_of_false hc a1) (by rw [hc.lvlVar]; exact a2) a4
      rw [hc.lvlVar] at hfd
      exact List.mem_map.mpr ⟨u.lvl y - 1, List.mem_range.mpr (by omega), by
        rw [show u.lvl y - 1 + 1 = u.lvl y by omega, hfd, NOT_NOT]⟩
    have := (hI.cnd rfl).length_le_of_subset hsub
    rw [negDec_length, U32Vec.length_view] at this; omega
  · have hsub : ∀ y ∈ sorted.toList, y ∈ negDec u u.level.toNat := by
      intro y hy
      obtain ⟨a1, a2, a3⟩ := hall y hy
      have hnt : ¬ u.IsTrue y := by
        intro ht
        have hcn : conflict = none := by
          have := a2 ((vPos_value hc y).mpr ht)
          cases conflict with
          | none => rfl
          | some _ => simp at this
        exact true_not_false hc ht (hI.ifal hcn rfl y hy).1
      have hf : u.IsFalse y := by
        apply Classical.byContradiction; intro hnf
        exact a1 ((value_zero hc y).mpr ⟨hnt, hnf⟩)
      have hr : u.reasonOf (NOT y) = DECISION_REASON := by
        unfold reasonOf; rw [IDX_NOT]
        apply a3
        cases e : vPos (u.value y) with
        | false => rfl
        | true => exact absurd ((vPos_value hc y).mp e) hnt
      have hnt' := not_true_of_false hc hf
      have hle := hs.levelOK.trueLe _ hnt'
      have h0 : 0 < u.lvl y := by
        apply Nat.pos_of_ne_zero; intro e; exact (hI.nroot y hy).1 ⟨hf, e⟩
      have hfd := hV.dec_fd hnt' (by rw [hc.lvlVar]; exact h0) hr
      rw [hc.lvlVar] at hfd hle
      exact List.mem_map.mpr ⟨u.lvl y - 1, List.mem_range.mpr (by omega), by
        rw [show u.lvl y - 1 + 1 = u.lvl y by omega, hfd, NOT_NOT]⟩
    have := hI.snd.length_le_of_subset hsub
    rw [negDec_length] at this; simpa using this

/-! ### The fields kept relative to the state before the outcome -/

/-- The analysis fields of `w` agree with those of `u` (the analysis bits only shrink). -/
structure OKeep (u w : Solver) : Prop where
  bits : BitsShrink w.asg u.asg
  analyzed : w.analyzed = u.analyzed
  marks : w.marks = u.marks
  oor : w.outOfResources = u.outOfResources
  refs : w.refsL = u.refsL
  vars : w.vars = u.vars

theorem OKeep.refl (u : Solver) : OKeep u u := ⟨BitsShrink.refl _, rfl, rfl, rfl, rfl, rfl⟩

theorem OKeep.trans {u v w : Solver} (h1 : OKeep u v) (h2 : OKeep v w) : OKeep u w :=
  ⟨h1.bits.trans h2.bits, h2.analyzed.trans h1.analyzed, h2.marks.trans h1.marks, h2.oor.trans h1.oor,
    h2.refs.trans h1.refs, h2.vars.trans h1.vars⟩

theorem OKeep.backtrack {t : Solver} {L : UInt32} (hB : BR t (t.backtrackWithoutUpdatingPhases L) L) :
    OKeep t (t.backtrackWithoutUpdatingPhases L) := by
  have hba := backtrack_anaSide t L
  simp only [anaSide, Prod.mk.injEq] at hba
  exact ⟨fun j => Or.inl (by rw [hB.bits]), hba.2.1, hB.marks, (backtrack_oor_refs t L).1,
    by unfold refsL; rw [hB.arena], backtrack_vars t L⟩

theorem OKeep.assume {t u : Solver} {lit : Lit} (hA : AR t u lit) : OKeep t u :=
  ⟨hA.bits, hA.analyzed, hA.marks, hA.outOfResources, by unfold refsL; rw [hA.arena], Flg.vars hA.flg⟩

theorem OKeep.propagate {t u : Solver} {cand : Ref} {c : Option CRef} (hP : PR t u cand c) : OKeep t u :=
  ⟨hP.bits, hP.analyzed, hP.marks, hP.outOfResources, hP.db.refs, Flg.vars hP.flg⟩

theorem OKeep.keepA {t u : Solver} (hK : KeepA t u) : OKeep t u := by
  have hana := hK.ana
  simp only [anaSide, Prod.mk.injEq] at hana
  exact ⟨by rw [hK.asg]; exact BitsShrink.refl _, hana.2.1, hK.marks, hana.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hK.refs, by have := flg_of_anaSide hK.ana; exact Flg.vars this⟩

/-- A vivification state with the analysis of `u` and a complete propagation is an outcome. -/
theorem OIn.out {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit} {implied : Lit}
    {conflict : Option CRef} {subsuming : Option CRef} {red : Bool} {u : Solver} {cin : Bool}
    (hI : OIn Φ s0 cand sorted implied conflict subsuming red u) {w : Solver} (hV : VB Φ s0 w) (hK : OKeep u w)
    (hp : w.propagate = w.trailL.length) (res : Bool) (c : Option CRef) (hc : c.isSome = true → u.level ≠ 0)
    (hF : OFrame cand u w) (hW : ∀ r, u.LiveRef r → r ≠ cand → u.OWB r (u.owBound cin) → w.OW r) :
    OOut Φ s0 cand u.level cin u (w, res, c) :=
  ⟨hc, Or.inr ⟨hV, hI.ana.shrink hK.bits hK.analyzed, oth_shrink hI.oth hK.bits,
    hI.marks.congr hK.marks hK.vars, by rw [hK.oor]; exact hI.oor, hK.refs, Or.inl hp, hF,
    fun r hr hne hu => hW r hr hne hu _⟩⟩

theorem OWB.level_of_bound {t : Solver} {r : Ref} {b : Bool} (h : t.OWB r (t.owBound b)) :
    t.OWB r t.level.toNat :=
  h.mono (by unfold owBound; split <;> omega)


/-! ### Backtracking one level, assuming the last literal and propagating -/

/-- The state after backtracking one level, assuming `lit` instead and propagating. -/
theorem inst_pre {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit}
    {conflict : Option CRef} {red : Bool} {u : Solver} (hI : OIn Φ s0 cand sorted INVALID_LIT conflict none red u)
    (hlv : 2 < u.level.toNat) {lit : Lit} (hlit : lit ∈ sorted.toList)
    (hun : (u.backtrackWithoutUpdatingPhases (u.level - 1)).value lit = 0) {p : Solver} {c : Option CRef}
    (hp : ((u.backtrackWithoutUpdatingPhases (u.level - 1)).internalAssume lit).probingPropagateG (some cand) true = (p, c)) :
    VB Φ s0 p ∧ OKeep u p ∧ NRc cand p ∧ DBS u p ∧ p.level = u.level ∧
    (∀ j, j < u.level.toNat → p.frameDecision.get! j = u.frameDecision.get! j) ∧
    p.frameDecision.get! u.level.toNat = lit ∧
    (∀ y, u.IsFalse y → u.lvl y = 0 → p.IsFalse y ∧ p.lvl y = 0) ∧
    (c = none → p.propagate = p.trailL.length) ∧ (∀ x, c = some x → ConflictOK p p x) ∧
    (∀ y, p.RootTrue y → u.RootTrue y) ∧
    (∀ r, u.LiveRef r → r ≠ cand → u.OWB r u.level.toNat → p.OWB r p.level.toNat) := by
  have hV := hI.vb
  have hs := hV.inv
  have hL : (u.level - 1).toNat = u.level.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp
  have hlt : (u.level - 1).toNat < u.level.toNat := by omega
  obtain ⟨hVb, hB⟩ := hV.backtrack_lt hlt
  have hnb := hI.nr.backtrack hB
  have hKb := OKeep.backtrack hB
  have hba := backtrack_anaSide u (u.level - 1)
  simp only [anaSide, Prod.mk.injEq] at hba
  generalize hb : u.backtrackWithoutUpdatingPhases (u.level - 1) = b at hVb hB hnb hKb hba hun hp
  obtain ⟨hlc, hlv', _⟩ := hI.lit_db hlit
  have hvars : b.vars = u.vars := hba.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlb : b.ValidLit lit := by unfold ValidLit at *; rw [hvars]; exact hlv'
  have hun' := (value_zero hVb.inv.core lit).mp hun
  have hliveb : b.LiveRef cand := by unfold LiveRef refsL; rw [hB.arena]; exact hI.live
  have hlcb : lit ∈ b.clauseL cand := by unfold clauseL; rw [hB.arena]; exact hlc
  have hnvb := hVb.act.nv (Or.inl ⟨cand, hliveb, rfl⟩) hlcb hlb
  obtain ⟨hVa, hA⟩ := hVb.assume hB.prop hlb hun' hnvb
  have hna := hnb.assume hVb.inv hliveb.1 hlb hun' hA
  have hblv : b.level.toNat = u.level.toNat - 1 := by rw [hB.level, hL]
  have hal : (b.internalAssume lit).level.toNat = u.level.toNat := by
    rw [hA.level, UInt32.toNat_add]; have := hs.level_small; simp; omega
  have hla : (b.internalAssume lit).level ≠ 0 := fun e => by rw [e] at hal; simp at hal; omega
  obtain ⟨hVp, hP⟩ := hVa.propagate cand hla
  have hnp := hna.propagate hP
  have hKp := OKeep.propagate hP
  have hDp := DBS.of_dbrel hP.db
  have hrF : ∀ y, b.IsFalse y → b.lvl y = 0 →
      ((b.internalAssume lit).probingPropagateG (some cand) true).1.IsFalse y ∧
      ((b.internalAssume lit).probingPropagateG (some cand) true).1.lvl y = 0 := by
    intro y h1 h2
    have ht := not_true_of_false hVb.inv.core h1
    have hta : (b.internalAssume lit).IsTrue (NOT y) := (hA.isTrue _).mpr (Or.inr ht)
    have hla' : (b.internalAssume lit).lvl (NOT y) = b.lvl (NOT y) := hA.lvlOld _ ht
    obtain ⟨p1, p2⟩ := hP.db.persist _ hta
    refine ⟨false_of_not_true hVp.inv.core p1, ?_⟩
    rw [← hVp.inv.core.lvlVar, p2, hla', hVb.inv.core.lvlVar, h2]
  have hpl : ((b.internalAssume lit).probingPropagateG (some cand) true).1.level = u.level := by
    rw [hP.level]; exact UInt32.toNat_inj.mp hal
  have hfd : ∀ j, j < u.level.toNat →
      ((b.internalAssume lit).probingPropagateG (some cand) true).1.frameDecision.get! j = u.frameDecision.get! j := by
    intro j hj
    rw [hP.frameDecision, hA.fdOld j (by omega), hB.fd j (by omega)]
  have hfdn : ((b.internalAssume lit).probingPropagateG (some cand) true).1.frameDecision.get! u.level.toNat = lit := by
    rw [hP.frameDecision, show u.level.toNat = b.level.toNat + 1 by omega, hA.fdNew]
  rw [hp] at hVp hP hnp hKp hDp hrF hpl hfd hfdn
  refine ⟨hVp, hKb.trans ((OKeep.assume hA).trans hKp), hnp,
    (DBS.of_eq hB.arena hB.watches).trans ((DBS.of_eq hA.arena hA.watches).trans hDp), hpl, hfd, hfdn,
    fun y h1 h2 => ?_, hP.done, fun x hx => (hP.conf x hx).1,
    fun y hy => hB.rootTrue (hA.rootTrue (hP.rootTrue hla hy)), fun r hr hne hu => ?_⟩
  · have ht := not_true_of_false hs.core h1
    have hk := hB.keep (NOT y) ht (by rw [hs.core.lvlVar, h2]; exact Nat.zero_le _)
    have eL : b.lvl = u.lvl := by funext z; simp [lvl, hB.aLevel]
    exact hrF y (false_of_not_true hVb.inv.core hk) (by rw [eL]; exact h2)
  · have hbw := hu.backtrack hB hlt hs.core hVb.inv.core hVb.inv.levelOK
    have hra : (b.internalAssume lit).LiveRef r := by unfold LiveRef refsL at hr ⊢; rw [hA.arena, hB.arena]; exact hr
    have := (assume_prop_ow hVb hVa hA hVp hP hra hne hbw).1
    have e : p.level.toNat = b.level.toNat + 1 := by rw [hpl]; omega
    rw [e]; exact this


/-! ### Large strengthening after instantiation -/

/-- The literal loop of `large_strengthen_after_instantiation` on the unwatched candidate. -/
def ilR (s : Solver) (c : Ref) (remove : Lit) : Solver × Nat :=
  (s.vivifyUnwatchClause c).instFilter c remove (!(s.vivifyUnwatchClause c).arena.redundant c) 0
    ((s.vivifyUnwatchClause c).arena.size c).toNat 0

/-- `large_strengthen_after_instantiation` before backtracking and watching. -/
def ilP (s : Solver) (c : Ref) (remove : Lit) : Solver :=
  vlTail (ilR s c remove).1 c (!(s.vivifyUnwatchClause c).arena.redundant c)
    ((s.vivifyUnwatchClause c).arena.size c).toNat (ilR s c remove).2

theorem largeStrengthen_eq (s : Solver) (c : Ref) (remove : Lit) :
    s.largeStrengthenAfterInstantiation c remove =
      ((ilP s c remove).backtrackWithoutUpdatingPhases ((ilP s c remove).level - 2)).vivifyWatchClause c := rfl

theorem ifl_eq (p : Solver) (ref : Ref) (remove : Lit) :
    ifl p ref remove 0 (p.arena.size ref).toNat =
      (p.clauseL ref).filter (fun x => x != remove && !vNeg (p.fixedValue x)) := by
  unfold ifl; rw [clauseL_eq_litsL]; unfold Arena.litsL; rw [List.range_eq_range']; simp

/-- The state of `large_strengthen_after_instantiation` before backtracking. -/
theorem ilP_spec {Φ : (Nat → Bool) → Prop} {p : Solver} (hs : SInv Φ p) {cand : Ref} (hc : p.LiveRef cand)
    {remove : Lit} (hrem : remove ∈ p.clauseL cand) :
    (ilR p cand remove).2 = (ifl p cand remove 0 (p.arena.size cand).toNat).length ∧
    (ilR p cand remove).2 < (p.arena.size cand).toNat ∧
    ilP p cand remove = { p with arena := (ilP p cand remove).arena, watches := (ilP p cand remove).watches, flags := (ilP p cand remove).flags, stats := (ilP p cand remove).stats } ∧
    (∀ l, ({ p with watches := (ilP p cand remove).watches } : Solver).entries l = (p.entries l).filter (keepRef cand)) ∧
    (∀ l, WordsOK (({ p with watches := (ilP p cand remove).watches } : Solver).watchesOf l).data.toList) ∧
    (ilP p cand remove).watches.size = p.watches.size ∧ actF (ilP p cand remove).flags = actF p.flags ∧
    fxS (ilP p cand remove).flags = fxS p.flags ∧ (ilP p cand remove).arena.Layout ∧
    (ilP p cand remove).arena.chain 0 (ilP p cand remove).arena.sizeWards = p.arena.chain 0 p.arena.sizeWards ∧
    (∀ x ∈ p.refsL, x ≠ cand → (ilP p cand remove).arena.word0 x = p.arena.word0 x ∧
      (ilP p cand remove).arena.size x = p.arena.size x ∧ (ilP p cand remove).arena.litsL x = p.arena.litsL x ∧
      (ilP p cand remove).arena.searched x = p.arena.searched x) ∧
    (ilP p cand remove).arena.garbage cand = p.arena.garbage cand ∧
    (ilP p cand remove).arena.redundant cand = p.arena.redundant cand ∧
    (ilP p cand remove).arena.litsL cand = ifl p cand remove 0 (p.arena.size cand).toNat ∧
    (ilP p cand remove).arena.searched cand = 2 ∧
    (ilP p cand remove).arena.reason cand = p.arena.reason cand := by
  have hW := hs.ws
  have hl := hs.layout
  have hR : cand ∈ p.arena.chain 0 p.arena.sizeWards := hc.1
  obtain ⟨U0, _, _, _⟩ := vivifyUnwatch_spec hW hl hc
  have hbnd := hl.mem_bounds hR
  have hfit := fits_ext' p.arena cand
  have hsle := size_le_ext p.arena cand
  have hws := hl.mult4
  have hN : litPos cand (p.arena.size cand).toNat ≤ p.arena.words.size := by unfold litPos base at *; omega
  have e1a : (p.vivifyUnwatchClause cand).arena = p.arena := by rw [U0]
  have e1g : (p.vivifyUnwatchClause cand).asg = p.asg := by rw [U0]
  have e1f : (p.vivifyUnwatchClause cand).flags = p.flags := by rw [U0]
  have eN : ((p.vivifyUnwatchClause cand).arena.size cand).toNat = (p.arena.size cand).toNat := by rw [e1a]
  have eifl : ifl (p.vivifyUnwatchClause cand) cand remove 0 ((p.vivifyUnwatchClause cand).arena.size cand).toNat =
      ifl p cand remove 0 (p.arena.size cand).toNat := by rw [eN, U0]; rfl
  have hlen : (ifl p cand remove 0 (p.arena.size cand).toNat).length < (p.arena.size cand).toNat := by
    rw [ifl_eq]
    have := (List.length_filter_lt_length_iff_exists (p := fun x => x != remove && !vNeg (p.fixedValue x))).mpr
      ⟨remove, hrem, by simp⟩
    rw [clauseL_eq_litsL, length_litsL] at this; exact this
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := instFilter_spec (p.vivifyUnwatchClause cand) cand remove
    (!(p.vivifyUnwatchClause cand).arena.redundant cand) ((p.vivifyUnwatchClause cand).arena.size cand).toNat
    (by rw [eN, e1a]; exact hN)
    (p.vivifyUnwatchClause cand) 0 0 (Nat.le_refl _) rfl (fun _ _ _ => by rw [e1a]) rfl
  have hRe : (p.vivifyUnwatchClause cand).instFilter cand remove (!(p.vivifyUnwatchClause cand).arena.redundant cand)
      0 ((p.vivifyUnwatchClause cand).arena.size cand).toNat 0 = ilR p cand remove := rfl
  rw [hRe] at r1 r2 r3 r4 r5 r6 r7
  rw [eifl] at r1 r4
  simp only [Nat.zero_add] at r1 r4
  have hm : (ilR p cand remove).2 = (ifl p cand remove 0 (p.arena.size cand).toNat).length := r1
  have hmlt : (ilR p cand remove).2 < (p.arena.size cand).toNat := by rw [hm]; exact hlen
  -- the facts on the literal loop
  have hout : ∀ j, (∀ k, k < (ilR p cand remove).2 → j ≠ litPos cand k) →
      (ilR p cand remove).1.arena.words.get! j = p.arena.words.get! j := by
    intro j hj; rw [r3 j (fun k _ hk => hj k hk), e1a]
  have d3 : Diff p.arena (ilR p cand remove).1.arena cand (p.arena.size cand).toNat :=
    ⟨r2.trans (by rw [e1a]), fun j hj => hout j (fun k hk e => by subst e; rcases hj with hj | hj <;> unfold litPos base at * <;> omega)⟩
  have w3 : (ilR p cand remove).1.arena.word0 cand = p.arena.word0 cand :=
    hout _ (fun k _ e => by unfold litPos base at e; omega)
  have l3 : ∀ k, (ilR p cand remove).1.arena.lit cand k =
      if k < (ilR p cand remove).2 then (ifl p cand remove 0 (p.arena.size cand).toNat).getD k 0
      else p.arena.lit cand k := by
    intro k
    split
    · rename_i hk
      rw [hm] at hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact r4 k hk
    · rename_i hk
      unfold Arena.lit; exact hout _ (fun k' hk' e => by have := litPos_inj e; omega)
  obtain ⟨T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13⟩ := vlTail_spec hs hc
    (!p.arena.redundant cand) _ hmlt r5 (by rw [r6, e1f]) (by rw [r7, e1f]) d3 w3 l3
    (P := ilP p cand remove) (by unfold ilP; rw [e1a])
  refine ⟨hm, hmlt, T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, ?_, T12, T13⟩
  rw [T11]
  apply List.ext_getElem (by simp [hm])
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]


/-- The literals of the candidate after the instantiated conflict: the negated decisions of the
  levels below the last and root-level false literals. -/
theorem inst_lits {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit}
    {conflict : Option CRef} {red : Bool} {u : Solver} (hI : OIn Φ s0 cand sorted INVALID_LIT conflict none red u)
    (hsz : u.level.toNat = sorted.size) {lit : Lit} (hlit : lit ∈ sorted.toList) (hll : u.lvl lit = u.level.toNat)
    {p : Solver} (hVp : VB Φ s0 p) (hD : DBS u p) (hpl : p.level = u.level)
    (hfd : ∀ j, j < u.level.toNat → p.frameDecision.get! j = u.frameDecision.get! j)
    (hfdn : p.frameDecision.get! u.level.toNat = lit)
    (hrF : ∀ y, u.IsFalse y → u.lvl y = 0 → p.IsFalse y ∧ p.lvl y = 0) :
    (∀ j, 1 ≤ j → j < u.level.toNat → NOT (p.frameDecision.get! j) ∈ p.clauseL cand ∧
      NOT (p.frameDecision.get! j) ≠ lit ∧ p.IsFalse (NOT (p.frameDecision.get! j)) ∧
      p.lvl (NOT (p.frameDecision.get! j)) = j) ∧
    (∀ y ∈ p.clauseL cand, y ≠ lit → (∃ j, 1 ≤ j ∧ j < u.level.toNat ∧ y = NOT (p.frameDecision.get! j)) ∨
      (p.IsFalse y ∧ p.lvl y = 0)) := by
  have hV := hI.vb
  have hc := hVp.inv.core
  have hperm := hD.perm cand hI.live
  have hdec := sorted_negDec hI hsz
  have hpn : p.level.toNat = u.level.toNat := by rw [hpl]
  have hlp : p.lvl lit = u.level.toNat := by
    have := (hVp.fd u.level.toNat (by have := hI.ssz; omega) (by omega)).2; rw [hfdn] at this; exact this
  -- the instantiated literal is the negated decision of the last level
  have hlitd : lit = NOT (u.frameDecision.get! u.level.toNat) := by
    obtain ⟨j, hj1, hj2, e⟩ := hdec lit hlit
    have := (hV.fd j hj1 hj2).2
    rw [e, hV.inv.core.lvlVar, this] at hll
    rw [e, hll]
  refine ⟨fun j hj1 hj2 => ?_, fun y hy hyl => ?_⟩
  · obtain ⟨t1, t2⟩ := hVp.fd j hj1 (by omega)
    have hm : NOT (u.frameDecision.get! j) ∈ sorted.toList := hI.ivt rfl j hj1 (by rw [← hsz]; simp; omega)
    rw [hfd j hj2]
    rw [hfd j hj2] at t1 t2
    refine ⟨hperm.mem_iff.mpr (hI.sub _ hm), fun e => ?_, false_of_not_true hc (by rw [NOT_NOT]; exact t1),
      by rw [hc.lvlVar]; exact t2⟩
    have := hc.lvlVar (u.frameDecision.get! j)
    rw [e, hlp, t2] at this; omega
  · rcases hI.cov y (hperm.mem_iff.mp hy) with hs | ⟨h1, h2⟩
    · obtain ⟨j, hj1, hj2, e⟩ := hdec y hs
      by_cases hjn : j = u.level.toNat
      · exact absurd (by rw [e, hjn, ← hlitd]) hyl
      · exact Or.inl ⟨j, hj1, by omega, by rw [hfd j (by omega)]; exact e⟩
    · exact Or.inr (hrF y h1 h2)


theorem NRc.congr {cand : Ref} {t u : Solver} (h : NRc cand t) (ha : u.asg = t.asg) : NRc cand u := by
  have eT : u.IsTrue = t.IsTrue := by funext l; simp [IsTrue, ha]
  have eL : u.lvl = t.lvl := by funext l; simp [lvl, ha]
  have eB : u.binOf = t.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, ha]
  have eR : u.reasonOf = t.reasonOf := by funext l; simp [reasonOf, reasonIdx, ha]
  intro l hl h0 hb
  rw [eT] at hl; rw [eL] at h0; rw [eB] at hb; rw [eR]
  exact h l hl h0 hb

/-- Large strengthening after the instantiated conflict. -/
theorem instLarge_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit}
    {conflict : Option CRef} {red : Bool} {u : Solver} {cin : Bool}
    (hI : OIn Φ s0 cand sorted INVALID_LIT conflict none red u)
    (hsz : u.level.toNat = sorted.size) {lit : Lit} (hlit : lit ∈ sorted.toList) (hll : u.lvl lit = u.level.toNat)
    {p : Solver} (hVp : VB Φ s0 p) (hKp : OKeep u p) (hnp : NRc cand p) (hD : DBS u p) (hpl : p.level = u.level)
    (hfd : ∀ j, j < u.level.toNat → p.frameDecision.get! j = u.frameDecision.get! j)
    (hfdn : p.frameDecision.get! u.level.toNat = lit)
    (hrF : ∀ y, u.IsFalse y → u.lvl y = 0 → p.IsFalse y ∧ p.lvl y = 0)
    {x : CRef} (hconf : ConflictOK p p x) (h4 : 3 < u.level.toNat) (hrT : ∀ y, p.RootTrue y → u.RootTrue y)
    (hOW : ∀ r, u.LiveRef r → r ≠ cand → u.OWB r (u.owBound cin) → p.OWB r p.level.toNat) :
    OOut Φ s0 cand u.level cin u (p.largeStrengthenAfterInstantiation cand lit, true, some x) := by
  have hs := hVp.inv
  have hc := hs.core
  have hlv0 : u.level ≠ 0 := fun e => by rw [e] at h4; simp at h4
  have hpn : p.level.toNat = u.level.toNat := by rw [hpl]
  have hliveP : p.LiveRef cand := (hD.live cand).mpr hI.live
  obtain ⟨Q1, Q2⟩ := inst_lits hI hsz hlit hll hVp hD hpl hfd hfdn hrF
  have hrem : lit ∈ p.clauseL cand := (hD.perm cand hI.live).mem_iff.mpr (hI.sub lit hlit)
  obtain ⟨L0, _, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15⟩ := ilP_spec hs hliveP hrem
  rw [largeStrengthen_eq]
  have hPl : (ilP p cand lit).level = p.level := by rw [L2]
  rw [hPl, L2, backtrack_comm]
  have hLv : (p.level - 2).toNat = p.level.toNat - 2 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp
  obtain ⟨hVb, hB⟩ := hVp.backtrack_lt (L := p.level - 2) (by omega)
  have hnb := hnp.backtrack hB
  have hKb := OKeep.backtrack hB
  have hbf := backtrack_flags p (p.level - 2)
  -- the strengthened clause
  have hmemK : ∀ y, y ∈ ifl p cand lit 0 (p.arena.size cand).toNat ↔
      y ∈ p.clauseL cand ∧ y ≠ lit ∧ ¬ (p.IsFalse y ∧ p.lvl y = 0) := by
    intro y
    rw [ifl_eq, List.mem_filter, ← fixedNeg hc]
    simp
  have hK1 : ∀ j, 1 ≤ j → j < p.level.toNat →
      NOT (p.frameDecision.get! j) ∈ ifl p cand lit 0 (p.arena.size cand).toNat := by
    intro j hj1 hj2
    obtain ⟨k1, k2, _, k4⟩ := Q1 j hj1 (by omega)
    exact (hmemK _).mpr ⟨k1, k2, fun h => by rw [k4] at h; omega⟩
  -- the strengthened clause stays large
  have h2 : ¬ (ilR p cand lit).2 ≤ 2 := by
    rw [L0]
    have := (negDec_nodup hVp (n := p.level.toNat - 1) (by omega)).length_le_of_subset (fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      have := List.mem_range.mp hj
      exact hK1 (j + 1) (by omega) (by omega))
    rw [negDec_length] at this; omega
  have hNimp : Implied Φ (ifl p cand lit 0 (p.arena.size cand).toNat) := by
    refine inst_implied hVp hconf hliveP (lit := lit) (by rw [hpn]; exact hfdn) hK1 (fun y hy hyl => ?_)
    rcases Q2 y hy hyl with ⟨j, hj1, hj2, rfl⟩ | h
    · exact Or.inl (hK1 j hj1 (by omega))
    · exact Or.inr h
  have hnd : (ifl p cand lit 0 (p.arena.size cand).toNat).Nodup := by
    rw [ifl_eq]; exact (hs.ws.live cand hliveP).2.1.filter _
  have eLb : (p.backtrackWithoutUpdatingPhases (p.level - 2)).lvl = p.lvl := by funext z; simp [lvl, hB.aLevel]
  have hbent : ∀ l, (p.backtrackWithoutUpdatingPhases (p.level - 2)).entries l = p.entries l := by
    intro l; unfold Solver.entries watchesOf; rw [hB.watches]
  have hbcl : (p.backtrackWithoutUpdatingPhases (p.level - 2)).clauseL cand = p.clauseL cand := by
    unfold clauseL; rw [hB.arena]
  have hbrefs : (p.backtrackWithoutUpdatingPhases (p.level - 2)).refsL = p.refsL := by unfold refsL; rw [hB.arena]
  have hlive : (p.backtrackWithoutUpdatingPhases (p.level - 2)).LiveRef cand := by
    unfold LiveRef refsL; rw [hB.arena]; exact hliveP
  obtain ⟨R1, R2, R3, R4, R5⟩ := VB.rewatch hVb hlive hnb (S := (ilP p cand lit).stats)
    (N := ifl p cand lit 0 (p.arena.size cand).toNat) L8 (by rw [L9, hB.arena])
    (fun y hy hne => by rw [hB.arena]; rw [hbrefs] at hy; exact L10 y hy hne) (by rw [L11, hB.arena])
    (by rw [L12, hB.arena]) (by rw [L15, hB.arena]) L13 (by rw [← L0]; omega) L14 hnd
    (fun y hy => by rw [hbcl]; exact ((hmemK y).mp hy).1)
    (fun y hy hf => ((hmemK y).mp hy).2.2
      ⟨false_of_not_true hc (hB.trueTo _ (not_true_of_false hVb.inv.core hf.1)), by rw [← eLb]; exact hf.2⟩)
    hNimp (fun l => by rw [hbent]; exact L3 l) (fun l => L4 l) (by rw [L5, hB.watches]) (by rw [L6, hbf])
    (by rw [L7, hbf])
  refine hI.out R1 (hKp.trans (hKb.trans (OKeep.keepA R2))) ?_ true (some x) (fun _ => hlv0) ?_ (fun r hr hne hu => ?_)
  · rw [R2.propagate]; unfold trailL; rw [R2.asg]; exact hB.prop
  · refine OFrame.of_live ((R4 cand).mpr hlive).1 (fun r hr _ => (R4 r).mpr ?_) (fun y hy => ?_)
      (fun y hy => hrT y (hB.rootTrue ((rootTrue_congr R2.asg y).mp hy))) hI.nrt
    · have := (hD.live r).mpr hr; unfold LiveRef refsL at this ⊢; rw [hB.arena]; exact this
    · exact (hD.perm cand hI.live).mem_iff.mp ((hmemK y).mp (R3.mem_iff.mp hy)).1
  · have hb := (hOW r hr hne hu).backtrack hB (by omega) hs.core hVb.inv.core hVb.inv.levelOK
    exact hb.congr R2.asg (R5 r (by rw [hbrefs]; exact ((hD.live r).mpr hr).1) hne)


theorem push2_spec (c : U32Vec) (a b : UInt32) :
    ((c.clear.push a).push b).size = 2 ∧ ((c.clear.push a).push b).get! 0 = a ∧
    ((c.clear.push a).push b).get! 1 = b := by
  have hv : ((c.clear.push a).push b).view = [a, b] := by
    rw [U32Vec.view_push, U32Vec.view_push]
    have : c.clear.view = [] := by simp [U32Vec.clear, U32Vec.view_shrink]
    rw [this]; rfl
  have hs : ((c.clear.push a).push b).size = 2 := by rw [← U32Vec.length_view, hv]; rfl
  refine ⟨hs, ?_, ?_⟩
  · rw [U32Vec.get!_eq_view, hv]; rfl
  · rw [U32Vec.get!_eq_view, hv]; rfl

/-- Binary strengthening after the instantiated conflict (on level three). -/
theorem instBinary_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit}
    {conflict : Option CRef} {red : Bool} {u : Solver} {cin : Bool}
    (hI : OIn Φ s0 cand sorted INVALID_LIT conflict none red u)
    (hsz : u.level.toNat = sorted.size) {lit : Lit} (hlit : lit ∈ sorted.toList) (hll : u.lvl lit = u.level.toNat)
    {p : Solver} (hVp : VB Φ s0 p) (hKp : OKeep u p) (hnp : NRc cand p) (hD : DBS u p) (hpl : p.level = u.level)
    (hfd : ∀ j, j < u.level.toNat → p.frameDecision.get! j = u.frameDecision.get! j)
    (hfdn : p.frameDecision.get! u.level.toNat = lit)
    (hrF : ∀ y, u.IsFalse y → u.lvl y = 0 → p.IsFalse y ∧ p.lvl y = 0)
    {x : CRef} (hconf : ConflictOK p p x) (h3 : u.level.toNat = 3)
    (hOW : ∀ r, u.LiveRef r → r ≠ cand → u.OWB r (u.owBound cin) → p.OWB r p.level.toNat) :
    OOut Φ s0 cand u.level cin u (p.binaryStrengthenAfterInstantiation cand lit, true, some x) := by
  have hs := hVp.inv
  have hc := hs.core
  have hlv0 : u.level ≠ 0 := fun e => by rw [e] at h3; simp at h3
  have hpn : p.level.toNat = u.level.toNat := by rw [hpl]
  have hliveP : p.LiveRef cand := (hD.live cand).mpr hI.live
  obtain ⟨Q1, Q2⟩ := inst_lits hI hsz hlit hll hVp hD hpl hfd hfdn hrF
  unfold binaryStrengthenAfterInstantiation
  dsimp only
  generalize hO : (p.arena.lits cand).filter (fun l => l != lit && p.level' l != 0) = O
  have hOl : O.toList = (p.clauseL cand).filter (fun l => l != lit && p.level' l != 0) := by
    rw [← hO, Array.toList_filter, lits_toList]; rfl
  have hmem : ∀ y, y ∈ O.toList ↔ y ∈ p.clauseL cand ∧ y ≠ lit ∧ p.lvl y ≠ 0 := by
    intro y; rw [hOl, List.mem_filter]
    have := level'_zero p y
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; rw [this]
  have hnd : O.toList.Nodup := by rw [hOl]; exact (hs.ws.live cand hliveP).2.1.filter _
  -- exactly the negations of the first two decisions remain
  have hO2' : O.size = 2 := by
    have hN := negDec_nodup hVp (n := 2) (by omega)
    have hsub1 : ∀ y ∈ negDec p 2, y ∈ O.toList := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      have := List.mem_range.mp hj
      obtain ⟨k1, k2, _, k4⟩ := Q1 (j + 1) (by omega) (by omega)
      exact (hmem _).mpr ⟨k1, k2, by rw [k4]; omega⟩
    have hsub2 : ∀ y ∈ O.toList, y ∈ negDec p 2 := by
      intro y hy
      obtain ⟨hy1, hy2, hy3⟩ := (hmem y).mp hy
      rcases Q2 y hy1 hy2 with ⟨j, hj1, hj2, rfl⟩ | ⟨_, h0⟩
      · exact List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), by
          rw [show j - 1 + 1 = j by omega]⟩
      · exact absurd h0 hy3
    have a1 := hN.length_le_of_subset hsub1
    have a2 := hnd.length_le_of_subset hsub2
    rw [negDec_length] at a1 a2
    simp at a1 a2; omega
  have hOs : O.toList.length = 2 := by simp [hO2']
  obtain ⟨a, b, hab⟩ : ∃ a b, O.toList = [a, b] := by
    match O.toList, hOs with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have e0 : O[0]! = a := by
    rw [getElem!_pos O 0 (by omega), ← Array.getElem_toList]; simp [hab]
  have e1 : O[1]! = b := by
    rw [getElem!_pos O 1 (by omega), ← Array.getElem_toList]; simp [hab]
  rw [e0, e1]
  have ha : a ∈ O.toList := by rw [hab]; simp
  have hb : b ∈ O.toList := by rw [hab]; simp
  have hne : a ≠ b := by rw [hab] at hnd; simpa using hnd
  -- the strengthened clause is implied
  have himp : Implied Φ [a, b] := by
    rw [← hab]
    refine inst_implied hVp hconf hliveP (lit := lit) (by rw [hpn]; exact hfdn) (fun j hj1 hj2 => ?_)
      (fun y hy hyl => ?_)
    · obtain ⟨k1, k2, _, k4⟩ := Q1 j hj1 (by omega)
      exact (hmem _).mpr ⟨k1, k2, by rw [k4]; omega⟩
    · rcases Q2 y hy hyl with ⟨j, hj1, hj2, rfl⟩ | h
      · obtain ⟨k1, k2, _, k4⟩ := Q1 j hj1 hj2
        exact Or.inl ((hmem _).mpr ⟨k1, k2, by rw [k4]; omega⟩)
      · exact Or.inr h
  obtain ⟨ha1, _, ha3⟩ := (hmem a).mp ha
  obtain ⟨hb1, _, hb3⟩ := (hmem b).mp hb
  have hval : ∀ y ∈ p.clauseL cand, p.ValidLit y := (hs.ws.live cand hliveP).2.2.2.2.2.2
  -- the state with the new clause
  obtain ⟨hC1, hC2, hC3⟩ := push2_spec p.clause a b
  generalize hCe : (p.clause.clear.push a).push b = C at hC1 hC2 hC3
  have hVp' : VB Φ s0 { p with clause := C } := hVp.of_af (af_with_ac p p.analyzed C) rfl rfl
  have hnew : (if ({ p with clause := C } : Solver).arena.redundant cand = true then
      (({ p with clause := C } : Solver).newRedundantClause 1).2 else ({ p with clause := C } : Solver).newIrredundantClause.2) =
      ({ p with clause := C } : Solver).newBinaryClauseAux false true a b := by
    split <;> simp [newRedundantClause, newIrredundantClause, newClause, hC1, hC2, hC3]
  rw [hnew]
  have hliveP' : ({ p with clause := C } : Solver).LiveRef cand := hliveP
  obtain ⟨hVN, hBN, hq⟩ := hVp'.addBin (a := a) (b := b) (hval a ha1) (hval b hb1) hne himp
    (fun h => ha3 h.2) (fun h => hb3 h.2) ⟨_, Or.inl ⟨cand, hliveP', rfl⟩, ha1⟩ ⟨_, Or.inl ⟨cand, hliveP', rfl⟩, hb1⟩
    (fun e => hVp.x.taut cand hliveP a ha1 (by rw [← e]; exact hb1))
  generalize hN : ({ p with clause := C } : Solver).newBinaryClauseAux false true a b = N at hVN hBN hq
  have eNw : N.arena = p.arena ∧ N.asg = p.asg ∧ anaSide N = anaSide { p with clause := C } ∧ N.marks = p.marks ∧
      N.level = p.level := by
    have : (({ p with clause := C } : Solver).watchBinary a b).arena = p.arena ∧
        (({ p with clause := C } : Solver).watchBinary a b).asg = p.asg ∧
        anaSide (({ p with clause := C } : Solver).watchBinary a b) = anaSide { p with clause := C } ∧
        (({ p with clause := C } : Solver).watchBinary a b).marks = p.marks := ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨hq.same.arena.trans this.1, hq.same.asg.trans this.2.1, hq.ana.trans this.2.2.1,
      hq.marks.trans this.2.2.2, hq.same.level⟩
  have hliveN : N.LiveRef cand := by unfold LiveRef refsL; rw [eNw.1]; exact hliveP
  have hnrN : NRc cand N := hnp.congr eNw.2.1
  have G := garbage_facts hVN.inv.layout hliveN.1
  have hcov : N.arena.redundant cand = true ∨ CovRel N (N.markClauseAsGarbage cand) := by
    by_cases hr : N.arena.redundant cand = true
    · exact Or.inl hr
    · right
      have G' := G
      generalize N.markClauseAsGarbage cand = g at G' ⊢
      refine cov_of_sub (cand := cand) (d := [a, b]) (fun c hc' hne' => ?_) (fun z hz => ?_) hVN.inv.core
        (fun τ hτ => ?_) (fun z hz => ?_) G'.flg
      · rcases hc' with ⟨z, hz, hzr, rfl⟩ | ⟨a', b', hab', rfl⟩
        · have hzne : z ≠ cand := fun e => hne' (by rw [e])
          exact Or.inl ⟨z, (G'.live z).mpr ⟨hz, hzne⟩, by rw [G'.red z hz.1]; exact hzr, (G'.clauseL z hz.1).symm⟩
        · refine Or.inr ⟨a', b', ?_, rfl⟩
          unfold BinWatched entries watchesOf at *; rw [G'.watches]; exact hab'
      · exact (rootTrue_congr G'.keep.asg z).mpr hz
      · obtain ⟨z, hz, hv⟩ := hτ.irr [a, b] (Or.inr ⟨a, b, by
          have := (hBN a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          unfold BinWatched entries watchesOf at *; rw [G'.watches]; exact this, rfl⟩)
        exact ⟨z, hz, hv⟩
      · have hcN : N.clauseL cand = p.clauseL cand := by unfold clauseL; rw [eNw.1]
        simp at hz; rcases hz with rfl | rfl
        · exact Or.inl (by rw [hcN]; exact ha1)
        · exact Or.inl (by rw [hcN]; exact hb1)
  have hVG := hVN.garbage hliveN hnrN hcov
  have hKG := OKeep.keepA G.keep
  -- backtracking to the root
  have hlG : (N.markClauseAsGarbage cand).level.toNat = 3 := by rw [G.keep.level, eNw.2.2.2.2, hpl, h3]
  obtain ⟨hVB, hB⟩ := hVG.backtrack_lt (L := 0) (by simp; omega)
  have hKN : OKeep p N := by
    have hana := eNw.2.2.1
    simp only [anaSide, Prod.mk.injEq] at hana
    exact ⟨by rw [eNw.2.1]; exact BitsShrink.refl _, hana.2.1, eNw.2.2.2.1,
      hana.2.2.2.2.2.2.2.2.2.2.2.2.1, by unfold refsL; rw [eNw.1], hana.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  refine hI.out hVB (hKp.trans (hKN.trans (hKG.trans (OKeep.backtrack hB)))) hB.prop true (some x) (fun _ => hlv0)
    ((OFrame.of_gfacts' G hliveN.1 (fun r hr _ => ?_)).congr hB.arena (fun y hy => hB.rootTrue hy))
    (fun r hr hne hu => ?_)
  · have := (hD.live r).mpr hr; unfold LiveRef refsL at this ⊢; rw [eNw.1]; exact this
  · have hrN : r ∈ N.refsL := by unfold refsL; rw [eNw.1]; exact ((hD.live r).mpr hr).1
    have hg : (N.markClauseAsGarbage cand).OWB r p.level.toNat :=
      (hOW r hr hne hu).congr (by rw [G.keep.asg, eNw.2.1]) (by rw [G.clauseL r hrN]; unfold clauseL; rw [eNw.1])
    exact hg.backtrack hB (by simp; omega) hVG.inv.core hVB.inv.core hVB.inv.levelOK


/-- Instantiation. -/
theorem vivifyInstantiate_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit}
    {conflict : Option CRef} {red : Bool} {u : Solver} {cin : Bool}
    (hI : OIn Φ s0 cand sorted INVALID_LIT conflict none red u) (hsz : u.level.toNat = sorted.size) :
    OOut Φ s0 cand u.level cin u (u.vivifyInstantiateG cand sorted) := by
  have hV := hI.vb
  have hs := hV.inv
  unfold vivifyInstantiateG
  have hlv : 2 < u.level.toNat := by have := hI.ssz; omega
  have hlit : sorted.back! ∈ sorted.toList := by
    have : sorted.back! = sorted[sorted.size - 1] := by
      simp only [Array.back!]; exact getElem!_pos sorted (sorted.size - 1) (by omega)
    rw [this]; exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
  obtain ⟨hfl, hll⟩ := inst_last hI hsz
  dsimp only
  generalize sorted.back! = lit at hlit hfl hll
  -- after backtracking one level, the last literal is unassigned
  have hun : (u.backtrackWithoutUpdatingPhases (u.level - 1)).value lit = 0 := by
    have hlt : (u.level - 1).toNat < u.level.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp; omega
    obtain ⟨hVb, hB⟩ := hV.backtrack_lt hlt
    have hcb := hVb.inv.core
    refine (value_zero hcb lit).mpr ⟨fun ht => true_not_false hs.core (hB.trueTo _ ht) hfl, fun hf => ?_⟩
    have hle := hVb.inv.levelOK.trueLe _ (not_true_of_false hcb hf)
    have eL : (u.backtrackWithoutUpdatingPhases (u.level - 1)).lvl = u.lvl := by funext z; simp [lvl, hB.aLevel]
    rw [hcb.lvlVar, eL, hll, hB.level] at hle
    omega
  generalize hR : ((u.backtrackWithoutUpdatingPhases (u.level - 1)).internalAssume lit).probingPropagateG
    (some cand) true = R
  obtain ⟨p, c⟩ := R
  obtain ⟨hVp, hKp, hnp, hD, hpl, hfd, hfdn, hrF, hdone, hconf, hrT, hOWp⟩ := inst_pre hI hlv hlit hun hR
  have hOW : ∀ r, u.LiveRef r → r ≠ cand → u.OWB r (u.owBound cin) → p.OWB r p.level.toNat :=
    fun r hr hne hu => hOWp r hr hne hu.level_of_bound
  dsimp only
  cases c with
  | none =>
    have hLt : (p.level - 2).toNat < p.level.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hpl]; simp; omega)]; simp; rw [hpl]; omega
    obtain ⟨hVb, hB⟩ := hVp.backtrack_lt hLt
    exact hI.out hVb (hKp.trans (OKeep.backtrack hB)) hB.prop false none (fun h => absurd h (by simp))
      ((hI.frameDBS hD hrT).congr hB.arena (fun y hy => hB.rootTrue hy))
      (fun r hr hne hu => (hOW r hr hne hu).backtrack hB hLt hVp.inv.core hVb.inv.core hVb.inv.levelOK)
  | some x =>
    unfold vivifyStrengthenAfterInstantiation
    by_cases h3 : (p.level == 3) = true
    · rw [ite_eq_left h3]
      exact instBinary_spec hI hsz hlit hll hVp hKp hnp hD hpl hfd hfdn hrF (hconf x rfl)
        (by have := congrArg UInt32.toNat (beq_iff_eq.mp h3); rw [hpl] at this; simpa using this) hOW
    · rw [ite_eq_right h3]
      have : u.level.toNat ≠ 3 := fun e => h3 (by rw [hpl]; simp; exact UInt32.toNat_inj.mp (by simpa using e))
      exact instLarge_spec hI hsz hlit hll hVp hKp hnp hD hpl hfd hfdn hrF (hconf x rfl) (by omega) hrT hOW

end Solver
end LeanKissat
