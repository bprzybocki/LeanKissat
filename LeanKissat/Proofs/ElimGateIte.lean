import LeanKissat.Proofs.ElimGateAnd

/-!
# If-then-else gates (`ifthenelse.c`)

The gate clauses `(lit ∨ b ∨ c₁)`, `(lit ∨ ¬b ∨ c₂)` (with exactly three unassigned literals) and
clauses of `¬lit` whose unassigned literals are among `(¬lit, b, ¬c₁)` and `(¬lit, ¬b, ¬c₂)`.
-/

namespace LeanKissat
namespace Solver

section Ite
variable {Φ : (Nat → Bool) → Prop}

/-! ### Ternary clauses -/

theorem ternaryScan_spec {s : Solver} (hc : s.Core) (c : Ref) (n : Nat) :
    ∀ m i (lits : Array Lit), n - i = m →
      ((s.ternaryScan c n i lits).2 = true → ∃ k, i ≤ k ∧ k < n ∧ s.IsTrue (s.arena.lit c k)) ∧
      (∀ L, (s.ternaryScan c n i lits).1 = some L → ∃ R, L.toList = lits.toList ++ R ∧
        (∀ x ∈ R, ¬ s.IsTrue x ∧ ¬ s.IsFalse x) ∧
        (∀ k, i ≤ k → k < n → s.IsFalse (s.arena.lit c k) ∨ s.arena.lit c k ∈ R) ∧
        (∀ x ∈ R, ∃ k, i ≤ k ∧ k < n ∧ s.arena.lit c k = x) ∧
        (∀ k, i ≤ k → k < n → ¬ s.IsTrue (s.arena.lit c k)) ∧
        R.Sublist ((List.range' i (n - i)).map (s.arena.lit c))) := by
  intro m
  induction m with
  | zero =>
    intro i lits hm
    rw [ternaryScan, ite_eq_right (by omega)]
    exact ⟨fun h => absurd h (by simp), fun L h => by
      cases h; exact ⟨[], by simp, by simp, fun k hk hk' => absurd hk' (by omega), by simp,
        fun k hk hk' => absurd hk' (by omega), List.nil_sublist _⟩⟩
  | succ m ih =>
    intro i lits hm
    have hi : i < n := by omega
    rw [ternaryScan, ite_eq_left hi]
    dsimp only
    by_cases e1 : vPos (s.value (s.arena.lit c i)) = true
    · rw [ite_eq_left e1]
      exact ⟨fun _ => ⟨i, Nat.le_refl _, hi, (vpos_val hc _).mp e1⟩, fun L h => absurd h (by simp)⟩
    rw [ite_eq_right e1]
    have hnt : ¬ s.IsTrue (s.arena.lit c i) := fun h => e1 ((vpos_val hc _).mpr h)
    by_cases e2 : vNeg (s.value (s.arena.lit c i)) = true
    · rw [ite_eq_left e2]
      obtain ⟨a1, a2⟩ := ih (i + 1) lits (by omega)
      refine ⟨fun h => ?_, fun L h => ?_⟩
      · obtain ⟨k, hk, hk', ht⟩ := a1 h; exact ⟨k, by omega, hk', ht⟩
      · obtain ⟨R, r1, r2, r3, r4, r5, r6⟩ := a2 L h
        refine ⟨R, r1, r2, fun k hk hk' => ?_, fun x hx => ?_, fun k hk hk' => ?_, ?_⟩
        · by_cases e : k = i
          · subst e; exact Or.inl ((vneg_val hc _).mp e2)
          · exact r3 k (by omega) hk'
        · obtain ⟨k, hk, hk', he⟩ := r4 x hx; exact ⟨k, by omega, hk', he⟩
        · by_cases e : k = i
          · subst e; exact hnt
          · exact r5 k (by omega) hk'
        · rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons]
          exact r6.cons _
    rw [ite_eq_right e2]
    have hnf : ¬ s.IsFalse (s.arena.lit c i) := fun h => e2 ((vneg_val hc _).mpr h)
    split
    · exact ⟨fun h => absurd h (by simp), fun L h => absurd h (by simp)⟩
    · obtain ⟨a1, a2⟩ := ih (i + 1) (lits.push (s.arena.lit c i)) (by omega)
      refine ⟨fun h => ?_, fun L h => ?_⟩
      · obtain ⟨k, hk, hk', ht⟩ := a1 h; exact ⟨k, by omega, hk', ht⟩
      · obtain ⟨R, r1, r2, r3, r4, r5, r6⟩ := a2 L h
        refine ⟨s.arena.lit c i :: R, by rw [r1, Array.toList_push]; simp, fun x hx => ?_, fun k hk hk' => ?_,
          fun x hx => ?_, fun k hk hk' => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨hnt, hnf⟩
          · exact r2 x hx
        · by_cases e : k = i
          · subst e; exact Or.inr (by simp)
          · rcases r3 k (by omega) hk' with h' | h'
            · exact Or.inl h'
            · exact Or.inr (List.mem_cons_of_mem _ h')
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨i, Nat.le_refl _, hi, rfl⟩
          · obtain ⟨k, hk, hk', he⟩ := r4 x hx; exact ⟨k, by omega, hk', he⟩
        · by_cases e : k = i
          · subst e; exact hnt
          · exact r5 k (by omega) hk'
        · rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons]
          exact r6.cons_cons _

theorem len_le_one {U : List UInt32} {c : UInt32} (hn : U.Nodup) (hs : ∀ x ∈ U, x = c) : U.length ≤ 1 := by
  match U, hn, hs with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: _, hn, hs =>
    exfalso
    have hx := hs x (by simp); have hy := hs y (by simp)
    have := (List.nodup_cons.mp hn).1; simp [hx, hy] at this

theorem len_le_two {U : List UInt32} {a c : UInt32} (hn : U.Nodup) (hs : ∀ x ∈ U, x = a ∨ x = c) : U.length ≤ 2 := by
  match U, hn, hs with
  | [], _, _ => simp
  | x :: U', hn, hs =>
    obtain ⟨hx, hn'⟩ := List.nodup_cons.mp hn
    rcases hs x (by simp) with rfl | rfl
    · have := len_le_one (c := c) hn' (fun y hy => by
        rcases hs y (List.mem_cons_of_mem _ hy) with rfl | h
        · exact absurd hy hx
        · exact h)
      simp; omega
    · have := len_le_one (c := a) hn' (fun y hy => by
        rcases hs y (List.mem_cons_of_mem _ hy) with h | rfl
        · exact h
        · exact absurd hy hx)
      simp; omega

/-- Three distinct elements of a duplicate-free list of three elements among `a`, `b`, `c`. -/
theorem mem_of_len3 {U : List UInt32} {a b c : UInt32} (hn : U.Nodup) (hs : ∀ x ∈ U, x = a ∨ x = b ∨ x = c)
    (hl : U.length = 3) : a ∈ U ∧ b ∈ U ∧ c ∈ U := by
  refine ⟨Classical.byContradiction fun ha => ?_, Classical.byContradiction fun hb => ?_,
    Classical.byContradiction fun hc => ?_⟩
  · have := len_le_two (a := b) (c := c) hn (fun x hx => by
      rcases hs x hx with h | h | h
      · exact absurd (h ▸ hx) ha
      · exact Or.inl h
      · exact Or.inr h)
    omega
  · have := len_le_two (a := a) (c := c) hn (fun x hx => by
      rcases hs x hx with h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hx) hb
      · exact Or.inr h)
    omega
  · have := len_le_two (a := a) (c := b) hn (fun x hx => by
      rcases hs x hx with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hx) hc)
    omega

/-- `get_ternary_clause`: a clause with exactly three unassigned literals `a`, `b`, `c` (and only
  false other literals). -/
theorem getTernaryClause_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {ref : Ref}
    (hr : ref ∈ s.refsL) :
    DI Φ S P conn (s.getTernaryClause ref).2 ∧ GFr s (s.getTernaryClause ref).2 ∧
    (s.getTernaryClause ref).2.asg = s.asg ∧ ∀ a b c, (s.getTernaryClause ref).1 = some (a, b, c) → (s.getTernaryClause ref).2 = s ∧ s.LiveRef ref ∧
      [a, b, c].Nodup ∧ (∀ x ∈ [a, b, c], x ∈ s.clauseL ref ∧ ¬ s.IsTrue x ∧ ¬ s.IsFalse x) ∧
      ∀ x ∈ s.clauseL ref, s.IsFalse x ∨ x ∈ [a, b, c] := by
  unfold getTernaryClause
  split
  · exact ⟨D, GFr.refl s, rfl, fun _ _ _ h => absurd h (by simp)⟩
  rename_i hg
  have T := ternaryScan_spec D.core ref (s.arena.size ref).toNat _ 0 #[] rfl
  generalize s.ternaryScan ref (s.arena.size ref).toNat 0 #[] = r at T ⊢
  obtain ⟨ol, sat⟩ := r
  cases ol with
  | none =>
    cases sat with
    | true =>
      dsimp only
      obtain ⟨k, -, hk, ht⟩ := T.1 rfl
      obtain ⟨D1, F1⟩ := D.elimClauseSat hr ⟨_, mem_clauseL_iff.mpr ⟨k, hk, rfl⟩, ht⟩ INVALID_LIT
      exact ⟨D1, F1, eliminateClause_asg _ _ _, fun _ _ _ h => absurd h (by simp)⟩
    | false => exact ⟨D, GFr.refl s, rfl, fun _ _ _ h => absurd h (by simp)⟩
  | some L =>
    dsimp only
    obtain ⟨R, r1, r2, r3, r4, r5, r6⟩ := T.2 L rfl
    simp only [List.nil_append] at r1
    split
    · exact ⟨D, GFr.refl s, rfl, fun _ _ _ h => absurd h (by simp)⟩
    · rename_i hsz
      have hsz' : L.size = 3 := by simpa using hsz
      refine ⟨D, GFr.refl s, rfl, fun a b c h => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨ha, hb, hc⟩ := h
      have hRL : R = [a, b, c] := by
        have hl : R.length = 3 := by rw [← r1]; simpa using hsz'
        match R, hl, r1 with
        | [x, y, z], _, r1 =>
          have e0 : L[0]! = x := by rw [getElem!_pos L 0 (by omega), ← Array.getElem_toList]; simp [r1]
          have e1 : L[1]! = y := by rw [getElem!_pos L 1 (by omega), ← Array.getElem_toList]; simp [r1]
          have e2 : L[2]! = z := by rw [getElem!_pos L 2 (by omega), ← Array.getElem_toList]; simp [r1]
          rw [← ha, ← hb, ← hc, e0, e1, e2]
      rw [← hRL]
      have hlive : s.LiveRef ref := ⟨hr, by simpa using hg⟩
      obtain ⟨-, hnd, -⟩ := D.live ref hlive
      refine ⟨rfl, hlive, ?_, fun x hx => ?_, fun x hx => ?_⟩
      · -- the unassigned literals are distinct literals of the clause
        apply r6.nodup
        have : (List.range' 0 ((s.arena.size ref).toNat - 0)).map (s.arena.lit ref) = s.clauseL ref := by
          rw [Nat.sub_zero, ← List.range_eq_range']; rfl
        rw [this]; exact hnd
      · obtain ⟨k, -, hk, he⟩ := r4 x hx
        exact ⟨by rw [← he]; exact mem_clauseL_iff.mpr ⟨k, hk, rfl⟩, (r2 x hx).1, (r2 x hx).2⟩
      · obtain ⟨k, hk, rfl⟩ := mem_clauseL_iff.mp hx
        exact r3 k (Nat.zero_le _) hk

/-! ### Matching ternary clauses -/

theorem matchScan_spec {s : Solver} (hc : s.Core) (ref : Ref) (a b c : Lit) (n : Nat) :
    ∀ m i found, n - i = m →
      (s.matchScan ref a b c n i found = none → ∃ k, i ≤ k ∧ k < n ∧ s.IsTrue (s.arena.lit ref k)) ∧
      (∀ f, s.matchScan ref a b c n i found = some (true, f) →
        (∀ k, i ≤ k → k < n → s.IsFalse (s.arena.lit ref k) ∨
          (¬ s.IsTrue (s.arena.lit ref k) ∧ (s.arena.lit ref k = a ∨ s.arena.lit ref k = b ∨ s.arena.lit ref k = c))) ∧
        ∃ U : List Lit, U.Sublist ((List.range' i (n - i)).map (s.arena.lit ref)) ∧ f = found + U.length ∧
          ∀ x ∈ U, x = a ∨ x = b ∨ x = c) := by
  intro m
  induction m with
  | zero =>
    intro i found hm
    rw [matchScan, ite_eq_right (by omega)]
    refine ⟨fun h => absurd h (by simp), fun f h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨fun k hk hk' => absurd hk' (by omega), [], List.nil_sublist _, by rw [h]; rfl, by simp⟩
  | succ m ih =>
    intro i found hm
    have hi : i < n := by omega
    rw [matchScan, ite_eq_left hi]
    dsimp only
    have hr : n - i = (n - (i + 1)) + 1 := by omega
    by_cases e1 : vPos (s.value (s.arena.lit ref i)) = true
    · rw [ite_eq_left e1]
      exact ⟨fun _ => ⟨i, Nat.le_refl _, hi, (vpos_val hc _).mp e1⟩, fun f h => absurd h (by simp)⟩
    rw [ite_eq_right e1]
    have hnt : ¬ s.IsTrue (s.arena.lit ref i) := fun h => e1 ((vpos_val hc _).mpr h)
    by_cases e2 : vNeg (s.value (s.arena.lit ref i)) = true
    · rw [ite_eq_left e2]
      obtain ⟨a1, a2⟩ := ih (i + 1) found (by omega)
      refine ⟨fun h => ?_, fun f h => ?_⟩
      · obtain ⟨k, hk, hk', ht⟩ := a1 h; exact ⟨k, by omega, hk', ht⟩
      · obtain ⟨b1, U, u1, u2, u3⟩ := a2 f h
        refine ⟨fun k hk hk' => ?_, U, by rw [hr, List.range'_succ, List.map_cons]; exact u1.cons _, u2, u3⟩
        by_cases e : k = i
        · subst e; exact Or.inl ((vneg_val hc _).mp e2)
        · exact b1 k (by omega) hk'
    rw [ite_eq_right e2]
    split
    · exact ⟨fun h => absurd h (by simp), fun f h => absurd h (by simp)⟩
    · rename_i e3
      have e3' : s.arena.lit ref i = a ∨ s.arena.lit ref i = b ∨ s.arena.lit ref i = c := by
        by_cases h1 : a = s.arena.lit ref i
        · exact Or.inl h1.symm
        · by_cases h2 : b = s.arena.lit ref i
          · exact Or.inr (Or.inl h2.symm)
          · by_cases h3 : c = s.arena.lit ref i
            · exact Or.inr (Or.inr h3.symm)
            · exact absurd (by simp [h1, h2, h3]) e3
      obtain ⟨a1, a2⟩ := ih (i + 1) (found + 1) (by omega)
      refine ⟨fun h => ?_, fun f h => ?_⟩
      · obtain ⟨k, hk, hk', ht⟩ := a1 h; exact ⟨k, by omega, hk', ht⟩
      · obtain ⟨b1, U, u1, u2, u3⟩ := a2 f h
        refine ⟨fun k hk hk' => ?_, s.arena.lit ref i :: U, by rw [hr, List.range'_succ, List.map_cons]; exact u1.cons_cons _,
          by rw [u2]; simp; omega, fun x hx => ?_⟩
        · by_cases e : k = i
          · subst e; exact Or.inr ⟨hnt, e3'⟩
          · exact b1 k (by omega) hk'
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact e3'
          · exact u3 x hx

/-- A watch of `a` matching the ternary clause `(a ∨ b ∨ c)`: its non-false literals are among
  `a`, `b`, `c` (a binary clause `(a ∨ b)` or `(a ∨ c)`, or a large clause). -/
def TMatch (t : Solver) (a b c : Lit) (w : UInt32) : Prop :=
  (watchIsBinary w = true → watchLit w = b ∨ watchLit w = c) ∧
  (watchIsBinary w = false → ∀ x ∈ t.clauseL (watchRef w), t.IsFalse x ∨ x = a ∨ x = b ∨ x = c)

/-- An exact match: a large clause with `b` and `c`. -/
def TExact (t : Solver) (b c : Lit) (w : UInt32) : Prop :=
  watchIsBinary w = false ∧ b ∈ t.clauseL (watchRef w) ∧ c ∈ t.clauseL (watchRef w)

theorem matchTernaryWatch_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {w : UInt32}
    {l : Lit} (hw : WOf s l w) (a b c : Lit) (g : Gates) :
    DI Φ S P conn (s.matchTernaryWatch w a b c g).2.2 ∧ GFr s (s.matchTernaryWatch w a b c g).2.2 ∧
    (s.matchTernaryWatch w a b c g).2.2.asg = s.asg ∧
    (s.matchTernaryWatch w a b c g).2.1.g0 = g.g0 ∧ (s.matchTernaryWatch w a b c g).2.1.g1 = g.g1 ∧
    ((s.matchTernaryWatch w a b c g).1 = false → (s.matchTernaryWatch w a b c g).2.1.resolveGate = g.resolveGate) ∧
    ((s.matchTernaryWatch w a b c g).1 = true → TMatch s a b c w ∧ (s.matchTernaryWatch w a b c g).2.2 = s ∧
      ((s.matchTernaryWatch w a b c g).2.1.resolveGate = false → g.resolveGate = false ∧ TExact s b c w)) := by
  unfold matchTernaryWatch
  split
  · rename_i hb
    dsimp only
    split
    · exact ⟨D, GFr.refl s, rfl, rfl, rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
    · rename_i hm
      refine ⟨D, GFr.refl s, rfl, rfl, rfl, fun h => absurd h (by simp), fun _ => ⟨⟨fun _ => ?_, fun h => absurd hb (by rw [h]; simp)⟩, rfl,
        fun h => absurd h (by simp)⟩⟩
      by_cases h1 : watchLit w = b
      · exact Or.inl h1
      · by_cases h2 : watchLit w = c
        · exact Or.inr h2
        · exact absurd (by simp [h1, h2]) hm
  · rename_i hb
    have hb' : watchIsBinary w = false := by simpa using hb
    have hr : watchRef w ∈ s.refsL := (hw.2 hb').1
    unfold matchTernaryRef
    split
    · exact ⟨D, GFr.refl s, rfl, rfl, rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
    rename_i hg
    have hlive : s.LiveRef (watchRef w) := ⟨hr, by simpa using hg⟩
    obtain ⟨-, hnd, -⟩ := D.live _ hlive
    have M := matchScan_spec D.core (watchRef w) a b c (s.arena.size (watchRef w)).toNat _ 0 0 rfl
    generalize s.matchScan (watchRef w) a b c (s.arena.size (watchRef w)).toNat 0 0 = r at M ⊢
    match r with
    | none =>
      obtain ⟨k, -, hk, ht⟩ := M.1 rfl
      obtain ⟨D1, F1⟩ := D.elimClauseSat hr ⟨_, mem_clauseL_iff.mpr ⟨k, hk, rfl⟩, ht⟩ INVALID_LIT
      exact ⟨D1, F1, eliminateClause_asg _ _ _, rfl, rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
    | some (false, _) => exact ⟨D, GFr.refl s, rfl, rfl, rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
    | some (true, f) =>
      obtain ⟨m1, U, u1, u2, u3⟩ := M.2 f rfl
      have hT : TMatch s a b c w := ⟨fun h => absurd h (by rw [hb']; simp), fun _ x hx => by
        obtain ⟨k, hk, rfl⟩ := mem_clauseL_iff.mp hx
        rcases m1 k (Nat.zero_le _) hk with h | ⟨-, h⟩
        · exact Or.inl h
        · exact Or.inr h⟩
      dsimp only
      split
      · rename_i hf
        have hf' : f = 3 := by simpa using hf
        refine ⟨D, GFr.refl s, rfl, rfl, rfl, fun h => absurd h (by simp), fun _ => ⟨hT, rfl, fun hrg => ⟨hrg, hb', ?_⟩⟩⟩
        have hUs : U.Sublist (s.clauseL (watchRef w)) := by
          have : (List.range' 0 ((s.arena.size (watchRef w)).toNat - 0)).map (s.arena.lit (watchRef w)) =
              s.clauseL (watchRef w) := by rw [Nat.sub_zero, ← List.range_eq_range']; rfl
          rw [← this]; exact u1
        obtain ⟨-, h2, h3⟩ := mem_of_len3 (hUs.nodup hnd) u3 (by omega)
        exact ⟨hUs.subset h2, hUs.subset h3⟩
      · exact ⟨D, GFr.refl s, rfl, rfl, rfl, fun h => absurd h (by simp), fun _ => ⟨hT, rfl, fun h => absurd h (by simp)⟩⟩

theorem findTernaryLoop_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {ws : WVec} {a b c : Lit} {s0 : Solver}
    (hW : ∀ k (hk : k < ws.size), WOf s0 a ws[k]) :
    ∀ m p steps g s, ws.size - p = m → DI Φ S P conn s → GFr s0 s →
      DI Φ S P conn (findTernaryLoop ws a b c p steps g s).2.2.2 ∧ GFr s0 (findTernaryLoop ws a b c p steps g s).2.2.2 ∧
      (findTernaryLoop ws a b c p steps g s).2.2.2.asg = s.asg ∧
      (findTernaryLoop ws a b c p steps g s).2.2.1.g0 = g.g0 ∧ (findTernaryLoop ws a b c p steps g s).2.2.1.g1 = g.g1 ∧
      ((findTernaryLoop ws a b c p steps g s).1 = none →
        (findTernaryLoop ws a b c p steps g s).2.2.1.resolveGate = g.resolveGate) ∧
      ∀ q, (findTernaryLoop ws a b c p steps g s).1 = some q → ∃ hq : q < ws.size,
        TMatch (findTernaryLoop ws a b c p steps g s).2.2.2 a b c ws[q] ∧
        ((findTernaryLoop ws a b c p steps g s).2.2.1.resolveGate = false → g.resolveGate = false ∧
          TExact (findTernaryLoop ws a b c p steps g s).2.2.2 b c ws[q]) := by
  intro m
  induction m with
  | zero =>
    intro p steps g s hm D F
    rw [findTernaryLoop, dite_eq_right (by omega)]
    exact ⟨D, F, rfl, rfl, rfl, fun _ => rfl, fun q h => absurd h (by simp)⟩
  | succ m ih =>
    intro p steps g s hm D F
    have hp : p < ws.size := by omega
    have hw : WOf s a ws[p] := (hW p hp).congr F
    obtain ⟨D1, F1, ea, e0, e1, hN, hM⟩ := matchTernaryWatch_spec D hw a b c g
    rw [findTernaryLoop, dite_eq_left hp]
    dsimp only
    generalize s.matchTernaryWatch ws[p] a b c g = r at D1 F1 ea e0 e1 hN hM
    obtain ⟨mt, g1, s1⟩ := r
    cases mt with
    | true =>
      dsimp only at hM ⊢
      simp only [ite_true]
      obtain ⟨hT, hs, hE⟩ := hM rfl
      subst hs
      exact ⟨D1, F.trans F1, ea, e0, e1, fun h => absurd h (by simp), fun q hq => by
        cases hq; exact ⟨hp, hT, hE⟩⟩
    | false =>
      dsimp only at hM hN ⊢
      simp only [Bool.false_eq_true, ite_false]
      have hrg := hN rfl
      obtain ⟨a1, a2, a0, a3, a4, a5, a6⟩ := ih (p + 1) (steps + 1) g1 s1 (by omega) D1 (F.trans F1)
      refine ⟨a1, a2, a0.trans ea, a3.trans e0, a4.trans e1, fun h => by rw [a5 h, hrg], fun q hq => ?_⟩
      obtain ⟨hq', b1, b2⟩ := a6 q hq
      exact ⟨hq', b1, fun h => ⟨by rw [← hrg]; exact (b2 h).1, (b2 h).2⟩⟩

/-! ### The gate -/

/-- The clause `r` has exactly the unassigned literals `x`, `y`, `z` (the others are false). -/
def Tern (t : Solver) (x y z : Lit) (r : Ref) : Prop :=
  [x, y, z].Nodup ∧ (∀ v ∈ [x, y, z], v ∈ t.clauseL r ∧ ¬ t.IsTrue v ∧ ¬ t.IsFalse v) ∧
  ∀ v ∈ t.clauseL r, t.IsFalse v ∨ v ∈ [x, y, z]

theorem Tern.perm {t : Solver} {x y z x' y' z' : Lit} {r : Ref} (h : Tern t x y z r)
    (hp : ∀ v, v ∈ [x, y, z] ↔ v ∈ [x', y', z']) (hn : [x', y', z'].Nodup) : Tern t x' y' z' r :=
  ⟨hn, fun v hv => h.2.1 v ((hp v).mpr hv), fun v hv => by
    rcases h.2.2 v hv with h' | h'
    · exact Or.inl h'
    · exact Or.inr ((hp v).mp h')⟩

theorem orient_spec (lit a b c : Lit) (h : lit ∈ [a, b, c]) (hn : [a, b, c].Nodup) :
    (orientTernary lit a b c).1 = lit ∧
    (∀ v, v ∈ [a, b, c] ↔ v ∈ [(orientTernary lit a b c).1, (orientTernary lit a b c).2.1, (orientTernary lit a b c).2.2]) ∧
    [(orientTernary lit a b c).1, (orientTernary lit a b c).2.1, (orientTernary lit a b c).2.2].Nodup := by
  have hn' := hn
  unfold orientTernary
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  rcases h with rfl | rfl | rfl
  · have e1 : (b == lit) = false := by simpa using Ne.symm hn.1.1
    have e2 : (c == lit) = false := by simpa using Ne.symm hn.1.2
    rw [e1, e2]
    exact ⟨rfl, fun v => Iff.rfl, hn'⟩
  · have e2 : (c == lit) = false := by simpa using Ne.symm hn.2.1
    rw [beq_self_eq_true, e2]
    have hp : [lit, a, c].Perm [a, lit, c] := List.Perm.swap a lit [c]
    exact ⟨rfl, fun v => hp.mem_iff.symm, hp.nodup_iff.mpr hn'⟩
  · have e1 : (b == lit) = false := by simpa using hn.2.1
    rw [e1, beq_self_eq_true]
    have hp : [lit, b, a].Perm [a, b, lit] := List.reverse_perm [a, b, lit]
    exact ⟨rfl, fun v => hp.mem_iff.symm, hp.nodup_iff.mpr hn'⟩

/-- The semantics of an if-then-else gate. -/
theorem ite_gateOK {t : Solver} (hc : t.Core) {lit b1 c1 b2 c2 : Lit} {w1 w2 u1 u2 : UInt32} {g1 : Array UInt32} {rg : Bool}
    (hm1 : w1 ∈ (t.watchesOf lit).data.toList) (hm2 : w2 ∈ (t.watchesOf lit).data.toList)
    (hW1 : WOf t lit w1) (hW2 : WOf t lit w2) (hb1 : watchIsBinary w1 = false) (hb2 : watchIsBinary w2 = false)
    (hT1 : Tern t lit b1 c1 (watchRef w1)) (hT2 : Tern t lit b2 c2 (watchRef w2))
    (hN1 : NoTaut (t.clauseL (watchRef w1))) (hN2 : NoTaut (t.clauseL (watchRef w2))) (hb : b1 = NOT b2)
    (hu1 : u1 ∈ (t.watchesOf (NOT lit)).data.toList) (hu2 : u2 ∈ (t.watchesOf (NOT lit)).data.toList)
    (hU1 : WOf t (NOT lit) u1) (hU2 : WOf t (NOT lit) u2)
    (hM1 : TMatch t (NOT lit) b1 (NOT c1) u1) (hM2 : TMatch t (NOT lit) b2 (NOT c2) u2)
    (hE : rg = false → TExact t b1 (NOT c1) u1 ∧ TExact t b2 (NOT c2) u2)
    (hg1 : g1.size = 2) (hg1k : ∀ k, k < 2 → g1[k]! = u1 ∨ g1[k]! = u2)
    (hk1 : ∃ k, k < 2 ∧ g1[k]! = u1) (hk2 : ∃ k, k < 2 ∧ g1[k]! = u2) :
    GateOK t lit ⟨#[w1, w2], g1, rg⟩ := by
  have hwcl1 : wcl t lit w1 = t.clauseL (watchRef w1) := by unfold wcl; rw [ite_eq_right (by rw [hb1]; simp)]
  have hwcl2 : wcl t lit w2 = t.clauseL (watchRef w2) := by unfold wcl; rw [ite_eq_right (by rw [hb2]; simp)]
  have hfC : ∀ {b c : Lit} {r : Ref}, Tern t lit b c r → ∀ τ : Lit → Bool, (∀ x, τ (NOT x) = !τ x) →
      (∀ x, t.IsTrue x → τ x = true) → τ b = false → τ c = false → ∀ x ∈ t.clauseL r, x ≠ lit → τ x = false := by
    intro b c r hT τ hτ hr hb' hc' x hx hne
    rcases hT.2.2 x hx with h | h
    · have h1 : t.IsTrue (NOT x) := (hc.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact h)
      have h2 := hr _ h1; rw [hτ] at h2; simpa using h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hb'
      · exact hc'
  have hfD : ∀ {b c : Lit} {u : UInt32}, TMatch t (NOT lit) b c u → ∀ τ : Lit → Bool, (∀ x, τ (NOT x) = !τ x) →
      (∀ x, t.IsTrue x → τ x = true) → τ b = false → τ c = false → ∀ x ∈ wcl t (NOT lit) u, x ≠ NOT lit → τ x = false := by
    intro b c u hM τ hτ hr hb' hc' x hx hne
    unfold wcl at hx
    split at hx
    · rename_i hbu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact absurd rfl hne
      · rcases hM.1 hbu with h | h
        · rw [h]; exact hb'
        · rw [h]; exact hc'
    · rename_i hbu
      rcases hM.2 (by simpa using hbu) x hx with h | h | h | h
      · have h1 : t.IsTrue (NOT x) := (hc.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact h)
        have h2 := hr _ h1; rw [hτ] at h2; simpa using h2
      · exact absurd h hne
      · rw [h]; exact hb'
      · rw [h]; exact hc'
  have hl1 : b1 ≠ lit ∧ c1 ≠ lit := by
    have := hT1.1; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact ⟨Ne.symm this.1.1, Ne.symm this.1.2⟩
  have hl2 : b2 ≠ lit ∧ c2 ≠ lit := by
    have := hT2.1; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact ⟨Ne.symm this.1.1, Ne.symm this.1.2⟩
  have hlit1 : lit ∈ t.clauseL (watchRef w1) := (hT1.2.1 lit (by simp)).1
  have hlit2 : lit ∈ t.clauseL (watchRef w2) := (hT2.2.1 lit (by simp)).1
  have hb1n : b1 ≠ NOT lit := fun e => hN1 lit hlit1 (by rw [← e]; exact (hT1.2.1 b1 (by simp)).1)
  have hb2n : b2 ≠ NOT lit := fun e => hN2 lit hlit2 (by rw [← e]; exact (hT2.2.1 b2 (by simp)).1)
  have hnc1 : NOT c1 ≠ NOT lit := fun e => hl1.2 (by have := congrArg NOT e; rwa [NOT_NOT, NOT_NOT] at this)
  have hnc2 : NOT c2 ≠ NOT lit := fun e => hl2.2 (by have := congrArg NOT e; rwa [NOT_NOT, NOT_NOT] at this)
  have hwclE : ∀ {b c : Lit} {u : UInt32}, TExact t b c u → wcl t (NOT lit) u = t.clauseL (watchRef u) := by
    intro b c u hE'; unfold wcl; rw [ite_eq_right (by rw [hE'.1]; simp)]
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun τ hτ hr => ?_, fun hrg i hi k hk => Or.inl fun τ hτ => ?_⟩
  · have : k < 2 := hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact ⟨hW1, hm1⟩
    · exact ⟨hW2, hm2⟩
  · have : k < 2 := by rw [hg1] at hk; exact hk
    rcases hg1k k this with h | h <;> rw [h]
    · exact ⟨hU1, hu1⟩
    · exact ⟨hU2, hu2⟩
  · cases e1 : τ b1
    · cases e2 : τ c1
      · exact Or.inl ⟨0, by show 0 < 2; omega, fun x hx hne => by
          rw [show (#[w1, w2] : Array UInt32)[0]! = w1 from rfl, hwcl1] at hx
          exact hfC hT1 τ hτ hr e1 e2 x hx hne⟩
      · obtain ⟨k, hk, hke⟩ := hk1
        refine Or.inr ⟨k, by rw [hg1]; exact hk, fun x hx hne => ?_⟩
        rw [hke] at hx
        exact hfD hM1 τ hτ hr e1 (by rw [hτ, e2]; rfl) x hx hne
    · have e1' : τ b2 = false := by rw [hb, hτ] at e1; simpa using e1
      cases e2 : τ c2
      · exact Or.inl ⟨1, by show 1 < 2; omega, fun x hx hne => by
          rw [show (#[w1, w2] : Array UInt32)[1]! = w2 from rfl, hwcl2] at hx
          exact hfC hT2 τ hτ hr e1' e2 x hx hne⟩
      · obtain ⟨k, hk, hke⟩ := hk2
        refine Or.inr ⟨k, by rw [hg1]; exact hk, fun x hx hne => ?_⟩
        rw [hke] at hx
        exact hfD hM2 τ hτ hr e1' (by rw [hτ, e2]; rfl) x hx hne
  · obtain ⟨E1, E2⟩ := hE hrg
    have hi2 : i < 2 := hi
    have hk2' : k < 2 := by rw [hg1] at hk; exact hk
    have hc1C : c1 ∈ t.clauseL (watchRef w1) := (hT1.2.1 c1 (by simp)).1
    have hb1C : b1 ∈ t.clauseL (watchRef w1) := (hT1.2.1 b1 (by simp)).1
    have hc2C : c2 ∈ t.clauseL (watchRef w2) := (hT2.2.1 c2 (by simp)).1
    have hb2C : b2 ∈ t.clauseL (watchRef w2) := (hT2.2.1 b2 (by simp)).1
    have hnb : ∀ x, τ (NOT x) = true ↔ τ x = false := fun x => by rw [hτ]; simp
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rcases hg1k k hk2' with h | h <;> rw [h]
    · rw [show (#[w1, w2] : Array UInt32)[0]! = w1 from rfl, hwcl1, hwclE E1]
      cases e : τ c1
      · exact Or.inr ⟨NOT c1, E1.2.2, hnc1, (hnb c1).mpr e⟩
      · exact Or.inl ⟨c1, hc1C, hl1.2, e⟩
    · rw [show (#[w1, w2] : Array UInt32)[0]! = w1 from rfl, hwcl1, hwclE E2]
      cases e : τ b1
      · refine Or.inr ⟨b2, E2.2.1, hb2n, ?_⟩
        rw [hb, hτ] at e; simpa using e
      · exact Or.inl ⟨b1, hb1C, hl1.1, e⟩
    · rw [show (#[w1, w2] : Array UInt32)[1]! = w2 from rfl, hwcl2, hwclE E1]
      cases e : τ b2
      · refine Or.inr ⟨b1, E1.2.1, hb1n, ?_⟩
        rw [hb, hτ, e]; rfl
      · exact Or.inl ⟨b2, hb2C, hl2.1, e⟩
    · rw [show (#[w1, w2] : Array UInt32)[1]! = w2 from rfl, hwcl2, hwclE E2]
      cases e : τ c2
      · exact Or.inr ⟨NOT c2, E2.2.2, hnc2, (hnb c2).mpr e⟩
      · exact Or.inl ⟨c2, hc2C, hl2.2, e⟩

/-! ### The search for if-then-else gates -/

theorem Tern.congr {s0 s : Solver} {x y z : Lit} {r : Ref} (h : Tern s0 x y z r) (hr : r ∈ s0.refsL) (F : GFr s0 s)
    (ha : s.asg = s0.asg) : Tern s x y z r := by
  have eT : ∀ v, s.IsTrue v ↔ s0.IsTrue v := fun v => by unfold IsTrue; rw [ha]
  have eF : ∀ v, s.IsFalse v ↔ s0.IsFalse v := fun v => by unfold IsFalse; rw [ha]
  refine ⟨h.1, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h.2.1 v hv
    exact ⟨by rw [F.cls r hr]; exact a1, fun h' => a2 ((eT v).mp h'), fun h' => a3 ((eF v).mp h')⟩
  · rw [F.cls r hr] at hv
    rcases h.2.2 v hv with h' | h'
    · exact Or.inl ((eF v).mpr h')
    · exact Or.inr h'

theorem TMatch.congr {s0 s : Solver} {a b c : Lit} {w : UInt32} (h : TMatch s0 a b c w)
    (hr : watchIsBinary w = false → watchRef w ∈ s0.refsL) (F : GFr s0 s) (ha : s.asg = s0.asg) : TMatch s a b c w := by
  refine ⟨h.1, fun hb x hx => ?_⟩
  rw [F.cls _ (hr hb)] at hx
  rcases h.2 hb x hx with h' | h'
  · exact Or.inl (by unfold IsFalse at h' ⊢; rw [ha]; exact h')
  · exact Or.inr h'

theorem TExact.congr {s0 s : Solver} {b c : Lit} {w : UInt32} (h : TExact s0 b c w) (hr : watchRef w ∈ s0.refsL)
    (F : GFr s0 s) : TExact s b c w := by
  refine ⟨h.1, ?_, ?_⟩ <;> rw [F.cls _ hr]
  · exact h.2.1
  · exact h.2.2

theorem wvec_getElem_congr {a b : WVec} (h : a = b) (k : Nat) (hk : k < a.size) :
    a[k] = b[k]'(h ▸ hk) := by subst h; rfl

theorem wvec_get!_idx (ws : WVec) {q : Nat} (hq : q < ws.size) : ws.get! q = ws[q] := by
  unfold WVec.get!; rw [getElem!_pos ws.data q hq]; rfl

theorem wof_mem {t : Solver} {l : Lit} (hW : ∀ k (hk : k < (t.watchesOf l).size), WOf t l (t.watchesOf l)[k])
    {w : UInt32} (hw : w ∈ (t.watchesOf l).data.toList) : WOf t l w := by
  obtain ⟨k, hk, rfl⟩ := wvec_index hw
  exact hW k hk

/-- The fixed context of the inner loop of the if-then-else search. -/
structure IteCtx (Φ : (Nat → Bool) → Prop) (s0 : Solver) (lit : Lit) (ws : WVec) (b1 c1 : Lit) (w1 : UInt32) : Prop where
  hws : s0.watchesOf lit = ws
  wof : ∀ k (hk : k < ws.size), WOf s0 lit ws[k]
  wofN : ∀ k (hk : k < (s0.watchesOf (NOT lit)).size), WOf s0 (NOT lit) (s0.watchesOf (NOT lit))[k]
  m1 : w1 ∈ ws.data.toList
  nb1 : watchIsBinary w1 = false
  t1 : Tern s0 lit b1 c1 (watchRef w1)
  n1 : NoTaut (s0.clauseL (watchRef w1))
  un : ¬ s0.IsTrue lit ∧ ¬ s0.IsFalse lit

theorem push4 (g : Gates) (negative : Bool) (a b c d : UInt32) (h0 : g.g0 = #[]) (h1 : g.g1 = #[]) :
    ((((g.push negative a).push negative b).push (!negative) c).push (!negative) d).side negative = #[a, b] ∧
    ((((g.push negative a).push negative b).push (!negative) c).push (!negative) d).oside negative = #[c, d] ∧
    ((((g.push negative a).push negative b).push (!negative) c).push (!negative) d).resolveGate = g.resolveGate := by
  cases negative <;> simp [Gates.push, Gates.side, Gates.oside, h0, h1]

/-- The outcome of the search for an if-then-else gate. -/
def IOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (s0 : Solver) (lit : Lit) (negative : Bool)
    (r : Bool × UInt64 × Gates × Solver) : Prop :=
  DI Φ S P conn r.2.2.2 ∧ GFr s0 r.2.2.2 ∧ r.2.2.2.asg = s0.asg ∧
  (r.1 = false → r.2.2.1.g0 = #[] ∧ r.2.2.1.g1 = #[]) ∧
  (r.1 = true → GateOK r.2.2.2 lit ⟨r.2.2.1.side negative, r.2.2.1.oside negative, r.2.2.1.resolveGate⟩)

theorem iteInner_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s0 : Solver} {lit : Lit} {negative : Bool} {ws : WVec}
    {limit : UInt64} {b1 c1 : Lit} {w1 : UInt32} (hC : IteCtx Φ s0 lit ws b1 c1 w1) :
    ∀ m p2 steps g s, ws.size - p2 = m → DI Φ S P conn s → GFr s0 s → s.asg = s0.asg → g.g0 = #[] → g.g1 = #[] →
      IOut Φ S P conn s0 lit negative (iteInner lit negative ws limit b1 c1 p2 steps g s w1) := by
  intro m
  induction m with
  | zero =>
    intro p2 steps g s hm D F ha h0 h1
    rw [iteInner, dite_eq_right (by omega)]
    exact ⟨D, F, ha, fun _ => ⟨h0, h1⟩, fun h => absurd h (by simp)⟩
  | succ m ih =>
    intro p2 steps g s hm D F ha h0 h1
    have hp : p2 < ws.size := by omega
    have next : ∀ steps' g' s', DI Φ S P conn s' → GFr s0 s' → s'.asg = s0.asg → g'.g0 = #[] → g'.g1 = #[] →
        IOut Φ S P conn s0 lit negative (iteInner lit negative ws limit b1 c1 (p2 + 1) steps' g' s' w1) :=
      fun steps' g' s' D' F' ha' h0' h1' => ih (p2 + 1) steps' g' s' (by omega) D' F' ha' h0' h1'
    rw [iteInner, dite_eq_left hp]
    dsimp only
    split
    · exact ⟨D, F, ha, fun _ => ⟨h0, h1⟩, fun h => absurd h (by simp)⟩
    split
    · exact next steps g s D F ha h0 h1
    rename_i hb2
    have hb2' : watchIsBinary ws[p2] = false := by simpa using hb2
    have hw2 : WOf s0 lit ws[p2] := hC.wof p2 hp
    have hr2 : watchRef ws[p2] ∈ s.refsL := by rw [F.refs]; exact (hw2.2 hb2').1
    obtain ⟨T1, T2, Ta, T3⟩ := getTernaryClause_spec D hr2
    generalize s.getTernaryClause (watchRef ws[p2]) = r at T1 T2 Ta T3 ⊢
    obtain ⟨ot, s'⟩ := r
    cases ot with
    | none => exact next steps g s' T1 (F.trans T2) (Ta.trans ha) h0 h1
    | some abc =>
      obtain ⟨a2, b2, c2⟩ := abc
      obtain ⟨hs', hlive2, hnd2, hun2, hcl2⟩ := T3 a2 b2 c2 rfl
      have hs'' : s' = s := hs'
      rw [hs'']
      dsimp only
      have hT : ∀ v, s.IsTrue v ↔ s0.IsTrue v := fun v => by unfold IsTrue; rw [ha]
      have hF : ∀ v, s.IsFalse v ↔ s0.IsFalse v := fun v => by unfold IsFalse; rw [ha]
      have hlit2 : lit ∈ [a2, b2, c2] := by
        have hl0 := F.live _ hlive2
        have hlc : lit ∈ s.clauseL (watchRef ws[p2]) := by
          rw [F.cls _ hl0.1]; exact (hw2.2 hb2').2.2 hl0.2
        rcases hcl2 lit hlc with h | h
        · exact absurd ((hF lit).mp h) hC.un.2
        · exact h
      obtain ⟨o1, o2, o3⟩ := orient_spec lit a2 b2 c2 hlit2 hnd2
      have hTe := (show Tern s a2 b2 c2 (watchRef ws[p2]) from ⟨hnd2, hun2, hcl2⟩).perm o2 o3
      generalize orientTernary lit a2 b2 c2 = o at o1 hTe ⊢
      obtain ⟨x2, y2, z2⟩ := o
      dsimp only at o1 hTe ⊢
      rw [o1] at hTe
      have hsw : [lit, y2, z2].Perm [lit, (if (STRIP b1 == STRIP z2) = true then (z2, y2) else (y2, z2)).1,
          (if (STRIP b1 == STRIP z2) = true then (z2, y2) else (y2, z2)).2] := by
        split
        · exact (List.Perm.swap z2 y2 []).cons lit
        · exact List.Perm.refl _
      have hTe2 := hTe.perm (fun v => hsw.mem_iff) (hsw.nodup_iff.mp hTe.1)
      generalize (if (STRIP b1 == STRIP z2) = true then (z2, y2) else (y2, z2)) = bc at hTe2 ⊢
      obtain ⟨B2, C2⟩ := bc
      dsimp only at hTe2 ⊢
      split
      · exact next steps g s D F ha h0 h1
      split
      · exact next steps g s D F ha h0 h1
      rename_i hsc hb12
      have hbn : b1 = NOT B2 := by simpa using hb12
      have hnw : s.watchesOf (NOT lit) = s0.watchesOf (NOT lit) := by unfold watchesOf; rw [F.watches]
      have hWN : ∀ k (hk : k < (s.watchesOf (NOT lit)).size), WOf s (NOT lit) (s.watchesOf (NOT lit))[k] := fun k hk => by
        rw [wvec_getElem_congr hnw k hk]; exact (hC.wofN k _).congr F
      have FT1 := findTernaryLoop_spec (S := S) (P := P) (conn := conn) (a := NOT lit) (b := b1) (c := NOT c1) (s0 := s)
        hWN _ 0 steps ({ g0 := g.g0, g1 := g.g1 } : Gates) s rfl D (GFr.refl s)
      unfold findTernaryClause
      generalize findTernaryLoop (s.watchesOf (NOT lit)) (NOT lit) b1 (NOT c1) 0 steps { g0 := g.g0, g1 := g.g1 } s = r
        at FT1 ⊢
      obtain ⟨op3, steps3, g3, s3⟩ := r
      obtain ⟨D3, F3, ha3, e30, e31, hn3, hs3⟩ := FT1
      dsimp only at D3 F3 ha3 e30 e31 hn3 hs3
      cases op3 with
      | none =>
        dsimp only
        exact next steps3 g3 s3 D3 (F.trans F3) (ha3.trans ha) (e30.trans h0) (e31.trans h1)
      | some p3 =>
        dsimp only
        obtain ⟨hp3, hM1, hE1⟩ := hs3 p3 rfl
        have hnw3 : s3.watchesOf (NOT lit) = s.watchesOf (NOT lit) := by unfold watchesOf; rw [F3.watches]
        have hWN3 : ∀ k (hk : k < (s3.watchesOf (NOT lit)).size), WOf s3 (NOT lit) (s3.watchesOf (NOT lit))[k] :=
          fun k hk => by rw [wvec_getElem_congr hnw3 k hk]; exact (hWN k _).congr F3
        have FT2 := findTernaryLoop_spec (S := S) (P := P) (conn := conn) (a := NOT lit) (b := B2) (c := NOT C2) (s0 := s3)
          hWN3 _ 0 steps3 g3 s3 rfl D3 (GFr.refl s3)
        generalize findTernaryLoop (s3.watchesOf (NOT lit)) (NOT lit) B2 (NOT C2) 0 steps3 g3 s3 = r at FT2 ⊢
        obtain ⟨op4, steps4, g4, s4⟩ := r
        obtain ⟨D4, F4, ha4, e40, e41, hn4, hs4⟩ := FT2
        dsimp only at D4 F4 ha4 e40 e41 hn4 hs4
        cases op4 with
        | none =>
          dsimp only
          exact next steps4 g4 s4 D4 (F.trans (F3.trans F4)) (ha4.trans (ha3.trans ha))
            (e40.trans (e30.trans h0)) (e41.trans (e31.trans h1))
        | some p4 =>
          dsimp only
          obtain ⟨hp4, hM2, hE2⟩ := hs4 p4 rfl
          have F04 : GFr s0 s4 := F.trans (F3.trans F4)
          have ha04 : s4.asg = s0.asg := ha4.trans (ha3.trans ha)
          refine ⟨D4, F04, ha04, fun h => absurd h (by simp), fun _ => ?_⟩
          obtain ⟨q1, q2, q3⟩ := push4 g4 negative w1 ws[p2]
            (if p3 < p4 then (s4.watchesOf (NOT lit)).get! p3 else (s4.watchesOf (NOT lit)).get! p4)
            (if p3 < p4 then (s4.watchesOf (NOT lit)).get! p4 else (s4.watchesOf (NOT lit)).get! p3)
            (e40.trans (e30.trans h0)) (e41.trans (e31.trans h1))
          rw [q1, q2, q3]
          have hl4 : s4.watchesOf lit = ws := by unfold watchesOf; rw [F04.watches]; exact hC.hws
          have hn4 : s4.watchesOf (NOT lit) = s3.watchesOf (NOT lit) := by unfold watchesOf; rw [F4.watches]
          have hW1 : WOf s0 lit w1 := by
            obtain ⟨k, hk, hke⟩ := wvec_index hC.m1
            rw [← hke]; exact hC.wof k hk
          have hr1 : watchRef w1 ∈ s0.refsL := (hW1.2 hC.nb1).1
          have hr2' : watchRef ws[p2] ∈ s.refsL := hr2
          have hn4s : s4.watchesOf (NOT lit) = s.watchesOf (NOT lit) := hn4.trans hnw3
          have hp3' : p3 < (s4.watchesOf (NOT lit)).size := by rw [hn4s]; exact hp3
          have hp4' : p4 < (s4.watchesOf (NOT lit)).size := by rw [hn4]; exact hp4
          have hu1e : (s4.watchesOf (NOT lit)).get! p3 = (s.watchesOf (NOT lit))[p3] := by
            rw [wvec_get!_idx _ hp3', wvec_getElem_congr hn4s p3 hp3']
          have hu2e : (s4.watchesOf (NOT lit)).get! p4 = (s3.watchesOf (NOT lit))[p4] := by
            rw [wvec_get!_idx _ hp4', wvec_getElem_congr hn4 p4 hp4']
          have hU1 : WOf s3 (NOT lit) (s.watchesOf (NOT lit))[p3] := (hWN p3 hp3).congr F3
          have hU2 : WOf s3 (NOT lit) (s3.watchesOf (NOT lit))[p4] := hWN3 p4 hp4
          have hrU1 : watchIsBinary (s.watchesOf (NOT lit))[p3] = false →
              watchRef (s.watchesOf (NOT lit))[p3] ∈ s3.refsL := fun hb => hU1.2 hb |>.1
          apply ite_gateOK D4.core (b1 := b1) (c1 := c1) (b2 := B2) (c2 := C2)
            (u1 := (s.watchesOf (NOT lit))[p3]) (u2 := (s3.watchesOf (NOT lit))[p4])
          · rw [hl4]; exact hC.m1
          · rw [hl4]; exact wvec_mem hp
          · exact hW1.congr F04
          · exact (hC.wof p2 hp).congr F04
          · exact hC.nb1
          · exact hb2'
          · exact hC.t1.congr hr1 F04 ha04
          · exact hTe2.congr hr2' (F3.trans F4) (ha4.trans ha3)
          · rw [F04.cls _ hr1]; exact hC.n1
          · rw [(F3.trans F4).cls _ hr2']; exact D.taut _ hlive2
          · exact hbn
          · rw [hn4s]; exact wvec_mem hp3
          · rw [hn4]; exact wvec_mem hp4
          · exact hU1.congr F4
          · exact hU2.congr F4
          · exact hM1.congr hrU1 F4 ha4
          · exact hM2
          · intro hrg
            obtain ⟨h3, E2⟩ := hE2 hrg
            obtain ⟨-, E1⟩ := hE1 h3
            exact ⟨E1.congr (hrU1 E1.1) F4, E2⟩
          · rfl
          · intro k hk
            rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
            · by_cases hlt : p3 < p4
              · left; show (if p3 < p4 then _ else _) = _; rw [ite_eq_left hlt, hu1e]
              · right; show (if p3 < p4 then _ else _) = _; rw [ite_eq_right hlt, hu2e]
            · by_cases hlt : p3 < p4
              · right; show (if p3 < p4 then _ else _) = _; rw [ite_eq_left hlt, hu2e]
              · left; show (if p3 < p4 then _ else _) = _; rw [ite_eq_right hlt, hu1e]
          · by_cases hlt : p3 < p4
            · exact ⟨0, by omega, by show (if p3 < p4 then _ else _) = _; rw [ite_eq_left hlt, hu1e]⟩
            · exact ⟨1, by omega, by show (if p3 < p4 then _ else _) = _; rw [ite_eq_right hlt, hu1e]⟩
          · by_cases hlt : p3 < p4
            · exact ⟨1, by omega, by show (if p3 < p4 then _ else _) = _; rw [ite_eq_left hlt, hu2e]⟩
            · exact ⟨0, by omega, by show (if p3 < p4 then _ else _) = _; rw [ite_eq_right hlt, hu2e]⟩

/-- The outcome of a gate search. -/
def GOut3 (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (s0 : Solver) (lit : Lit) (negative : Bool)
    (r : Bool × Gates × Solver) : Prop :=
  DI Φ S P conn r.2.2 ∧ GFr s0 r.2.2 ∧ r.2.2.asg = s0.asg ∧
  (r.1 = false → r.2.1.g0 = #[] ∧ r.2.1.g1 = #[]) ∧
  (r.1 = true → GateOK r.2.2 lit ⟨r.2.1.side negative, r.2.1.oside negative, r.2.1.resolveGate⟩)

theorem iteOuter_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s0 : Solver} {lit : Lit} {negative : Bool} {ws : WVec}
    {limit : UInt64} (hws : s0.watchesOf lit = ws) (hun : ¬ s0.IsTrue lit ∧ ¬ s0.IsFalse lit)
    (hW : ∀ k (hk : k < ws.size), WOf s0 lit ws[k])
    (hWN : ∀ k (hk : k < (s0.watchesOf (NOT lit)).size), WOf s0 (NOT lit) (s0.watchesOf (NOT lit))[k]) :
    ∀ m p1 steps g s, ws.size - p1 = m → DI Φ S P conn s → GFr s0 s → s.asg = s0.asg → g.g0 = #[] → g.g1 = #[] →
      GOut3 Φ S P conn s0 lit negative (iteOuter lit negative ws limit p1 steps g s) := by
  intro m
  induction m with
  | zero =>
    intro p1 steps g s hm D F ha h0 h1
    rw [iteOuter, ite_eq_right (by omega)]
    exact ⟨D, F, ha, fun _ => ⟨h0, h1⟩, fun h => absurd h (by simp)⟩
  | succ m ih =>
    intro p1 steps g s hm D F ha h0 h1
    rw [iteOuter]
    split
    · rename_i hp
      have hp1 : p1 < ws.size := by omega
      have next : ∀ steps' g' s', DI Φ S P conn s' → GFr s0 s' → s'.asg = s0.asg → g'.g0 = #[] → g'.g1 = #[] →
          GOut3 Φ S P conn s0 lit negative (iteOuter lit negative ws limit (p1 + 1) steps' g' s') :=
        fun steps' g' s' D' F' ha' h0' h1' => ih (p1 + 1) steps' g' s' (by omega) D' F' ha' h0' h1'
      dsimp only
      split
      · exact ⟨D, F, ha, fun _ => ⟨h0, h1⟩, fun h => absurd h (by simp)⟩
      rw [wvec_get!_idx ws hp1]
      split
      · exact next steps g s D F ha h0 h1
      rename_i hb1
      have hb1' : watchIsBinary ws[p1] = false := by simpa using hb1
      have hw1 : WOf s0 lit ws[p1] := hW p1 hp1
      have hr1 : watchRef ws[p1] ∈ s.refsL := by rw [F.refs]; exact (hw1.2 hb1').1
      obtain ⟨T1, T2, Ta, T3⟩ := getTernaryClause_spec D hr1
      generalize s.getTernaryClause (watchRef ws[p1]) = r at T1 T2 Ta T3 ⊢
      obtain ⟨ot, s'⟩ := r
      cases ot with
      | none => exact next steps g s' T1 (F.trans T2) (Ta.trans ha) h0 h1
      | some abc =>
        obtain ⟨a1, b1, c1⟩ := abc
        obtain ⟨hs', hlive1, hnd1, hun1, hcl1⟩ := T3 a1 b1 c1 rfl
        have hs'' : s' = s := hs'
        rw [hs'']
        dsimp only
        have hF : ∀ v, s.IsFalse v ↔ s0.IsFalse v := fun v => by unfold IsFalse; rw [ha]
        have hT : ∀ v, s.IsTrue v ↔ s0.IsTrue v := fun v => by unfold IsTrue; rw [ha]
        have hlit1 : lit ∈ [a1, b1, c1] := by
          have hl0 := F.live _ hlive1
          have hlc : lit ∈ s.clauseL (watchRef ws[p1]) := by
            rw [F.cls _ hl0.1]; exact (hw1.2 hb1').2.2 hl0.2
          rcases hcl1 lit hlc with h | h
          · exact absurd ((hF lit).mp h) hun.2
          · exact h
        obtain ⟨o1, o2, o3⟩ := orient_spec lit a1 b1 c1 hlit1 hnd1
        have hTe := (show Tern s a1 b1 c1 (watchRef ws[p1]) from ⟨hnd1, hun1, hcl1⟩).perm o2 o3
        generalize orientTernary lit a1 b1 c1 = o at o1 hTe ⊢
        obtain ⟨x1, y1, z1⟩ := o
        dsimp only at o1 hTe ⊢
        rw [o1] at hTe
        -- the inner loop from the current state
        have hws' : s.watchesOf lit = ws := by unfold watchesOf; rw [F.watches]; exact hws
        have hnw : s.watchesOf (NOT lit) = s0.watchesOf (NOT lit) := by unfold watchesOf; rw [F.watches]
        have hC : IteCtx Φ s lit ws y1 z1 ws[p1] :=
          ⟨hws', fun k hk => (hW k hk).congr F,
            fun k hk => by rw [wvec_getElem_congr hnw k hk]; exact (hWN k _).congr F,
            wvec_mem hp1, hb1', hTe, D.taut _ hlive1, ⟨fun h => hun.1 ((hT _).mp h), fun h => hun.2 ((hF _).mp h)⟩⟩
        have IN := iteInner_spec (S := S) (P := P) (conn := conn) (negative := negative) (limit := limit) hC
          _ (p1 + 1) steps g s rfl D (GFr.refl s) rfl h0 h1
        generalize iteInner lit negative ws limit y1 z1 (p1 + 1) steps g s ws[p1] = r at IN ⊢
        obtain ⟨res, steps', g', s''⟩ := r
        obtain ⟨I1, I2, I3, I4, I5⟩ := IN
        cases res with
        | true =>
          dsimp only at I1 I2 I3 I5 ⊢
          exact ⟨I1, F.trans I2, I3.trans ha, fun h => absurd h (by simp), fun _ => I5 rfl⟩
        | false =>
          dsimp only at I1 I2 I3 I4 ⊢
          obtain ⟨e0, e1⟩ := I4 rfl
          exact next steps' g' s'' I1 (F.trans I2) (I3.trans ha) e0 e1
    · exact ⟨D, F, ha, fun _ => ⟨h0, h1⟩, fun h => absurd h (by simp)⟩

theorem findIfThenElseGate_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {lit : Lit}
    (hv : s.ValidLit lit) (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (negative : Bool) (g : Gates)
    (h0 : g.g0 = #[]) (h1 : g.g1 = #[]) :
    GOut3 Φ S P conn s lit negative (s.findIfThenElseGate lit negative g) := by
  have hvn : s.ValidLit (NOT lit) := by unfold ValidLit at hv ⊢; rw [IDX_NOT]; exact hv
  have hW : ∀ (l : Lit), s.ValidLit l → ∀ k (hk : k < (s.watchesOf l).size), WOf s l (s.watchesOf l)[k] := by
    intro l hl k hk
    have hm := wvec_mem hk
    refine ⟨fun hb => ⟨_, hm, hb, rfl⟩, fun hb => D.occ l (validLit_lt hl) _ hm hb⟩
  unfold findIfThenElseGate
  split
  · exact ⟨D, GFr.refl s, rfl, fun _ => ⟨h0, h1⟩, fun h => absurd h (by simp)⟩
  dsimp only
  split
  · exact ⟨D, GFr.refl s, rfl, fun _ => ⟨h0, h1⟩, fun h => absurd h (by simp)⟩
  split
  · exact ⟨D, GFr.refl s, rfl, fun _ => ⟨h0, h1⟩, fun h => absurd h (by simp)⟩
  exact iteOuter_spec rfl hun (hW lit hv) (hW _ hvn) _ 0 0 g s rfl D (GFr.refl s) rfl h0 h1

end Ite

end Solver
end LeanKissat
