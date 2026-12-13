import LeanKissat.Proofs.CompactFlush

/-!
# The compacting sweep compared with the non-compacting one

`sparseSweepGarbageClauses` with the literal map `m` (compacting) and with the identity
(non-compacting) on states that agree except for the watch lists, the import maps, the flags and
the statistics take the same decisions; the compacting run writes `m x` where the other writes `x`.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- `x` mapped by `m`, keeping `INVALID_LIT`. -/
def liftM (m : Lit → Lit) (x : Lit) : Lit := if x = INVALID_LIT then INVALID_LIT else m x

theorem LayoutTo_unique {a : Arena} : ∀ {L L' : List Ref} {r : Ref} {e : Nat},
    LayoutTo a r e L → LayoutTo a r e L' → L = L' := by
  intro L
  induction L with
  | nil =>
    intro L' r e h h'
    cases L' with
    | nil => rfl
    | cons x xs => exfalso; obtain ⟨_, h2, _⟩ := h'; have : r.toNat = e := h; omega
  | cons x xs ih =>
    intro L' r e h h'
    cases L' with
    | nil => exfalso; obtain ⟨_, h2, _⟩ := h; have : r.toNat = e := h'; omega
    | cons y ys =>
      obtain ⟨e1, _, _, _, h5⟩ := h
      obtain ⟨e1', _, _, _, h5'⟩ := h'
      rw [e1, e1', ih h5 h5']

theorem keepC_qpos (L : SweepLits) (tmp : Value) (lit mlit : Lit) : (L.keep tmp lit mlit).qpos = L.qpos + 1 := by
  unfold SweepLits.keep; dsimp only; split <;> split <;> (try split) <;> (try split) <;> rfl

theorem keepC_words (L : SweepLits) (tmp : Value) (lit mlit : Lit) :
    (L.keep tmp lit mlit).words = L.words.set! L.qpos mlit := by
  unfold SweepLits.keep; dsimp only; split <;> split <;> (try split) <;> (try split) <;> rfl

theorem keepC_forced (L : SweepLits) (tmp : Value) (lit mlit : Lit) :
    (L.keep tmp lit mlit).forced = if vTrue tmp then (if L.nonFalse == 0 then lit else INVALID_LIT) else L.forced := by
  unfold SweepLits.keep; dsimp only; split <;> split <;> (try split) <;> (try split) <;> simp_all

theorem keepC_other (L : SweepLits) (tmp : Value) (lit mlit : Lit) :
    (L.keep tmp lit mlit).other = if vTrue tmp then L.other else if vFalse tmp then lit else L.other := by
  unfold SweepLits.keep; dsimp only; split <;> split <;> (try split) <;> (try split) <;> simp_all

theorem keepC_nonFalse (L : SweepLits) (tmp : Value) (lit mlit : Lit) :
    (L.keep tmp lit mlit).nonFalse = if vTrue tmp then L.nonFalse + 1 else L.nonFalse := by
  unfold SweepLits.keep; dsimp only; split <;> split <;> (try split) <;> (try split) <;> simp_all

theorem keepC_mfirst (L : SweepLits) (tmp : Value) (lit mlit : Lit) :
    (L.keep tmp lit mlit).mfirst = if L.mfirst == INVALID_LIT then mlit else L.mfirst := by
  unfold SweepLits.keep; dsimp only; split <;> split <;> (try split) <;> (try split) <;> simp_all

theorem keepC_msecond (L : SweepLits) (tmp : Value) (lit mlit : Lit) :
    (L.keep tmp lit mlit).msecond =
      if L.mfirst == INVALID_LIT then L.msecond else if L.msecond == INVALID_LIT then mlit else L.msecond := by
  unfold SweepLits.keep; dsimp only; split <;> split <;> (try split) <;> (try split) <;> simp_all

/-- The decisions of the literal loop of the sweep (truncation, kept count, forced and other
  literal) do not depend on the literal map. -/
theorem sweepLits_fon (sa sb : Solver) (ma mb : Lit → Lit) (srcBase n : Nat)
    (hv : ∀ x, sb.value x = sa.value x) (hl : ∀ x, sb.level' x = sa.level' x) :
    ∀ (La : SweepLits) (i : Nat) (Lb : SweepLits),
    (∀ k, i ≤ k → k < n → Lb.words.get! (srcBase + k) = La.words.get! (srcBase + k)) →
    La.qpos ≤ srcBase + i → La.qpos = Lb.qpos → La.forced = Lb.forced → La.other = Lb.other →
    La.nonFalse = Lb.nonFalse →
    (sweepLits sa ma srcBase n La i).1 = (sweepLits sb mb srcBase n Lb i).1 ∧
    (sweepLits sa ma srcBase n La i).2.qpos = (sweepLits sb mb srcBase n Lb i).2.qpos ∧
    (sweepLits sa ma srcBase n La i).2.forced = (sweepLits sb mb srcBase n Lb i).2.forced ∧
    (sweepLits sa ma srcBase n La i).2.other = (sweepLits sb mb srcBase n Lb i).2.other ∧
    (sweepLits sa ma srcBase n La i).2.nonFalse = (sweepLits sb mb srcBase n Lb i).2.nonFalse := by
  have hrf : ∀ x, sb.rootF x = sa.rootF x := fun x => by simp [rootF, hv, hl]
  have hrt : ∀ x, sb.rootT x = sa.rootT x := fun x => by simp [rootT, hv, hl]
  intro La i
  induction La, i using sweepLits.induct sa ma srcBase n with
  | case1 La i hi lit hr ih =>
    intro Lb hw hq e1 e2 e3 e4
    have hb : Lb.words.get! (srcBase + i) = lit := hw i (Nat.le_refl _) hi
    rw [sweepLits.eq_def sa ma srcBase n La i, sweepLits.eq_def sb mb srcBase n Lb i, ite_eq_left hi, ite_eq_left hi]
    dsimp only
    rw [ite_eq_left hr, hb, hrf, ite_eq_left hr]
    exact ih Lb (fun k h1 h2 => hw k (by omega) h2) (by omega) e1 e2 e3 e4
  | case2 La i hi lit hr hr2 =>
    intro Lb hw hq e1 e2 e3 e4
    have hb : Lb.words.get! (srcBase + i) = lit := hw i (Nat.le_refl _) hi
    rw [sweepLits.eq_def sa ma srcBase n La i, sweepLits.eq_def sb mb srcBase n Lb i, ite_eq_left hi, ite_eq_left hi]
    dsimp only
    rw [ite_eq_right hr, ite_eq_left hr2, hb, hrf, ite_eq_right hr, hrt, ite_eq_left hr2]
    exact ⟨rfl, e1, e2, e3, e4⟩
  | case3 La i hi lit tmp hr hr2 ih =>
    intro Lb hw hq e1 e2 e3 e4
    have hb : Lb.words.get! (srcBase + i) = lit := hw i (Nat.le_refl _) hi
    rw [sweepLits.eq_def sa ma srcBase n La i, sweepLits.eq_def sb mb srcBase n Lb i, ite_eq_left hi, ite_eq_left hi]
    dsimp only
    rw [ite_eq_right hr, ite_eq_right hr2, hb, hrf, ite_eq_right hr, hrt, ite_eq_right hr2, hv]
    apply ih
    · intro k h1 h2
      rw [keepC_words, keepC_words, U32Vec.get!_set!, U32Vec.get!_set!, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hw k (by omega) h2
    · rw [keepC_qpos]; omega
    · rw [keepC_qpos, keepC_qpos, e1]
    · rw [keepC_forced, keepC_forced, e2, e4]
    · rw [keepC_other, keepC_other, e3]
    · rw [keepC_nonFalse, keepC_nonFalse, e4]
  | case4 La i hi =>
    intro Lb hw hq e1 e2 e3 e4
    rw [sweepLits.eq_def sa ma srcBase n La i, sweepLits.eq_def sb mb srcBase n Lb i, ite_eq_right hi, ite_eq_right hi]
    exact ⟨rfl, e1, e2, e3, e4⟩


theorem getD_map_lt {α β : Type} (f : α → β) : ∀ (L : List α) (k : Nat) (d : β) (d' : α), k < L.length →
    (L.map f).getD k d = f (L.getD k d')
  | [], _, _, _, h => absurd h (by simp)
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, k + 1, d, d', h => getD_map_lt f xs k d d' (by simp at h; omega)

theorem liftM_getD0 (m : Lit → Lit) (K : List Lit) (hK : ∀ x ∈ K, x ≠ INVALID_LIT) :
    (K.map m).getD 0 INVALID_LIT = liftM m (K.getD 0 INVALID_LIT) := by
  cases K with
  | nil => simp [liftM]
  | cons x xs => show m x = liftM m x; unfold liftM; rw [ite_eq_right (hK x (by simp))]

theorem liftM_getD1 (m : Lit → Lit) (K : List Lit) (hK : ∀ x ∈ K, x ≠ INVALID_LIT) :
    (K.map m).getD 1 INVALID_LIT = liftM m (K.getD 1 INVALID_LIT) := by
  cases K with
  | nil => simp [liftM]
  | cons x xs =>
    cases xs with
    | nil => simp [liftM]
    | cons y ys => show m y = liftM m y; unfold liftM; rw [ite_eq_right (hK y (by simp))]

/-- The literal phase of sweeping one clause, compacting (`b`, map `m`) against non-compacting (`a`). -/
theorem sweepPhase_couple (a b : Solver) (m : Lit → Lit) (dst src : Ref) (n : Nat) (f : Nat → Lit)
    (hasg : b.asg = a.asg)
    (hA : ∀ k < n, a.arena.words.get! (litPos src k) = f k) (hB : ∀ k < n, b.arena.words.get! (litPos src k) = f k)
    (hsz : litPos src 0 + n ≤ a.arena.words.size) (hszb : b.arena.words.size = a.arena.words.size)
    (hd : dst.toNat ≤ src.toNat)
    (hmv : ∀ k < n, m (f k) ≠ INVALID_LIT ∧ f k ≠ INVALID_LIT) :
    let ra := sweepLits a mapLiteralNoCompact (litPos src 0) n
      { words := (a.arena.copyWord0 dst src).words, qpos := litPos dst 0 } 0
    let rb := sweepLits b m (litPos src 0) n { words := (b.arena.copyWord0 dst src).words, qpos := litPos dst 0 } 0
    ra.1 = rb.1 ∧ ra.2.qpos = rb.2.qpos ∧ ra.2.forced = rb.2.forced ∧ ra.2.other = rb.2.other ∧
    ra.2.nonFalse = rb.2.nonFalse ∧ litPos dst 0 ≤ ra.2.qpos ∧ ra.2.qpos ≤ litPos src 0 + n ∧
    ra.2.words.size = a.arena.words.size ∧ rb.2.words.size = b.arena.words.size ∧
    (∀ j, (j < litPos dst 0 ∨ ra.2.qpos ≤ j) → ra.2.words.get! j = (a.arena.copyWord0 dst src).words.get! j ∧
      rb.2.words.get! j = (b.arena.copyWord0 dst src).words.get! j) ∧
    (ra.1 = true → rb.2.mfirst = liftM m ra.2.mfirst ∧ rb.2.msecond = liftM m ra.2.msecond ∧
      (∀ j, litPos dst 0 ≤ j → j < ra.2.qpos → rb.2.words.get! j = m (ra.2.words.get! j)) ∧
      (∀ x ∈ (List.range n).map f, a.rootT x = false) ∧
      ra.2.qpos = litPos dst 0 + (((List.range n).map f).filter (fun x => !a.rootF x)).length ∧
      (∀ k, k < (((List.range n).map f).filter (fun x => !a.rootF x)).length →
        ra.2.words.get! (litPos dst 0 + k) = (((List.range n).map f).filter (fun x => !a.rootF x)).getD k 0) ∧
      LitAcc a mapLiteralNoCompact (((List.range n).map f).filter (fun x => !a.rootF x)) ra.2) := by
  intro ra rb
  have hval : ∀ x, b.value x = a.value x := fun x => by simp [value, hasg]
  have hlev : ∀ x, b.level' x = a.level' x := fun x => by simp [level', hasg]
  have hrf : ∀ x, b.rootF x = a.rootF x := fun x => by simp [rootF, hval, hlev]
  -- the words after copying the header
  have cA : ∀ k, 0 ≤ k → k < n → (a.arena.copyWord0 dst src).words.get! (litPos src 0 + k) = f k := by
    intro k _ hk
    simp only [Arena.copyWord0, Arena.setWord0]
    rw [U32Vec.get!_set!, ite_eq_right (by simp [base, litPos]; omega)]
    exact hA k hk
  have cB : ∀ k, 0 ≤ k → k < n → (b.arena.copyWord0 dst src).words.get! (litPos src 0 + k) = f k := by
    intro k _ hk
    simp only [Arena.copyWord0, Arena.setWord0]
    rw [U32Vec.get!_set!, ite_eq_right (by simp [base, litPos]; omega)]
    exact hB k hk
  have szA : litPos src 0 + n ≤ (a.arena.copyWord0 dst src).words.size := by
    simp [Arena.copyWord0, Arena.setWord0]; exact hsz
  have szB : litPos src 0 + n ≤ (b.arena.copyWord0 dst src).words.size := by
    simp [Arena.copyWord0, Arena.setWord0]; rw [hszb]; exact hsz
  have hq : litPos dst 0 ≤ litPos src 0 + 0 := by simp [litPos, base]; omega
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := sweepLits_spec a mapLiteralNoCompact (litPos src 0) n f
    (fun k hk => (hmv k hk).2)
    { words := (a.arena.copyWord0 dst src).words, qpos := litPos dst 0 } 0 [] cA hq (Nat.zero_le _) szA
    (LitAcc.init _ _ _ rfl rfl rfl rfl rfl)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := sweepLits_spec b m (litPos src 0) n f
    (fun k hk => (hmv k hk).1)
    { words := (b.arena.copyWord0 dst src).words, qpos := litPos dst 0 } 0 [] cB hq (Nat.zero_le _) szB
    (LitAcc.init _ _ _ rfl rfl rfl rfl rfl)
  obtain ⟨f1, f2, f3, f4, f5⟩ := sweepLits_fon a b mapLiteralNoCompact m (litPos src 0) n hval hlev
    { words := (a.arena.copyWord0 dst src).words, qpos := litPos dst 0 } 0
    { words := (b.arena.copyWord0 dst src).words, qpos := litPos dst 0 }
    (fun k _ hk => by dsimp only; rw [cA k (Nat.zero_le _) hk, cB k (Nat.zero_le _) hk]) hq rfl rfl rfl rfl
  dsimp only at a1 a2 a3 a4 b1 b2 b3 b4
  have hfl : ∀ x, (fun x => !b.rootF x) x = (fun x => !a.rootF x) x := fun x => by simp [hrf]
  refine ⟨f1, f2, f3, f4, f5, a2, a3, by rw [a1]; simp [Arena.copyWord0, Arena.setWord0],
    by rw [b1]; simp [Arena.copyWord0, Arena.setWord0], fun j hj => ⟨a4 j hj, b4 j (by rw [← f2]; exact hj)⟩, ?_⟩
  intro htrue
  obtain ⟨arT, aq, aw, aacc⟩ := a6 htrue
  obtain ⟨_, bq, bw, bacc⟩ := b6 (by rw [← f1]; exact htrue)
  have eF : ((List.range' 0 (n - 0)).map f).filter (fun x => !b.rootF x) =
      ((List.range' 0 (n - 0)).map f).filter (fun x => !a.rootF x) := List.filter_congr (fun x _ => hfl x)
  rw [eF] at bq bw bacc
  simp only [List.nil_append] at aacc bacc
  have hKv : ∀ x ∈ ((List.range' 0 (n - 0)).map f).filter (fun x => !a.rootF x), x ≠ INVALID_LIT := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
    exact (hmv k (by simp at hk; omega)).2
  have hR0 : List.range' 0 (n - 0) = List.range n := by simp [List.range_eq_range']
  rw [hR0] at arT aq aw aacc hKv bq bw bacc
  refine ⟨?_, ?_, fun j hj1 hj2 => ?_, arT, aq, fun k hk => by rw [aw k hk, map_noCompact], aacc⟩
  · rw [bacc.2.1, aacc.2.1, map_noCompact, liftM_getD0 m _ hKv]
  · rw [bacc.2.2.1, aacc.2.2.1, map_noCompact, liftM_getD1 m _ hKv]
  · obtain ⟨k, rfl⟩ : ∃ k, j = litPos dst 0 + k := ⟨j - litPos dst 0, by omega⟩
    have hk : k < (((List.range n).map f).filter (fun x => !a.rootF x)).length := by
      rw [aq] at hj2; simp at hj2; omega
    rw [aw k hk, bw k hk, map_noCompact, getD_map_lt m _ k 0 0 hk]

end Solver
end LeanKissat
