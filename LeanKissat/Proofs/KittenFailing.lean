import LeanKissat.Proofs.KittenDecide

/-!
# Kitten proofs: `failing` keeps the invariant

`failing` (kitten.c) explains a false assumption: it resolves the reasons of the failed
assumption and of the literals they depend on, going down the trail as `analyze` does, and
collects the negations of the decisions met in the clause it learns.
-/

namespace LeanKissat
namespace Kitten

/-! ### The scan of the assumptions -/

/-- The scan of the assumptions: a returned `unit` is a false assumption at the root level;
  without one and without a clashing assumption, `first` is `INVALID` only if no assumption is
  false, and otherwise a false assumption above the root level with a reason. -/
private theorem failingScan_spec (k : Kitten) (hI : ∀ a ∈ k.assumptions, a ≠ INVALID) :
    ∀ (i : Nat) (c f : UInt32),
      (f = INVALID → ∀ j, j < i → j < k.assumptions.size → 0 ≤ k.values[k.assumptions[j]!.toNat]!) →
      (f ≠ INVALID → f ∈ k.assumptions ∧ k.values[f.toNat]! < 0 ∧ k.levels[(f / 2).toNat]! ≠ 0 ∧
        (c = INVALID → k.reasons[(f / 2).toNat]! ≠ INVALID)) →
      ((k.failingScan i c f).2.2 ≠ INVALID → (k.failingScan i c f).2.2 ∈ k.assumptions ∧
          k.values[(k.failingScan i c f).2.2.toNat]! < 0 ∧
          k.levels[((k.failingScan i c f).2.2 / 2).toNat]! = 0) ∧
      ((k.failingScan i c f).2.2 = INVALID → (k.failingScan i c f).1 = INVALID →
        ((k.failingScan i c f).2.1 = INVALID →
          ∀ j, j < k.assumptions.size → 0 ≤ k.values[k.assumptions[j]!.toNat]!) ∧
        ((k.failingScan i c f).2.1 ≠ INVALID → (k.failingScan i c f).2.1 ∈ k.assumptions ∧
          k.values[(k.failingScan i c f).2.1.toNat]! < 0 ∧
          k.levels[((k.failingScan i c f).2.1 / 2).toNat]! ≠ 0 ∧
          k.reasons[((k.failingScan i c f).2.1 / 2).toNat]! ≠ INVALID)) := by
  intro i
  induction hn : k.assumptions.size - i generalizing i with
  | zero =>
    intro c f h1 h2
    rw [failingScan, ite_eq_right (by omega)]
    refine ⟨fun h => absurd rfl h, fun _ hc => ⟨fun hf j hj => h1 hf j (by omega) hj, fun hf => ?_⟩⟩
    obtain ⟨a1, a2, a3, a4⟩ := h2 hf
    exact ⟨a1, a2, a3, a4 hc⟩
  | succ m ih =>
    intro c f h1 h2
    have hi : i < k.assumptions.size := by omega
    have hmem : k.assumptions[i]! ∈ k.assumptions := by
      rw [getElem!_pos k.assumptions i hi]; exact Array.getElem_mem hi
    have hne := hI _ hmem
    rw [failingScan, ite_eq_left hi]
    dsimp only
    by_cases hv : 0 ≤ k.values[k.assumptions[i]!.toNat]!
    · rw [ite_eq_left hv]
      refine ih (i + 1) (by omega) c f (fun hf j hj hj' => ?_) h2
      by_cases e : j = i
      · subst e; exact hv
      · exact h1 hf j (by omega) hj'
    · rw [ite_eq_right hv]
      have hv' : k.values[k.assumptions[i]!.toNat]! < 0 := Int8.not_le.mp hv
      have hf' : (if f == INVALID then k.assumptions[i]! else f) ≠ INVALID := by
        split
        · exact hne
        · rename_i h; simpa using h
      by_cases hl : (k.levels[(k.assumptions[i]! / 2).toNat]! == 0) = true
      · rw [ite_eq_left hl]
        refine ⟨fun _ => ⟨hmem, hv', by simpa using hl⟩, fun h => absurd h hne⟩
      · rw [ite_eq_right hl]
        have hl' : k.levels[(k.assumptions[i]! / 2).toNat]! ≠ 0 := by simpa using hl
        refine ih (i + 1) (by omega) _ _ (fun hf => absurd hf hf') (fun _ => ?_)
        by_cases hfi : f = INVALID
        · rw [ite_eq_left (by simp [hfi])]
          refine ⟨hmem, hv', hl', fun hc => ?_⟩
          by_cases hc0 : c = INVALID
          · intro hr
            rw [ite_eq_left (by rw [hc0, hr]; rfl)] at hc
            exact hne hc
          · rw [ite_eq_right (by simp [hc0])] at hc
            exact absurd hc hc0
        · rw [ite_eq_right (by simp [hfi])]
          obtain ⟨a1, a2, a3, a4⟩ := h2 hfi
          refine ⟨a1, a2, a3, fun hc => a4 ?_⟩
          by_cases hc0 : c = INVALID
          · exact hc0
          · rw [ite_eq_right (by simp [hc0])] at hc
            exact absurd hc hc0

/-! ### Counting marked trail positions above the root level -/

/-- The number of marked trail positions below `p` above the root level. -/
private def cntN (M : Array Bool) (T L : Array UInt32) : Nat → Nat
  | 0 => 0
  | p + 1 => cntN M T L p + if M[T[p]!.toNat / 2]! = true ∧ L[T[p]!.toNat / 2]! ≠ 0 then 1 else 0

private theorem cntN_mono {M M' : Array Bool} (T L : Array UInt32)
    (h : ∀ v : Nat, M[v]! = true → M'[v]! = true) : ∀ p, cntN M T L p ≤ cntN M' T L p
  | 0 => Nat.le_refl _
  | p + 1 => by
    simp only [cntN]
    have := cntN_mono T L h p
    by_cases e : M[T[p]!.toNat / 2]! = true ∧ L[T[p]!.toNat / 2]! ≠ 0
    · rw [ite_eq_left e, ite_eq_left ⟨h _ e.1, e.2⟩]; omega
    · rw [ite_eq_right e]; omega

private theorem cntN_find {M : Array Bool} {T L : Array UInt32} {q : Nat}
    (hq : M[T[q]!.toNat / 2]! = true) (hl : L[T[q]!.toNat / 2]! ≠ 0) :
    ∀ p, q < p → (∀ q', q < q' → q' < p → M[T[q']!.toNat / 2]! = false) →
      cntN M T L p = cntN M T L q + 1
  | 0, h, _ => absurd h (by omega)
  | p + 1, h1, h2 => by
    simp only [cntN]
    by_cases e : q = p
    · subst e; rw [ite_eq_left ⟨hq, hl⟩]
    · rw [cntN_find hq hl p (by omega) (fun q' a b => h2 q' a (by omega)),
        ite_eq_right (fun h' => by rw [h2 p (by omega) (by omega)] at h'; exact absurd h'.1 (by decide))]

private theorem cntN_pos {M : Array Bool} {T L : Array UInt32} :
    ∀ p, 0 < cntN M T L p → ∃ q, q < p ∧ M[T[q]!.toNat / 2]! = true ∧ L[T[q]!.toNat / 2]! ≠ 0
  | 0, h => absurd h (by simp [cntN])
  | p + 1, h => by
    simp only [cntN] at h
    by_cases e : M[T[p]!.toNat / 2]! = true ∧ L[T[p]!.toNat / 2]! ≠ 0
    · exact ⟨p, by omega, e.1, e.2⟩
    · rw [ite_eq_right e] at h
      obtain ⟨q, hq, e'⟩ := cntN_pos p (by omega)
      exact ⟨q, by omega, e'⟩

private theorem cntN_pos_of {M : Array Bool} {T L : Array UInt32} {q : Nat}
    (hq : M[T[q]!.toNat / 2]! = true) (hl : L[T[q]!.toNat / 2]! ≠ 0) :
    ∀ p, q < p → 1 ≤ cntN M T L p
  | 0, h => absurd h (by omega)
  | p + 1, h => by
    simp only [cntN]
    by_cases e : q = p
    · subst e; rw [ite_eq_left ⟨hq, hl⟩]; omega
    · have := cntN_pos_of hq hl p (by omega); omega

private theorem cntN_congr {M M' : Array Bool} {T L : Array UInt32} :
    ∀ p, (∀ q, q < p → M[T[q]!.toNat / 2]! = M'[T[q]!.toNat / 2]!) → cntN M T L p = cntN M' T L p
  | 0, _ => rfl
  | p + 1, h => by
    simp only [cntN]
    rw [cntN_congr p (fun q hq => h q (by omega)), h p (by omega)]

private theorem cntN_set {M : Array Bool} {T L : Array UInt32} {x : Nat} (hx : M[x]! = false)
    (hxs : x < M.size) (hl : L[x]! ≠ 0) {q0 : Nat} (hq0 : T[q0]!.toNat / 2 = x) :
    ∀ p, q0 < p → (∀ q, q < p → T[q]!.toNat / 2 = x → q = q0) →
      cntN (M.set! x true) T L p = cntN M T L p + 1
  | 0, h, _ => absurd h (by omega)
  | p + 1, h1, h2 => by
    simp only [cntN]
    by_cases e : q0 = p
    · subst e
      have e1 : cntN (M.set! x true) T L q0 = cntN M T L q0 := cntN_congr q0 (fun q hq => by
        have hne : T[q]!.toNat / 2 ≠ x := fun e' => by have := h2 q (by omega) e'; omega
        rw [gs_ne _ _ (Ne.symm hne)])
      rw [e1, hq0, gs_self _ _ _ hxs, hx]
      simp [hl]
    · have hne : T[p]!.toNat / 2 ≠ x := fun e' => e (h2 p (by omega) e').symm
      rw [cntN_set hx hxs hl hq0 p (by omega) (fun q hq e' => h2 q (by omega) e'),
        gs_ne _ _ (Ne.symm hne)]
      omega

/-! ### The states of `failing` -/

/-- A state of `failing`: marks, analyzed variables, resolved clauses, the clause being built and
  the failed flags over the state `k`. -/
private def fSt (k : Kitten) (M : Array Bool) (A R K : Array UInt32) (F : Array Bool) : Kitten :=
  { k with marks := M, analyzed := A, resolved := R, klause := K, failed := F }

private theorem failingLits_inv (k0 : Kitten) (R K : Array UInt32) (F : Array Bool) (c n : Nat)
    (I : Array Bool → Array UInt32 → UInt32 → Array UInt32 → Nat → Prop)
    (step : ∀ M A op work i, i < n → I M A op work i →
      (M[(k0.klit c i / 2).toNat]! = true → I M A op work (i + 1)) ∧
      (M[(k0.klit c i / 2).toNat]! = false →
        I (M.set! (k0.klit c i / 2).toNat true) (A.push (UInt32.ofNat (k0.klit c i / 2).toNat))
          (if k0.levels[(k0.klit c i / 2).toNat]! != 0 then op + 1 else op)
          (if k0.levels[(k0.klit c i / 2).toNat]! != 0 then work
            else work.push (UInt32.ofNat (k0.klit c i / 2).toNat)) (i + 1))) :
    ∀ M A op work i, i ≤ n → I M A op work i → ∃ M' A' op' work',
      (fSt k0 M A R K F).failingLits c i n op work = (fSt k0 M' A' R K F, op', work') ∧
        I M' A' op' work' n := by
  intro M A op work i
  induction hn : n - i generalizing M A op work i with
  | zero =>
    intro hi hI
    have : i = n := by omega
    subst this
    exact ⟨M, A, op, work, by rw [failingLits, ite_eq_right (by omega)], hI⟩
  | succ d ih =>
    intro hi hI
    have hi' : i < n := by omega
    rw [failingLits, ite_eq_left hi']
    dsimp only
    obtain ⟨s1, s2⟩ := step M A op work i hi' hI
    have em : (fSt k0 M A R K F).marks = M := rfl
    have ek : (fSt k0 M A R K F).klit c i = k0.klit c i := rfl
    rw [em, ek]
    by_cases hm : M[(k0.klit c i / 2).toNat]! = true
    · rw [ite_eq_left hm]
      exact ih M A op work (i + 1) (by omega) (by omega) (s1 hm)
    · rw [ite_eq_right hm]
      have hm' : M[(k0.klit c i / 2).toNat]! = false := by simpa using hm
      have hl : ({ fSt k0 M A R K F with marks := M.set! (k0.klit c i / 2).toNat true } :
          Kitten).levels = k0.levels := rfl
      rw [hl]
      have s2' := s2 hm'
      by_cases hz : (k0.levels[(k0.klit c i / 2).toNat]! != 0) = true
      · rw [ite_eq_left hz]
        rw [ite_eq_left hz, ite_eq_left hz] at s2'
        exact ih _ _ _ _ (i + 1) (by omega) (by omega) s2'
      · rw [ite_eq_right hz]
        rw [ite_eq_right hz, ite_eq_right hz] at s2'
        exact ih _ _ _ _ (i + 1) (by omega) (by omega) s2'

/-! ### The invariant of the main loop -/

/-- The facts of the main loop of `failing` while the trail invariant holds: the marks are of
  distinct assigned variables; `op` is at most the number of marked trail positions below `p`
  above the root level; `K` holds the negated failed literal and the negated decisions met so
  far, of distinct variables; the resolved clauses are clauses of the arena; `W` holds assigned
  root-level variables. -/
private structure LInvQ (k0 : Kitten) (fi p : Nat) (M : Array Bool) (A R K : Array UInt32)
    (op : UInt32) (W : Array UInt32) : Prop where
  mark : MarkP k0.marks.size (AVar k0) M A
  cnt : op.toNat ≤ cntN M k0.trail k0.levels p
  p_le : p ≤ k0.trail.size
  sum : R.size + (K.size - 1) + op.toNat + W.size ≤ A.size
  kpos : 1 ≤ K.size
  first : K[0]!.toNat / 2 = fi
  klit : ∀ j, j < K.size → K[j]!.toNat < k0.lits
  kdec : ∀ j, 1 ≤ j → j < K.size → k0.reasons[K[j]!.toNat / 2]! = INVALID ∧
    ∃ q, p ≤ q ∧ q < k0.trail.size ∧ k0.trail[q]!.toNat / 2 = K[j]!.toNat / 2
  kdist : ∀ i j, i < K.size → j < K.size → i ≠ j → K[i]!.toNat / 2 ≠ K[j]!.toNat / 2
  res : ∀ y ∈ R, IsClK k0 y.toNat
  wk : ∀ j, j < W.size → W[j]!.toNat < k0.lits / 2 ∧ k0.values[2 * W[j]!.toNat]! ≠ 0 ∧
    k0.levels[W[j]!.toNat]! = 0

/-- The invariant of the main loop of `failing`: every mark is of an analyzed variable, the
  sizes are kept and, under `Q`, `LInvQ` holds. -/
private structure LInv (k0 : Kitten) (Q : Prop) (fi p : Nat) (M : Array Bool)
    (A R K : Array UInt32) (F : Array Bool) (op : UInt32) (W : Array UInt32) : Prop where
  msize : M.size = k0.marks.size
  mem : ∀ v : Nat, M[v]! = true → ∃ i, i < A.size ∧ A[i]!.toNat = v
  fsize : F.size = k0.failed.size
  q : Q → LInvQ k0 fi p M A R K op W

private theorem mem_mark {M : Array Bool} {A : Array UInt32}
    (h : ∀ v : Nat, M[v]! = true → ∃ i, i < A.size ∧ A[i]!.toNat = v) {x : Nat} (hx : x < 2 ^ 32) :
    ∀ v : Nat, (M.set! x true)[v]! = true →
      ∃ i, i < (A.push (UInt32.ofNat x)).size ∧ (A.push (UInt32.ofNat x))[i]!.toNat = v := by
  intro v hv
  rw [gs] at hv
  split at hv
  · rename_i e
    exact ⟨A.size, by simp, by rw [gpush_eq, toNat_ofNat_lt hx]; exact e.1⟩
  · obtain ⟨i, hi, e⟩ := h v hv
    exact ⟨i, by simp; omega, by rw [gpush_lt _ _ hi]; exact e⟩

/-- One literal of the reason `c` of the trail literal at position `q` in the literal loop. -/
private theorem lits_step (k0 : Kitten) (h : KS k0) (Q : Prop) (hQ : Q → KT k0) (fi q : Nat)
    (R K : Array UInt32) (F : Array Bool) (c : Nat)
    (hc : Q → q < k0.trail.size ∧ k0.reasons[k0.trail[q]!.toNat / 2]!.toNat = c ∧ ReasonOK k0 q) :
    ∀ (M : Array Bool) (A : Array UInt32) (op : UInt32) (W : Array UInt32) (i : Nat),
      i < csize k0.klauses c →
      (LInv k0 Q fi q M A R K F op W ∧ (Q → M[k0.trail[q]!.toNat / 2]! = true)) →
      (M[(k0.klit c i / 2).toNat]! = true →
        LInv k0 Q fi q M A R K F op W ∧ (Q → M[k0.trail[q]!.toNat / 2]! = true)) ∧
      (M[(k0.klit c i / 2).toNat]! = false →
        LInv k0 Q fi q (M.set! (k0.klit c i / 2).toNat true)
          (A.push (UInt32.ofNat (k0.klit c i / 2).toNat)) R K F
          (if k0.levels[(k0.klit c i / 2).toNat]! != 0 then op + 1 else op)
          (if k0.levels[(k0.klit c i / 2).toNat]! != 0 then W
            else W.push (UInt32.ofNat (k0.klit c i / 2).toNat)) ∧
        (Q → (M.set! (k0.klit c i / 2).toNat true)[k0.trail[q]!.toNat / 2]! = true)) := by
  intro M A op W i hi ⟨hI, hT⟩
  refine ⟨fun _ => ⟨hI, hT⟩, fun hm => ?_⟩
  have hx32 := UInt32.toNat_lt (k0.klit c i / 2)
  rw [klit_var] at hm hx32 ⊢
  have hMs : (M.set! (clit k0.klauses c i / 2) true).size = M.size := by simp
  have hmono : ∀ v : Nat, M[v]! = true → (M.set! (clit k0.klauses c i / 2) true)[v]! = true :=
    fun v hv => by
      rw [gs]; split
      · rfl
      · exact hv
  refine ⟨⟨by rw [hMs]; exact hI.msize, mem_mark hI.mem hx32, hI.fsize, fun hq => ?_⟩,
    fun hq => hmono _ (hT hq)⟩
  have hkt := hQ hq
  obtain ⟨hqT, hcr, hro⟩ := hc hq
  have J := hI.q hq
  have hT' := hT hq
  have r1 : IsClK k0 c := by rw [← hcr]; exact hro.1
  have r3 : ∀ j, j < csize k0.klauses c → clit k0.klauses c j ≠ k0.trail[q]!.toNat →
      k0.values[clit k0.klauses c j]! = -1 ∧
      (k0.levels[clit k0.klauses c j / 2]! < k0.levels[k0.trail[q]!.toNat / 2]! ∨
        ∃ i', i' < q ∧ OnTrail k0.trail (clit k0.klauses c j / 2) i') := by
    rw [← hcr]; exact hro.2.2
  have hne : clit k0.klauses c i ≠ k0.trail[q]!.toNat := fun e => by
    rw [e, hT'] at hm; exact absurd hm (by decide)
  obtain ⟨hval, hlev⟩ := r3 i hi hne
  have hev : k0.lits % 2 = 0 := by rw [h.lits_eq]; omega
  have hlit := h.arena.lit_lt c r1 i hi
  have hvar := (h.vals.var hev (by rw [hval]; decide)).2
  have hxl : clit k0.klauses c i / 2 < k0.lits / 2 := by omega
  have hxm : clit k0.klauses c i / 2 < k0.marks.size := by
    rw [h.marks_size]; have := h.lits_le; omega
  have hmk := J.mark.mark hxm hx32 hm ⟨hxl, hvar⟩
  have hAs := hmk.size_le (k0.lits / 2) (fun v hv => hv.1)
  have hlp := h.lits_le_pow
  simp only [Array.size_push] at hAs
  have hMsz : clit k0.klauses c i / 2 < M.size := by rw [hI.msize]; exact hxm
  have hsum := J.sum
  by_cases hz : (k0.levels[clit k0.klauses c i / 2]! != 0) = true
  · rw [ite_eq_left hz, ite_eq_left hz]
    have hz' : k0.levels[clit k0.klauses c i / 2]! ≠ 0 := by simpa using hz
    have hon : ∃ i', i' < q ∧ OnTrail k0.trail (clit k0.klauses c i / 2) i' := by
      rcases hlev with hlt | hon
      · rcases hkt.assigned _ hxl hvar with ⟨i', hi'1, hi'2⟩ | ⟨h0, _⟩
        · refine ⟨i', ?_, hi'1, hi'2⟩
          exact Classical.byContradiction fun hn => by
            have := hkt.sorted q i' (by omega) hi'1
            rw [hi'2] at this
            exact UInt32.lt_irrefl _ (UInt32.lt_of_lt_of_le hlt this)
        · exact absurd h0 hz'
      · exact hon
    obtain ⟨i', hi'q, hi'T, hi'e⟩ := hon
    have hcnt := cntN_set (L := k0.levels) hm hMsz hz' hi'e q hi'q
      (fun q'' hq'' e => Classical.byContradiction fun hn =>
        hkt.trail_nodup q'' i' (by omega) hi'T hn (by rw [e, hi'e]))
    have hop1 : (op + 1).toNat = op.toNat + 1 := by
      rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega
    have hc0 := J.cnt
    exact
      { mark := hmk, cnt := (by rw [hop1, hcnt]; omega), p_le := J.p_le,
        sum := (by rw [hop1]; simp only [Array.size_push]; omega),
        kpos := J.kpos, first := J.first, klit := J.klit, kdec := J.kdec, kdist := J.kdist,
        res := J.res, wk := J.wk }
  · rw [ite_eq_right hz, ite_eq_right hz]
    have hz' : k0.levels[clit k0.klauses c i / 2]! = 0 := by simpa using hz
    refine
      { mark := hmk, cnt := Nat.le_trans J.cnt (cntN_mono _ _ hmono q), p_le := J.p_le,
        sum := (by simp only [Array.size_push]; omega),
        kpos := J.kpos, first := J.first, klit := J.klit, kdec := J.kdec, kdist := J.kdist,
        res := J.res, wk := fun j hj => ?_ }
    simp only [Array.size_push] at hj
    by_cases e : j = W.size
    · subst e
      rw [gpush_eq, toNat_ofNat_lt hx32]
      exact ⟨hxl, hvar, hz'⟩
    · rw [gpush_lt _ _ (by omega)]
      exact J.wk j (by omega)

/-! ### The main loop -/

/-- The literal of the variable `idx` that `failedDecision` marks as failed. -/
private def decLit (k0 : Kitten) (idx : UInt32) : UInt32 :=
  if k0.values[(2 * idx).toNat]! < 0 then 2 * idx ^^^ 1 else 2 * idx

private theorem failedDecision_fSt (k0 : Kitten) (M : Array Bool) (A R K : Array UInt32)
    (F : Array Bool) (idx : UInt32) :
    (fSt k0 M A R K F).failedDecision idx =
      fSt k0 M A R (K.push (decLit k0 idx ^^^ 1)) (F.set! (decLit k0 idx).toNat true) := rfl

private theorem decLit_spec (k0 : Kitten) (idx : UInt32) (hi : idx.toNat < 2 ^ 31) :
    (decLit k0 idx ^^^ 1).toNat / 2 = idx.toNat ∧
      (decLit k0 idx ^^^ 1).toNat < 2 * idx.toNat + 2 := by
  unfold decLit
  rw [toNat_xor_one]
  split
  · rw [toNat_xor_one, toNat_two_mul hi, xor_one_xor]; constructor <;> omega
  · rw [toNat_two_mul hi, xor_one]; split <;> constructor <;> omega

/-- The main loop of `failing` keeps `LInv`. -/
private theorem failingLoop_spec (k0 : Kitten) (h : KS k0) (Q : Prop) (hQ : Q → KT k0) (fi : Nat)
    (hfr : Q → k0.reasons[fi]! ≠ INVALID) :
    ∀ (p : Nat) (M : Array Bool) (A R K : Array UInt32) (F : Array Bool) (op : UInt32)
      (W : Array UInt32), LInv k0 Q fi p M A R K F op W →
      ∃ (p' : Nat) (M' : Array Bool) (A' R' K' : Array UInt32) (F' : Array Bool) (op' : UInt32)
        (W' : Array UInt32), (fSt k0 M A R K F).failingLoop p op W = (fSt k0 M' A' R' K' F', W') ∧
        LInv k0 Q fi p' M' A' R' K' F' op' W' := by
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
  intro M A R K F op W hI
  rw [failingLoop]
  by_cases hop : (op == 0) = true
  · rw [ite_eq_left hop]; exact ⟨p, M, A, R, K, F, op, W, rfl, hI⟩
  rw [ite_eq_right hop]
  by_cases hp : p = 0
  · rw [dite_eq_left hp]; exact ⟨p, M, A, R, K, F, op, W, rfl, hI⟩
  rw [dite_eq_right hp]
  dsimp only
  have hop' : op ≠ 0 := by simpa using hop
  have hop1 : 1 ≤ op.toNat := by
    have : op.toNat ≠ 0 := fun e => hop' (UInt32.toNat_inj.mp (by rw [e]; rfl))
    omega
  have hsub : (op - 1).toNat = op.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega)]
    simp only [UInt32.reduceToNat]
  have hlt := findMarked_lt (fSt k0 M A R K F) p hp
  have hlp := h.lits_le_pow
  have hev : k0.lits % 2 = 0 := by rw [h.lits_eq]; omega
  -- under `Q` a marked variable above the root level is found
  have hfQ : Q → ∃ q0, (fSt k0 M A R K F).findMarked p = (k0.trail[q0]!, q0) ∧
      M[k0.trail[q0]!.toNat / 2]! = true ∧ k0.levels[k0.trail[q0]!.toNat / 2]! ≠ 0 ∧
      cntN M k0.trail k0.levels p = cntN M k0.trail k0.levels q0 + 1 ∧ q0 < k0.trail.size := by
    intro hq
    have J := hI.q hq
    have hkt := hQ hq
    obtain ⟨i0, hi0, hm0, hl0⟩ := cntN_pos (M := M) (T := k0.trail) (L := k0.levels) p
      (by have := J.cnt; omega)
    obtain ⟨q0, hq0, e0, hm, hgap⟩ := findMarked_spec (fSt k0 M A R K F) p ⟨i0, hi0, hm0⟩
    have hm' : M[k0.trail[q0]!.toNat / 2]! = true := hm
    have hgap' : ∀ i, q0 < i → i < p → M[k0.trail[i]!.toNat / 2]! = false := hgap
    have hiq : i0 ≤ q0 := Classical.byContradiction fun hn => by
      have := hgap' i0 (by omega) hi0
      rw [hm0] at this; exact absurd this (by decide)
    have hqT : q0 < k0.trail.size := by have := J.p_le; omega
    have hl : k0.levels[k0.trail[q0]!.toNat / 2]! ≠ 0 := fun e => by
      have := hkt.sorted i0 q0 hiq hqT
      rw [e] at this
      exact hl0 (UInt32.le_zero_iff.mp this)
    exact ⟨q0, e0, hm', hl, cntN_find hm' hl p hq0 hgap', hqT⟩
  generalize hfm : (fSt k0 M A R K F).findMarked p = fm at hlt hfQ ⊢
  obtain ⟨uip, q⟩ := fm
  dsimp only at hlt hfQ ⊢
  have hfQ' : Q → uip = k0.trail[q]! ∧ M[k0.trail[q]!.toNat / 2]! = true ∧
      k0.levels[k0.trail[q]!.toNat / 2]! ≠ 0 ∧
      cntN M k0.trail k0.levels p = cntN M k0.trail k0.levels q + 1 ∧ q < k0.trail.size := by
    intro hq
    obtain ⟨q0, e0, a1, a2, a3, a4⟩ := hfQ hq
    simp only [Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact ⟨rfl, a1, a2, a3, a4⟩
  -- the facts of `LInvQ` that carry over to position `q`
  have hcarry : Q → (op - 1).toNat ≤ cntN M k0.trail k0.levels q ∧ q ≤ k0.trail.size ∧
      ∀ j, 1 ≤ j → j < K.size → k0.reasons[K[j]!.toNat / 2]! = INVALID ∧
        ∃ q', q ≤ q' ∧ q' < k0.trail.size ∧ k0.trail[q']!.toNat / 2 = K[j]!.toNat / 2 := by
    intro hq
    have J := hI.q hq
    obtain ⟨_, _, _, a3, a4⟩ := hfQ' hq
    refine ⟨by rw [hsub]; have := J.cnt; omega, by omega, fun j h1 h2 => ?_⟩
    obtain ⟨b1, q', b2, b3, b4⟩ := J.kdec j h1 h2
    exact ⟨b1, q', by omega, b3, b4⟩
  have hres : (fSt k0 M A R K F).reasons = k0.reasons := rfl
  rw [hres]
  by_cases hr : (k0.reasons[(uip / 2).toNat]! == INVALID) = true
  · -- a decision: its negation goes to the clause
    rw [ite_eq_left hr, failedDecision_fSt]
    have hri : k0.reasons[(uip / 2).toNat]! = INVALID := by simpa using hr
    refine ih q hlt M A R _ _ (op - 1) W ⟨hI.msize, hI.mem, by simp [hI.fsize], fun hq => ?_⟩
    obtain ⟨e1, _, _, _, hqT⟩ := hfQ' hq
    obtain ⟨c1, c2, c3⟩ := hcarry hq
    have J := hI.q hq
    have hkt := hQ hq
    subst e1
    have hidx : (k0.trail[q]! / 2).toNat = k0.trail[q]!.toNat / 2 := toNat_div_two _
    have htl := h.trail_lt q hqT
    obtain ⟨d1, d2⟩ := decLit_spec k0 (k0.trail[q]! / 2) (by rw [hidx]; omega)
    rw [hidx] at d1 d2 hri
    have hnew : ∀ j, j < K.size →
        (decLit k0 (k0.trail[q]! / 2) ^^^ 1).toNat / 2 ≠ K[j]!.toNat / 2 := by
      intro j hj e
      by_cases hj0 : j = 0
      · subst hj0
        rw [J.first, d1] at e
        rw [e] at hri
        exact hfr hq hri
      · obtain ⟨_, q', b2, b3, b4⟩ := J.kdec j (by omega) hj
        rw [d1, ← b4] at e
        exact hkt.trail_nodup q q' hqT b3 (by omega) e
    refine
      { mark := J.mark, cnt := c1, p_le := c2,
        sum := (by simp only [Array.size_push]; have := J.sum; have := J.kpos; omega),
        kpos := (by simp only [Array.size_push]; omega),
        first := (by rw [gpush_lt _ _ J.kpos]; exact J.first),
        klit := fun j hj => ?_, kdec := fun j hj1 hj2 => ?_, kdist := fun i j hi hj hij => ?_,
        res := J.res, wk := J.wk }
    · simp only [Array.size_push] at hj
      by_cases e : j = K.size
      · subst e; rw [gpush_eq]; omega
      · rw [gpush_lt _ _ (by omega)]; exact J.klit j (by omega)
    · simp only [Array.size_push] at hj2
      by_cases e : j = K.size
      · subst e; rw [gpush_eq, d1]
        exact ⟨hri, q, Nat.le_refl _, hqT, rfl⟩
      · rw [gpush_lt _ _ (by omega)]; exact c3 j hj1 (by omega)
    · simp only [Array.size_push] at hi hj
      by_cases ei : i = K.size
      · subst ei
        rw [gpush_eq, gpush_lt _ _ (by omega)]
        exact hnew j (by omega)
      · by_cases ej : j = K.size
        · subst ej
          rw [gpush_eq, gpush_lt _ _ (by omega)]
          exact fun e => hnew i (by omega) e.symm
        · rw [gpush_lt _ _ (by omega), gpush_lt _ _ (by omega)]
          exact J.kdist i j (by omega) (by omega) hij
  · -- a reason: it is resolved and its literals are marked
    rw [ite_eq_right hr]
    have hri : k0.reasons[(uip / 2).toNat]! ≠ INVALID := by simpa using hr
    have hc : Q → q < k0.trail.size ∧
        k0.reasons[k0.trail[q]!.toNat / 2]!.toNat = (k0.reasons[(uip / 2).toNat]!).toNat ∧
        ReasonOK k0 q := by
      intro hq
      obtain ⟨e1, _, hl, _, hqT⟩ := hfQ' hq
      have hkt := hQ hq
      have e2 : (uip / 2).toNat = k0.trail[q]!.toNat / 2 := by rw [e1, toNat_div_two]
      refine ⟨hqT, by rw [e2], ?_⟩
      rcases hkt.reason q hqT hl with e | e
      · rw [e2] at hri; exact absurd e hri
      · exact e
    have hI0 : LInv k0 Q fi q M A (R.push k0.reasons[(uip / 2).toNat]!) K F (op - 1) W := by
      refine ⟨hI.msize, hI.mem, hI.fsize, fun hq => ?_⟩
      obtain ⟨c1, c2, c3⟩ := hcarry hq
      have J := hI.q hq
      obtain ⟨_, e2, ro⟩ := hc hq
      refine
        { mark := J.mark, cnt := c1, p_le := c2,
          sum := (by simp only [Array.size_push]; have := J.sum; omega),
          kpos := J.kpos, first := J.first, klit := J.klit, kdec := c3, kdist := J.kdist,
          res := fun y hy => ?_, wk := J.wk }
      rcases Array.mem_push.mp hy with hy | hy
      · exact J.res y hy
      · subst hy; rw [← e2]; exact ro.1
    obtain ⟨M1, A1, op1, W1, e1, hI1, _⟩ := failingLits_inv k0 (R.push k0.reasons[(uip / 2).toNat]!)
      K F (k0.reasons[(uip / 2).toNat]!).toNat (csize k0.klauses (k0.reasons[(uip / 2).toNat]!).toNat)
      (fun M' A' op' W' _ => LInv k0 Q fi q M' A' (R.push k0.reasons[(uip / 2).toNat]!) K F op' W' ∧
        (Q → M'[k0.trail[q]!.toNat / 2]! = true))
      (lits_step k0 h Q hQ fi q _ K F _ hc) M A (op - 1) W 0 (Nat.zero_le _)
      ⟨hI0, fun hq => (hfQ' hq).2.1⟩
    erw [e1]
    exact ih q hlt M1 A1 _ K F op1 W1 hI1

/-! ### The root-level variables -/

/-- The `work` loop of `failing`: while the reasons of the variables are clauses of the arena,
  it only resolves them. -/
private theorem failingWork_spec (k0 : Kitten) (h : KS k0) (M : Array Bool) (A W : Array UInt32) :
    ∀ (i : Nat) (R K : Array UInt32) (F : Array Bool), ∃ (R' K' : Array UInt32) (F' : Array Bool),
      (fSt k0 M A R K F).failingWork W i = fSt k0 M A R' K' F' ∧ F'.size = F.size ∧
      ((∀ j, i ≤ j → j < W.size → IsClK k0 k0.reasons[W[j]!.toNat]!.toNat) →
        K' = K ∧ R'.size = R.size + (W.size - i) ∧
        ((∀ y ∈ R, IsClK k0 y.toNat) → ∀ y ∈ R', IsClK k0 y.toNat)) := by
  intro i
  induction hn : W.size - i generalizing i with
  | zero =>
    intro R K F
    refine ⟨R, K, F, ?_, rfl, fun _ => ⟨rfl, by omega, fun h => h⟩⟩
    rw [failingWork, ite_eq_right (by omega)]
  | succ d ih =>
    intro R K F
    have hi : i < W.size := by omega
    rw [failingWork, ite_eq_left hi]
    dsimp only
    have er : (fSt k0 M A R K F).reasons = k0.reasons := rfl
    rw [er]
    by_cases hr : (k0.reasons[W[i]!.toNat]! == INVALID) = true
    · rw [ite_eq_left hr, failedDecision_fSt]
      obtain ⟨R', K', F', e, hF, _⟩ := ih (i + 1) (by omega) R _ _
      refine ⟨R', K', F', e, by rw [hF]; simp, fun hall => ?_⟩
      exfalso
      have hc0 := hall i (Nat.le_refl _) hi
      have hri : k0.reasons[W[i]!.toNat]! = INVALID := by simpa using hr
      rw [hri] at hc0
      have := h.arena.ref_lt _ hc0
      rw [toNat_INVALID] at this
      unfold MAX_REF at this
      omega
    · rw [ite_eq_right hr]
      obtain ⟨R', K', F', e, hF, hc⟩ := ih (i + 1) (by omega) (R.push k0.reasons[W[i]!.toNat]!) K F
      refine ⟨R', K', F', e, hF, fun hall => ?_⟩
      obtain ⟨c1, c2, c3⟩ := hc (fun j h1 h2 => hall j (by omega) h2)
      refine ⟨c1, by rw [c2]; simp only [Array.size_push]; omega, fun hR => c3 (fun y hy => ?_)⟩
      rcases Array.mem_push.mp hy with hy | hy
      · exact hR y hy
      · subst hy; exact hall i (Nat.le_refl _) hi

/-! ### `failing` -/

private theorem analyzeFailing_unit (k : Kitten) {c f u : UInt32}
    (hsc : k.failingScan 0 INVALID INVALID = (c, f, u)) (hu : u ≠ INVALID) :
    k.analyzeFailing =
      { k with failed := k.failed.set! u.toNat true, failing := k.reasons[(u / 2).toNat]! } := by
  have hu' : (u != INVALID) = true := by simpa using hu
  unfold analyzeFailing
  rw [hsc]
  dsimp only
  rw [ite_eq_left hu', ite_eq_left hu']

private theorem analyzeFailing_clash (k : Kitten) {c f : UInt32}
    (hsc : k.failingScan 0 INVALID INVALID = (c, f, INVALID)) (hc : c ≠ INVALID) :
    k.analyzeFailing =
      { k with failed := (k.failed.set! c.toNat true).set! (c ^^^ 1).toNat true } := by
  have hc' : (c != INVALID) = true := by simpa using hc
  unfold analyzeFailing
  rw [hsc]
  dsimp only
  rw [ite_eq_right (by simp), ite_eq_left hc', ite_eq_right (by simp), ite_eq_left hc']

/-- The end of `failing`: the failing clause is the single resolved clause or a learned one. -/
private def failTail (k2 : Kitten) : Kitten :=
  let fr := if k2.resolved.size == 1 then (k2.resolved[0]!, k2) else k2.newLearnedKlause
  { fr.2 with failing := fr.1, resolved := #[], klause := #[] }

private theorem analyzeFailing_main (k : Kitten) {f : UInt32}
    (hsc : k.failingScan 0 INVALID INVALID = (INVALID, f, INVALID)) :
    k.analyzeFailing =
      let r := (fSt k (k.marks.set! (f / 2).toNat true) (k.analyzed.push (UInt32.ofNat (f / 2).toNat))
        k.resolved (k.klause.push (f ^^^ 1)) (k.failed.set! f.toNat true)).failingLoop k.trail.size 1 #[]
      failTail ({ (r.1.failingWork r.2 0).unmarkAnalyzed 0 with analyzed := #[] } : Kitten) := by
  unfold analyzeFailing
  rw [hsc]
  rfl

private theorem failTail_spec {k : Kitten} (h : KS k) (hs : k.status = 0)
    (hfi : k.failing = INVALID) (hin : k.inconsistent = INVALID)
    (hkt : k.outOfResources = false → KT k) (hAs0 : k.assumptions.size ≠ 0)
    (hA : k.outOfResources = true → MAX_REF ≤ k.klauses.size)
    (R K : Array UInt32) (F : Array Bool) (hF : F.size = k.failed.size)
    (hQ : k.outOfResources = false →
      1 ≤ K.size ∧ R.size + K.size ≤ k.lits / 2 + 1 ∧ (∀ j, j < K.size → K[j]!.toNat < k.lits) ∧
      (∀ i j, i < K.size → j < K.size → i ≠ j → K[i]!.toNat / 2 ≠ K[j]!.toNat / 2) ∧
      (∀ y ∈ R, IsClK k y.toNat)) :
    KS (failTail (fSt k k.marks #[] R K F)) ∧ (failTail (fSt k k.marks #[] R K F)).status = 0 ∧
      (failTail (fSt k k.marks #[] R K F)).inconsistent = INVALID ∧
      ((failTail (fSt k k.marks #[] R K F)).outOfResources = false →
        KW (failTail (fSt k k.marks #[] R K F))) := by
  have hFs : F.size = k.size := hF.trans h.failed_size
  unfold failTail
  have hst : (fSt k k.marks #[] R K F).resolved = R := rfl
  rw [hst]
  by_cases h1 : (R.size == 1) = true
  · -- the single resolved clause
    rw [ite_eq_left h1]
    dsimp only
    refine ⟨⟨{ h.toKSb with
        failed_size := hFs
        failing := Or.inr ⟨hin, hAs0, fun hf => ?_⟩ }, h.marks, rfl, rfl, rfl⟩, hs, hin, fun hf => ?_⟩
    · obtain ⟨_, _, _, _, hR⟩ := hQ hf
      have : R.size = 1 := by simpa using h1
      exact hR _ (by rw [getElem!_pos R 0 (by omega)]; exact Array.getElem_mem _)
    · have w := (hkt hf).toKW
      exact ⟨w.trail_lit, w.trail_nodup, w.assigned, w.counter, w.qok, w.ant⟩
  rw [ite_eq_right h1]
  by_cases hlt : k.klauses.size < MAX_REF
  · -- a learned clause
    have hfl : k.outOfResources = false := by
      cases e : k.outOfResources
      · rfl
      · have := hA e; omega
    obtain ⟨hK1, hRK, hKl, hKd, hR⟩ := hQ hfl
    have hkt' := hkt hfl
    have hlp := h.lits_le_pow
    have hp := h.arena.parse
    have hlt' : (fSt k k.marks #[] R K F).klauses.size < MAX_REF := hlt
    have hKs : K.size < 2 ^ 32 := by omega
    have hRa : lAux k.antecedents R < 2 ^ 32 := by unfold lAux; split <;> omega
    have hb : KSb (fSt k k.marks #[] R K F) (wlOf k) := { h.toKSb with failed_size := hFs }
    have e6 : (fSt k k.marks #[] R K F).newLearnedKlause.2 =
        { fSt k k.marks #[] R K F with
          kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 }
          klauses := lArena k.antecedents k.klauses K R
          inconsistent := if K.size = 0 ∧ k.inconsistent = INVALID then UInt32.ofNat k.klauses.size
            else k.inconsistent
          units := if K.size = 1 then k.units.push (UInt32.ofNat k.klauses.size) else k.units
          watches := cW k.watches (lArena k.antecedents k.klauses K R) K.size
            (UInt32.ofNat k.klauses.size)
          learned := true } := newLearnedKlause_snd' (fSt k k.marks #[] R K F) hlt' hKs
    have e6f : (fSt k k.marks #[] R K F).newLearnedKlause.1 = UInt32.ofNat k.klauses.size :=
      newLearnedKlause_fst (fSt k k.marks #[] R K F) hlt'
    have hnl : KSb (fSt k k.marks #[] R K F).newLearnedKlause.2
        (addW (wlOf k) (lArena k.antecedents k.klauses K R) K (UInt32.ofNat k.klauses.size)) :=
      hb.newLearned hlt' hKl hKd hKs hRa (fun _ => hfi)
    have hwl : wlOf (fSt k k.marks #[] R K F).newLearnedKlause.2 =
        addW (wlOf k) (lArena k.antecedents k.klauses K R) K (UInt32.ofNat k.klauses.size) := by
      by_cases h2 : 2 ≤ K.size
      · exact wlOf_newLearned (fSt k k.marks #[] R K F) hlt' hKs h2
          (by
            show K[0]!.toNat < k.watches.size
            rw [h.watches_size]; have := hKl 0 (by omega); have := h.lits_le; omega)
          (by
            show K[1]!.toNat < k.watches.size
            rw [h.watches_size]; have := hKl 1 (by omega); have := h.lits_le; omega)
      · rw [addW_short (wlOf k) _ K _ (by omega), e6]
        have hcw : cW k.watches (lArena k.antecedents k.klauses K R) K.size
            (UInt32.ofNat k.klauses.size) = k.watches := by
          unfold cW; rw [ite_eq_left (Or.inr (by omega))]
        unfold wlOf
        dsimp only [fSt]
        rw [hcw]
    generalize hn : (fSt k k.marks #[] R K F).newLearnedKlause = r2 at e6 e6f hnl hwl ⊢
    obtain ⟨ref, k6⟩ := r2
    dsimp only at e6 e6f hnl hwl ⊢
    subst e6f
    subst e6
    rw [← hwl] at hnl
    have hsz : (UInt32.ofNat k.klauses.size).toNat = k.klauses.size :=
      toNat_ofNat_lt (by unfold MAX_REF at hlt; omega)
    have hcl := isCl_lArena k.antecedents k.klauses K R hp hKs hRa
    have hinc : (if K.size = 0 ∧ k.inconsistent = INVALID then UInt32.ofNat k.klauses.size
        else k.inconsistent) = INVALID := by
      rw [ite_eq_right (fun h' => by have := h'.1; omega)]; exact hin
    refine ⟨⟨{ hnl with
        failing := Or.inr ⟨hinc, hAs0, fun _ => ?_⟩ }, h.marks, rfl, rfl, rfl⟩, hs, hinc,
      fun _ => ?_⟩
    · show IsCl k.antecedents (lArena k.antecedents k.klauses K R) _
      rw [hsz]; exact (hcl _).mpr (Or.inr rfl)
    · refine hkt'.toKW.ext rfl rfl rfl rfl rfl rfl ?_ ?_ rfl (Ext.lArena hp _ _ hKs hRa)
        (AntOK.lArena hp hkt'.ant _ _ hKs hRa (fun _ y hy => hR y hy))
      · exact QOK.values hkt'.qok rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
      · intro u hu
        show u ∈ (if K.size = 1 then _ else _)
        split
        · exact Array.mem_push_of_mem _ hu
        · exact hu
  · -- the arena is full
    have hge : MAX_REF ≤ (fSt k k.marks #[] R K F).klauses.size := by
      show MAX_REF ≤ k.klauses.size; omega
    rw [newLearnedKlause_full _ hge]
    dsimp only
    exact ⟨⟨{ h.toKSb with
        failed_size := hFs
        failing := Or.inl rfl
        status_flag := fun hne => absurd hs hne }, h.marks, rfl, rfl, rfl⟩, hs, hin,
      fun hf => absurd hf (by decide)⟩

/-- `failing` (kitten.c) keeps the structural invariant and, while the arena is not full, the
  trail invariant between API calls. For a search state whose assumption at the current level is
  false. The assumptions must differ from `INVALID`, which the scan uses as "none" (an assumption
  can only be `INVALID` with `2 ^ 31` variables). -/
theorem KS.analyzeFailing {k : Kitten} (h : KS k) (hs : k.status = 0) (hfi : k.failing = INVALID)
    (hin : k.inconsistent = INVALID) (hkt : k.outOfResources = false → KT k)
    (hp : k.propagated.toNat = k.trail.size) (hL : k.level.toNat < k.assumptions.size)
    (hneg : k.values[k.assumptions[k.level.toNat]!.toNat]! < 0)
    (hA : k.outOfResources = true → MAX_REF ≤ k.klauses.size)
    (hI : ∀ a ∈ k.assumptions, a ≠ INVALID) :
    KS k.analyzeFailing ∧ k.analyzeFailing.status = 0 ∧ k.analyzeFailing.inconsistent = INVALID ∧
      (k.analyzeFailing.outOfResources = false → KW k.analyzeFailing) := by
  -- all literals are propagated when `failing` is called; this proof does not need it
  have _ := hp
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  have hlp := h.lits_le_pow
  have hAs0 : k.assumptions.size ≠ 0 := by omega
  obtain ⟨sU, sC⟩ := failingScan_spec k hI 0 INVALID INVALID (fun _ j hj => absurd hj (by omega))
    (fun hf => absurd rfl hf)
  generalize hsc : k.failingScan 0 INVALID INVALID = sc at sU sC
  obtain ⟨clashing, first, unit⟩ := sc
  dsimp only at sU sC
  by_cases hu : unit ≠ INVALID
  · -- a failed assumption at the root level
    rw [analyzeFailing_unit k hsc hu]
    obtain ⟨u1, u2, u3⟩ := sU hu
    refine ⟨⟨{ h.toKSb with
        failed_size := (by simp only [Array.size_set!]; exact h.failed_size)
        failing := Or.inr ⟨hin, hAs0, fun hf => ?_⟩ }, h.marks, h.analyzed, h.resolved, h.klause⟩,
      hs, hin, fun hf => ?_⟩
    · have hul := h.assumptions _ u1
      have hv := (h.vals.var hev (fun e => by rw [e] at u2; exact absurd u2 (by decide))).2
      rw [toNat_div_two] at u3
      show IsClK k (k.reasons[(unit / 2).toNat]!).toNat
      rw [toNat_div_two]
      exact ((hkt hf).root _ (by omega) hv u3).2.1
    · have w := (hkt hf).toKW
      exact ⟨w.trail_lit, w.trail_nodup, w.assigned, w.counter, w.qok, w.ant⟩
  have hu' : unit = INVALID := by simpa using hu
  subst hu'
  by_cases hc : clashing ≠ INVALID
  · -- clashing assumptions
    rw [analyzeFailing_clash k hsc hc]
    refine ⟨⟨{ h.toKSb with
        failed_size := (by simp only [Array.size_set!]; exact h.failed_size)
        failing := Or.inl hfi }, h.marks, h.analyzed, h.resolved, h.klause⟩, hs, hin, fun hf => ?_⟩
    have w := (hkt hf).toKW
    exact ⟨w.trail_lit, w.trail_nodup, w.assigned, w.counter, w.qok, w.ant⟩
  have hc' : clashing = INVALID := by simpa using hc
  subst hc'
  -- the first failed assumption, implied by a clause
  obtain ⟨m1, m2⟩ := sC rfl rfl
  have hf0 : first ≠ INVALID := fun e => by
    have := m1 e k.level.toNat hL
    exact absurd hneg (Int8.not_lt.mpr this)
  obtain ⟨f1, f2, f3, f4⟩ := m2 hf0
  have hfl := h.assumptions _ f1
  have hfv := (h.vals.var hev (fun e => by rw [e] at f2; exact absurd f2 (by decide))).2
  have hdiv : (first / 2).toNat = first.toNat / 2 := toNat_div_two _
  rw [hdiv] at f3 f4
  have hfi32 : first.toNat / 2 < 2 ^ 32 := by omega
  have hfil : first.toNat / 2 < k.lits / 2 := by omega
  have hfim : first.toNat / 2 < k.marks.size := by rw [h.marks_size]; have := h.lits_le; omega
  -- the state before the main loop
  have hmk0 : MarkP k.marks.size (AVar k) k.marks k.analyzed :=
    ⟨rfl, fun v hv => absurd hv (by rw [h.marks v]; decide),
      fun i hi => by rw [h.analyzed] at hi; simp at hi,
      fun i j hi => by rw [h.analyzed] at hi; simp at hi⟩
  have hmem0 : ∀ v : Nat, k.marks[v]! = true → ∃ i, i < k.analyzed.size ∧ k.analyzed[i]!.toNat = v :=
    fun v hv => absurd hv (by rw [h.marks v]; decide)
  have hx0 : (first ^^^ 1).toNat / 2 = first.toNat / 2 := by rw [toNat_xor_one, xor_one_div]
  have hx1 : (first ^^^ 1).toNat < k.lits := by rw [toNat_xor_one]; exact xor_one_lt hev hfl
  have hK0 : k.klause.push (first ^^^ 1) = #[first ^^^ 1] := by rw [h.klause]; rfl
  have hinit : LInv k (k.outOfResources = false) (first.toNat / 2) k.trail.size
      (k.marks.set! (first / 2).toNat true) (k.analyzed.push (UInt32.ofNat (first / 2).toNat))
      k.resolved (k.klause.push (first ^^^ 1)) (k.failed.set! first.toNat true) 1 #[] := by
    rw [hdiv]
    refine ⟨by simp, mem_mark hmem0 hfi32, by simp, fun hq => ?_⟩
    have hkt' := hkt hq
    have hon : ∃ i0, OnTrail k.trail (first.toNat / 2) i0 := by
      rcases hkt'.assigned _ hfil hfv with e | ⟨e, _⟩
      · exact e
      · exact absurd e f3
    obtain ⟨i0, hi0, ei0⟩ := hon
    have hM0 : (k.marks.set! (first.toNat / 2) true)[k.trail[i0]!.toNat / 2]! = true := by
      rw [ei0, gs_self _ _ _ hfim]
    rw [hK0]
    refine
      { mark := hmk0.mark hfim hfi32 (h.marks _) ⟨hfil, hfv⟩,
        cnt := cntN_pos_of hM0 (by rw [ei0]; exact f3) _ hi0,
        p_le := Nat.le_refl _,
        sum := (by rw [h.resolved, h.analyzed]; simp),
        kpos := (by simp),
        first := (by simpa using hx0),
        klit := fun j hj => ?_,
        kdec := fun j h1 h2 => absurd h2 (by simp; omega),
        kdist := fun i j hi hj hij => absurd hj (by simp at hi ⊢; omega),
        res := fun y hy => by rw [h.resolved] at hy; simp at hy,
        wk := fun j hj => absurd hj (by simp) }
    have : j = 0 := by simpa using hj
    subst this
    simpa using hx1
  obtain ⟨p', M1, A1, R1, K1, F1, op', W1, eL, hL1⟩ :=
    failingLoop_spec k h (k.outOfResources = false) hkt (first.toNat / 2) (fun _ => f4)
      k.trail.size _ _ _ _ _ 1 #[] hinit
  rw [analyzeFailing_main k hsc]
  dsimp only
  rw [eL]
  dsimp only
  obtain ⟨R2, K2, F2, eW, hF2, hW⟩ := failingWork_spec k h M1 A1 W1 0 R1 K1 F1
  rw [eW]
  obtain ⟨M', eU, hM's, hM'⟩ := unmarkAnalyzed_spec (fSt k M1 A1 R2 K2 F2) 0
  rw [eU]
  have hM'f : ∀ v : Nat, M'[v]! = false := fun v => by
    cases hv : M'[v]!
    · rfl
    · obtain ⟨a1, a2⟩ := hM' v hv
      obtain ⟨i, hi, ei⟩ := hL1.mem v a1
      exact absurd ei (a2 i (Nat.zero_le _) hi)
  have hMe : M' = k.marks := marks_eq_of_false (by rw [hM's]; exact hL1.msize) h.marks hM'f
  subst hMe
  exact failTail_spec h hs hfi hin hkt hAs0 hA R2 K2 F2 (by rw [hF2]; exact hL1.fsize) (fun hq => by
    have J := hL1.q hq
    have hkt' := hkt hq
    obtain ⟨c1, c2, c3⟩ := hW (fun j _ hj => by
      obtain ⟨w1, w2, w3⟩ := J.wk j hj
      exact (hkt'.root _ w1 w2 w3).2.1)
    subst c1
    have hAs := J.mark.size_le (k.lits / 2) (fun v hv => hv.1)
    have hsum := J.sum
    have hkp := J.kpos
    exact ⟨hkp, by omega, J.klit, J.kdist, c3 J.res⟩)

end Kitten
end LeanKissat
