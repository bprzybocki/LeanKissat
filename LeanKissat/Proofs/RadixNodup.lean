import LeanKissat.Proofs.RadixSpec

/-!
# The radix sort permutes its input

`radixSortArray32_perm` / `radixSortArray64_perm`: sorting a whole array with `radixSortCore` yields a
permutation of it, hence (`radixSortArray32_nodup`) a duplicate-free array stays duplicate-free.

Proof outline (helpers in `NodupProof`):
* `countLoop` counts the digits of the current data (`countLoop_count`) and, in the first pass, makes
  `lower`/`upper` bitwise below/above every rank (`countLoop_unbounded`), so every digit of every pass lies in
  `[mlower, mupper]` (`BSub.dig_le`); later passes keep `lower`/`upper` (`countLoop_bounded`).
* counts are zero outside `[mlower, mupper]` between passes (`InvS.zero`), so the partial reset leaves all
  counts zero (`resetF_zero`) and the partial prefix sums give every occurring digit `d` the start
  `#{x | digit x < d}` (`prefixF_spec`);
* the scatter then writes the `j`-th element to `posOf j`, an injection of `[0, n)` into itself
  (`posOf_lt`, `posOf_inj`, `scatterLoop_place`), so the destination is a permutation of the source
  (`perm_of_pos`, `pass_scatter`); the final copy back is the identity placement (`copyLoop_perm`).
-/

namespace LeanKissat
namespace Radix
namespace NodupProof

/-! ### Bitwise inclusion and bytes -/

/-- Every bit of `a` is set in `b`. -/
def BSub (a b : UInt64) : Prop := ∀ j, a.toNat.testBit j = true → b.toNat.testBit j = true

theorem BSub.and_left {a y : UInt64} (h : BSub a y) (r : UInt64) : BSub (a &&& r) y := by
  intro j hj; simp only [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true] at hj; exact h j hj.1

theorem BSub.and_self (a r : UInt64) : BSub (a &&& r) r := by
  intro j hj; simp only [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true] at hj; exact hj.2

theorem BSub.or_right {y u : UInt64} (h : BSub y u) (r : UInt64) : BSub y (u ||| r) := by
  intro j hj; simp only [UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true]; exact Or.inl (h j hj)

theorem BSub.or_self (u r : UInt64) : BSub r (u ||| r) := by
  intro j hj; simp only [UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true]; exact Or.inr hj

theorem nat_le_of_testBit {x y : Nat} (h : ∀ j, x.testBit j = true → y.testBit j = true) : x ≤ y := by
  have : x &&& y = x := Nat.eq_of_testBit_eq (fun j => by
    rw [Nat.testBit_and]; cases hx : x.testBit j
    · rfl
    · simp [h j hx])
  rw [← this]; exact Nat.and_le_right

/-- The byte of `r` at bit offset `i` (the digit of a radix pass). -/
def dig (i r : UInt64) : Nat := ((r >>> i) &&& 255).toNat

theorem BSub.dig_le {a b : UInt64} (h : BSub a b) (i : UInt64) : dig i a ≤ dig i b := by
  unfold dig
  apply nat_le_of_testBit
  intro j hj
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight,
    Bool.and_eq_true] at hj ⊢
  exact ⟨h _ hj.1, hj.2⟩

theorem dig_lt (i r : UInt64) : dig i r < 256 := by
  unfold dig
  rw [UInt64.toNat_and]
  have := @Nat.and_le_right (r >>> i).toNat (255 : UInt64).toNat
  have h255 : (255 : UInt64).toNat = 255 := rfl
  omega

section
variable {α : Type} [Inhabited α]

theorem map_range_getElem! (b : Array α) : (List.range b.size).map (fun j => b[j]!) = b.toList := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    simp at h1
    exact getElem!_pos b j h1

/-- An array whose entry at `pos j` is `src[j]` for an injection `pos` of `[0, n)` into itself is a
permutation of `src`. -/
theorem perm_of_pos (src dst : Array α) (pos : Nat → Nat) (hs : dst.size = src.size)
    (hb : ∀ j, j < src.size → pos j < src.size)
    (hinj : ∀ j1 j2, j1 < src.size → j2 < src.size → pos j1 = pos j2 → j1 = j2)
    (h : ∀ j, j < src.size → dst[pos j]! = src[j]!) : dst.toList.Perm src.toList := by
  have hnd : ((List.range src.size).map pos).Nodup := by
    apply List.pairwise_map.2
    exact List.nodup_range.imp_of_mem (fun ha hb' hne heq =>
      hne (hinj _ _ (List.mem_range.1 ha) (List.mem_range.1 hb') heq))
  have hfwd : ∀ m, m ∈ (List.range src.size).map pos → m ∈ List.range src.size := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
    exact List.mem_range.2 (hb j (List.mem_range.1 hj))
  have hmem : ∀ m, m ∈ (List.range src.size).map pos ↔ m ∈ List.range src.size := by
    intro m
    refine ⟨hfwd m, fun hm => ?_⟩
    apply Classical.byContradiction
    intro hn
    have hsub : (List.range src.size).map pos ⊆ (List.range src.size).erase m := by
      intro x hx
      have hxm : x ≠ m := fun e => hn (e ▸ hx)
      exact (List.mem_erase_of_ne hxm).2 (hfwd x hx)
    have := hnd.length_le_of_subset hsub
    rw [List.length_erase_of_mem hm] at this
    simp at this
    have := List.mem_range.1 hm
    omega
  have hp : ((List.range src.size).map pos).Perm (List.range src.size) :=
    (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 hmem
  have h1 := hp.map (fun j => dst[j]!)
  rw [← hs, map_range_getElem!, hs, List.map_map] at h1
  have h2 : (List.range src.size).map ((fun j => dst[j]!) ∘ pos) = (List.range src.size).map (fun j => src[j]!) := by
    apply List.map_congr_left
    intro j hj
    exact h j (List.mem_range.1 hj)
  rw [h2, map_range_getElem!] at h1
  exact h1.symm

end

section

variable {α : Type}

theorem countP_lt_succ (f : α → Nat) (L : List α) (d : Nat) :
    L.countP (fun x => decide (f x < d + 1)) =
      L.countP (fun x => decide (f x < d)) + L.countP (fun x => decide (f x = d)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, ih]
    by_cases h1 : f x < d
    · have : f x ≠ d := by omega
      simp [h1, this, show f x < d + 1 by omega]; omega
    · by_cases h2 : f x = d
      · simp [h2]; omega
      · simp [h1, h2, show ¬ f x < d + 1 by omega]

theorem countP_lt_mono (f : α → Nat) (L : List α) {d d' : Nat} (h : d ≤ d') :
    L.countP (fun x => decide (f x < d)) ≤ L.countP (fun x => decide (f x < d')) := by
  apply List.countP_mono_left
  intro x _ hx
  simp at hx ⊢; omega

theorem countP_take_succ (p : α → Bool) (L : List α) {j : Nat} (hj : j < L.length) :
    (L.take (j + 1)).countP p = (L.take j).countP p + if p L[j] then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.countP_append,
    List.countP_singleton]

theorem countP_take_mono (p : α → Bool) (L : List α) {j j' : Nat} (h : j ≤ j') :
    (L.take j).countP p ≤ (L.take j').countP p := by
  apply List.Sublist.countP_le
  have : L.take j = (L.take j').take j := by rw [List.take_take]; congr 1; omega
  rw [this]; exact List.take_sublist _ _

/-- Destination of the `j`-th element in a stable counting-sort pass by digit `f`. -/
def posOf [Inhabited α] (src : Array α) (f : α → Nat) (j : Nat) : Nat :=
  src.toList.countP (fun x => decide (f x < f src[j]!)) +
    (src.toList.take j).countP (fun x => decide (f x = f src[j]!))

theorem take_countP_lt [Inhabited α] (src : Array α) (f : α → Nat) {j : Nat} (hj : j < src.size) :
    (src.toList.take j).countP (fun x => decide (f x = f src[j]!)) <
      src.toList.countP (fun x => decide (f x = f src[j]!)) := by
  have h1 := countP_take_succ (fun x => decide (f x = f src[j]!)) src.toList (j := j) (by simpa using hj)
  have h2 : (src.toList.take (j + 1)).countP (fun x => decide (f x = f src[j]!)) ≤
      src.toList.countP (fun x => decide (f x = f src[j]!)) :=
    List.Sublist.countP_le (List.take_sublist _ _)
  have h3 : src.toList[j]'(by simpa using hj) = src[j]! := by
    simp only [Array.getElem_toList]; exact (getElem!_pos src j hj).symm
  simp only [h3, decide_true, ite_true] at h1
  omega

theorem posOf_lt_succ [Inhabited α] (src : Array α) (f : α → Nat) {j : Nat} (hj : j < src.size) :
    posOf src f j < src.toList.countP (fun x => decide (f x < f src[j]! + 1)) := by
  unfold posOf
  rw [countP_lt_succ]
  have := take_countP_lt src f hj
  omega

theorem posOf_lt [Inhabited α] (src : Array α) (f : α → Nat) {j : Nat} (hj : j < src.size) :
    posOf src f j < src.size := by
  have h1 := posOf_lt_succ src f hj
  have h2 := @List.countP_le_length _ (fun x => decide (f x < f src[j]! + 1)) src.toList
  simp only [Array.length_toList] at h2
  omega

theorem posOf_strict [Inhabited α] (src : Array α) (f : α → Nat) {j1 j2 : Nat} (hj1 : j1 < src.size)
    (h : f src[j1]! < f src[j2]! ∨ (f src[j1]! = f src[j2]! ∧ j1 < j2)) : posOf src f j1 < posOf src f j2 := by
  rcases h with h | ⟨h, hlt⟩
  · have h1 := posOf_lt_succ src f hj1
    have h2 := countP_lt_mono f src.toList (show f src[j1]! + 1 ≤ f src[j2]! by omega)
    have h3 : src.toList.countP (fun x => decide (f x < f src[j2]!)) ≤ posOf src f j2 := by
      unfold posOf; omega
    omega
  · unfold posOf
    rw [h]
    have h1 := countP_take_succ (fun x => decide (f x = f src[j2]!)) src.toList (j := j1) (by simpa using hj1)
    have h3 : src.toList[j1]'(by simpa using hj1) = src[j1]! := by
      simp only [Array.getElem_toList]; exact (getElem!_pos src j1 hj1).symm
    simp only [h3, h, decide_true, ite_true] at h1
    have h2 := countP_take_mono (fun x => decide (f x = f src[j2]!)) src.toList (show j1 + 1 ≤ j2 by omega)
    omega

theorem posOf_inj [Inhabited α] (src : Array α) (f : α → Nat) {j1 j2 : Nat} (hj1 : j1 < src.size)
    (hj2 : j2 < src.size) (h : posOf src f j1 = posOf src f j2) : j1 = j2 := by
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_trichotomy (f src[j1]!) (f src[j2]!) with h' | h' | h'
  · have := posOf_strict src f hj1 (Or.inl h'); omega
  · rcases Nat.lt_or_gt_of_ne hne with h'' | h''
    · have := posOf_strict src f hj1 (Or.inr ⟨h', h''⟩); omega
    · have := posOf_strict src f hj2 (Or.inr ⟨h'.symm, h''⟩); omega
  · have := posOf_strict src f hj2 (Or.inl h'); omega

end

section
variable {α : Type} [Inhabited α]

theorem drop_eq_cons (src : Array α) {k : Nat} (hk : k < src.size) :
    src.toList.drop k = src[k]! :: src.toList.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hk)]
  simp only [Array.getElem_toList]
  rw [getElem!_pos src k hk]

theorem getElem!_modify_succ (c : Array Nat) {j : Nat} (hj : j < c.size) (d : Nat) :
    (c.modify j (· + 1))[d]! = c[d]! + if j = d then 1 else 0 := by
  by_cases hd : d < c.size
  · rw [getElem!_pos _ d (by simpa using hd), Array.getElem_modify, getElem!_pos c d hd]
    split <;> simp
  · rw [getElem!_neg _ d (by simpa using hd), getElem!_neg c d hd]
    have : j ≠ d := by omega
    simp [this]

theorem countLoop_count (rank : α → UInt64) (src : Array α) (n : Nat) (hn : n = src.size) (i : UInt64)
    (bounded : Bool) : ∀ k count sorted last lower upper, count.size = 256 →
    (countLoop rank src 0 n i bounded k count sorted last lower upper).count.size = 256 ∧
    ∀ d, (countLoop rank src 0 n i bounded k count sorted last lower upper).count[d]! =
      count[d]! + (src.toList.drop k).countP (fun x => decide (dig i (rank x) = d)) := by
  intro k count sorted last lower upper
  fun_induction countLoop rank src 0 n i bounded k count sorted last lower upper with
  | case1 k count sorted last lower upper hk r lower' upper' m unsorted last' count' ih =>
    intro hc
    have hm : m.toNat < count.size := by rw [hc]; exact dig_lt i r
    obtain ⟨ih1, ih2⟩ := ih (by simp [count', hc])
    refine ⟨ih1, fun d => ?_⟩
    rw [ih2 d, drop_eq_cons src (k := k) (by omega), List.countP_cons]
    simp only [count', getElem!_modify_succ count hm d]
    have hr : r = rank src[k]! := by simp [r, RadixBuf.get]
    have hmd : m.toNat = dig i (rank src[k]!) := by simp [m, hr, dig]
    rw [hmd]
    by_cases h : dig i (rank src[k]!) = d <;> (simp [h]; try omega)
  | case2 k count sorted last lower upper hk =>
    intro hc
    refine ⟨hc, fun d => ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp

theorem countLoop_bounded (rank : α → UInt64) (src : Array α) (n : Nat) (i : UInt64) :
    ∀ k count sorted last lower upper,
    (countLoop rank src 0 n i true k count sorted last lower upper).lower = lower ∧
    (countLoop rank src 0 n i true k count sorted last lower upper).upper = upper := by
  intro k count sorted last lower upper
  fun_induction countLoop rank src 0 n i true k count sorted last lower upper with
  | case1 k count sorted last lower upper hk r lower' upper' m unsorted last' count' ih =>
    exact ih
  | case2 => exact ⟨rfl, rfl⟩

theorem countLoop_unbounded (rank : α → UInt64) (src : Array α) (n : Nat) (hn : n = src.size) (i : UInt64) :
    ∀ k count sorted last lower upper,
    (∀ y, BSub lower y → BSub (countLoop rank src 0 n i false k count sorted last lower upper).lower y) ∧
    (∀ y, BSub y upper → BSub y (countLoop rank src 0 n i false k count sorted last lower upper).upper) ∧
    ∀ x ∈ src.toList.drop k,
      BSub (countLoop rank src 0 n i false k count sorted last lower upper).lower (rank x) ∧
      BSub (rank x) (countLoop rank src 0 n i false k count sorted last lower upper).upper := by
  intro k count sorted last lower upper
  fun_induction countLoop rank src 0 n i false k count sorted last lower upper with
  | case1 k count sorted last lower upper hk r lower' upper' m unsorted last' count' ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hl : lower' = lower &&& r := rfl
    have hu : upper' = upper ||| r := rfl
    have hr : r = rank src[k]! := by simp [r, RadixBuf.get]
    refine ⟨fun y hy => ih1 y (hl ▸ hy.and_left r), fun y hy => ih2 y (hu ▸ hy.or_right r), ?_⟩
    rw [drop_eq_cons src (k := k) (by omega)]
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · subst hx
      rw [← hr]
      exact ⟨ih1 r (hl ▸ BSub.and_self lower r), ih2 r (hu ▸ BSub.or_self upper r)⟩
    · exact ih3 x hx
  | case2 k count sorted last lower upper hk =>
    refine ⟨fun y hy => hy, fun y hy => hy, ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp

end

section
variable {α : Type}

theorem getElem!_set!_eq [Inhabited α] (c : Array α) (j d : Nat) (v : α) :
    (c.set! j v)[d]! = if j = d ∧ d < c.size then v else c[d]! := by
  by_cases h : j = d
  · subst h
    by_cases hj : j < c.size
    · rw [Array.getElem!_set!_self _ _ _ hj]; simp [hj]
    · simp only [hj, and_false, ite_false]
      rw [getElem!_neg _ j (by simpa using hj), getElem!_neg c j hj]
  · rw [Array.getElem!_set!_ne _ _ _ _ h]; simp [h]

def resetF (lo hi : Nat) (c : Array Nat) : Array Nat :=
  (List.range' lo (hi - lo)).foldl (fun s j => s.set! j 0) c

def prefixF (lo hi : Nat) (c : Array Nat) (p : Nat) : Array Nat × Nat :=
  (List.range' lo (hi - lo)).foldl (fun s j => (s.1.set! j s.2, s.2 + s.1[j]!)) (c, p)

theorem forIn_range_yield {σ : Type} (lo hi : Nat) (init : σ) (f : Nat → σ → σ) :
    forIn (m := Id) [lo:hi] init (fun j s => ForInStep.yield (f j s)) =
      (List.range' lo (hi - lo)).foldl (fun s j => f j s) init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact (List.forIn_pure_yield_eq_foldl (m := Id) _ _).trans (by simp [Std.Legacy.Range.size]; rfl)

theorem forIn_reset (lo hi : Nat) (c : Array Nat) :
    forIn (m := Id) [lo:hi] c (fun j s => ForInStep.yield (s.set! j 0)) = resetF lo hi c :=
  forIn_range_yield lo hi c (fun j s => s.set! j 0)

theorem forIn_prefix (lo hi : Nat) (c : Array Nat) (p : Nat) :
    forIn (m := Id) [lo:hi] (c, p) (fun j s => ForInStep.yield (s.fst.set! j s.snd, s.snd + s.fst[j]!)) =
      prefixF lo hi c p :=
  forIn_range_yield lo hi (c, p) (fun j s => (s.fst.set! j s.snd, s.snd + s.fst[j]!))

theorem resetF_aux (lo k : Nat) (c : Array Nat) (hz : ∀ d : Nat, d < lo ∨ lo + k ≤ d → c[d]! = 0) :
    ∀ d : Nat, ((List.range' lo k).foldl (fun s j => s.set! j 0) c)[d]! = 0 := by
  induction k generalizing lo c with
  | zero => intro d; exact hz d (by omega)
  | succ k ih =>
    rw [List.range'_succ, List.foldl_cons]
    apply ih
    intro d hd
    rw [getElem!_set!_eq]
    split
    · rfl
    · by_cases e : lo = d
      · subst e
        by_cases hl : lo < c.size
        · simp_all
        · exact getElem!_neg c lo hl
      · exact hz d (by omega)

theorem resetF_size (lo hi : Nat) (c : Array Nat) : (resetF lo hi c).size = c.size := by
  unfold resetF
  generalize hi - lo = k
  induction k generalizing lo c with
  | zero => rfl
  | succ k ih => rw [List.range'_succ, List.foldl_cons, ih]; simp

theorem resetF_zero (lo hi : Nat) (c : Array Nat) (hz : ∀ d : Nat, d < lo ∨ hi ≤ d → c[d]! = 0) :
    ∀ d : Nat, (resetF lo hi c)[d]! = 0 :=
  resetF_aux lo (hi - lo) c (fun d hd => hz d (by omega))

theorem prefixF_aux (F G : Nat → Nat) (hF : ∀ d, F (d + 1) = F d + G d) (lo k : Nat) (c : Array Nat) (p : Nat)
    (hc : ∀ d : Nat, lo ≤ d → c[d]! = G d) (hp : p = F lo) (hsz : lo + k ≤ c.size) :
    ((List.range' lo k).foldl (fun s j => (s.1.set! j s.2, s.2 + s.1[j]!)) (c, p)).1.size = c.size ∧
    ∀ d : Nat, ((List.range' lo k).foldl (fun s j => (s.1.set! j s.2, s.2 + s.1[j]!)) (c, p)).1[d]! =
      if lo ≤ d ∧ d < lo + k then F d else c[d]! := by
  induction k generalizing lo c p with
  | zero => exact ⟨rfl, fun d => by simp; omega⟩
  | succ k ih =>
    rw [List.range'_succ, List.foldl_cons]
    have hlo : lo < c.size := by omega
    obtain ⟨ih1, ih2⟩ := ih (lo + 1) (c.set! lo p) (p + c[lo]!)
      (fun d hd => by rw [getElem!_set!_eq]; simp [show lo ≠ d by omega]; exact hc d (by omega))
      (by rw [hF, hp, hc lo (Nat.le_refl _)]) (by simp; omega)
    refine ⟨by rw [ih1]; simp, fun d => ?_⟩
    rw [ih2 d, getElem!_set!_eq]
    by_cases e : lo = d
    · subst e; simp [hlo, hp]
    · simp only [e, false_and, ite_false]
      by_cases h1 : lo + 1 ≤ d ∧ d < lo + 1 + k
      · simp only [h1, and_self, ite_true]; rw [ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem prefixF_spec (F G : Nat → Nat) (hF : ∀ d, F (d + 1) = F d + G d) (lo hi : Nat) (c : Array Nat)
    (hc : ∀ d : Nat, lo ≤ d → c[d]! = G d) (hlo : lo ≤ c.size) (hsz : hi ≤ c.size) :
    (prefixF lo hi c (F lo)).1.size = c.size ∧
    ∀ d : Nat, (prefixF lo hi c (F lo)).1[d]! = if lo ≤ d ∧ d < hi then F d else c[d]! := by
  obtain ⟨h1, h2⟩ := prefixF_aux F G hF lo (hi - lo) c (F lo) hc rfl (by omega)
  refine ⟨h1, fun d => ?_⟩
  rw [prefixF, h2 d]
  by_cases h : lo ≤ d ∧ d < hi
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

end

section
variable {α : Type} [Inhabited α]

/-- Scatter invariant after `k` elements: the counter of every occurring digit is the slot of the next
element with that digit. -/
def ScatInv (rank : α → UInt64) (i : UInt64) (src : Array α) (k : Nat) (count : Array Nat) : Prop :=
  ∀ x ∈ src.toList, count[dig i (rank x)]! =
    src.toList.countP (fun y => decide (dig i (rank y) < dig i (rank x))) +
      (src.toList.take k).countP (fun y => decide (dig i (rank y) = dig i (rank x)))

theorem getElem!_mem_toList (src : Array α) {k : Nat} (hk : k < src.size) : src[k]! ∈ src.toList := by
  rw [getElem!_pos src k hk]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hk)

theorem toList_getElem_eq (src : Array α) {k : Nat} (hk : k < src.toList.length) : src.toList[k] = src[k]! := by
  simp only [Array.getElem_toList]; exact (getElem!_pos src k (by simpa using hk)).symm

theorem ScatInv.pos {rank : α → UInt64} {i : UInt64} {src : Array α} {k : Nat} {count : Array Nat}
    (h : ScatInv rank i src k count) (hk : k < src.size) :
    count[dig i (rank src[k]!)]! = posOf src (fun x => dig i (rank x)) k :=
  h _ (getElem!_mem_toList src hk)

theorem ScatInv.step {rank : α → UInt64} {i : UInt64} {src : Array α} {k : Nat} {count : Array Nat}
    (h : ScatInv rank i src k count) (hk : k < src.size) (hc : count.size = 256) :
    ScatInv rank i src (k + 1) (count.set! (dig i (rank src[k]!)) (count[dig i (rank src[k]!)]! + 1)) := by
  intro x hx
  rw [countP_take_succ _ _ (by simpa using hk), toList_getElem_eq src (by simpa using hk), getElem!_set!_eq]
  by_cases e : dig i (rank src[k]!) = dig i (rank x)
  · have := h _ (getElem!_mem_toList src hk)
    rw [e] at this
    rw [ite_eq_left ⟨e, by rw [hc]; exact dig_lt i (rank x)⟩, e, this]
    simp
    omega
  · rw [ite_eq_right (fun h' => e h'.1), h x hx]
    simp [e]

theorem scatterLoop_count (rank : α → UInt64) (src : Array α) (n : Nat) (hn : n = src.size) (i : UInt64) :
    ∀ dst k count, (scatterLoop rank src 0 dst 0 n i k count).2.size = count.size ∧
    ∀ d : Nat, (∀ x ∈ src.toList, dig i (rank x) ≠ d) →
      (scatterLoop rank src 0 dst 0 n i k count).2[d]! = count[d]! := by
  intro dst k count
  fun_induction scatterLoop rank src 0 dst 0 n i k count with
  | case1 dst k count hk x m p count' ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hx : x = src[k]! := by simp [x, RadixBuf.get]
    refine ⟨by rw [ih1]; simp [count'], fun d hd => ?_⟩
    rw [ih2 d hd]
    simp only [count']
    rw [getElem!_set!_eq, ite_eq_right]
    intro ⟨e, _⟩
    exact hd x (hx ▸ getElem!_mem_toList src (by omega)) e
  | case2 => exact ⟨rfl, fun _ _ => rfl⟩

theorem scatterLoop_frame (rank : α → UInt64) (src : Array α) (n : Nat) (hn : n = src.size) (i : UInt64) :
    ∀ dst k count, count.size = 256 → ScatInv rank i src k count → ∀ q : Nat,
    (∀ j, k ≤ j → j < n → posOf src (fun x => dig i (rank x)) j ≠ q) →
    (scatterLoop rank src 0 dst 0 n i k count).1[q]! = dst[q]! := by
  intro dst k count
  fun_induction scatterLoop rank src 0 dst 0 n i k count with
  | case1 dst k count hk x m p count' ih =>
    intro hc hinv q hq
    have hx : x = src[k]! := by simp [x, RadixBuf.get]
    have hp : p = posOf src (fun x => dig i (rank x)) k := by
      show count[dig i (rank x)]! = _; rw [hx]; exact hinv.pos (by omega)
    have hc' : count'.size = 256 := by simp [count', hc]
    have hinv' : ScatInv rank i src (k + 1) count' := by
      show ScatInv rank i src (k + 1) (count.set! (dig i (rank x)) (count[dig i (rank x)]! + 1))
      rw [hx]; exact hinv.step (by omega) hc
    rw [ih hc' hinv' q (fun j h1 h2 => hq j (by omega) h2)]
    show (dst.set! (0 + p) x)[q]! = dst[q]!
    rw [Array.getElem!_set!_ne]
    rw [Nat.zero_add, hp]; exact hq k (Nat.le_refl _) hk
  | case2 => intros; rfl

theorem scatterLoop_place (rank : α → UInt64) (src : Array α) (n : Nat) (hn : n = src.size) (i : UInt64) :
    ∀ dst k count, count.size = 256 → ScatInv rank i src k count → dst.size = src.size →
    ∀ j, k ≤ j → j < n →
    (scatterLoop rank src 0 dst 0 n i k count).1[posOf src (fun x => dig i (rank x)) j]! = src[j]! := by
  intro dst k count
  fun_induction scatterLoop rank src 0 dst 0 n i k count with
  | case1 dst k count hk x m p count' ih =>
    intro hc hinv hd j hj1 hj2
    have hx : x = src[k]! := by simp [x, RadixBuf.get]
    have hp : p = posOf src (fun x => dig i (rank x)) k := by
      show count[dig i (rank x)]! = _; rw [hx]; exact hinv.pos (by omega)
    have hc' : count'.size = 256 := by simp [count', hc]
    have hinv' : ScatInv rank i src (k + 1) count' := by
      show ScatInv rank i src (k + 1) (count.set! (dig i (rank x)) (count[dig i (rank x)]! + 1))
      rw [hx]; exact hinv.step (by omega) hc
    by_cases e : j = k
    · obtain rfl := e
      rw [scatterLoop_frame rank src n hn i _ (j + 1) count' hc' hinv' _ (fun j' h1 h2 heq => by
        have := posOf_inj src (fun x => dig i (rank x)) (j1 := j') (j2 := j) (by omega) (by omega) heq
        omega)]
      show (dst.set! (0 + p) x)[posOf src (fun x => dig i (rank x)) j]! = src[j]!
      rw [Nat.zero_add, hp, Array.getElem!_set!_self _ _ _ (by rw [hd]; exact posOf_lt src _ (by omega)), hx]
    · exact ih hc' hinv' (by show (dst.set! _ x).size = _; simp [hd]) j (by omega) hj2
  | case2 => intro _ _ _ j hj1 hj2; omega

/-- One counted and scattered pass: the destination is a permutation of the source and the counts stay zero
outside `[ml, mu]`. -/
theorem pass_scatter (rank : α → UInt64) (i : UInt64) (src dst : Array α) (n : Nat) (hn : n = src.size)
    (hd : dst.size = src.size) (c : Array Nat) (hc : c.size = 256) (ml mu : Nat) (hml : ml < 256) (hmu : mu < 256)
    (hrange : ∀ x ∈ src.toList, ml ≤ dig i (rank x) ∧ dig i (rank x) ≤ mu)
    (hcnt : ∀ d : Nat, c[d]! = src.toList.countP (fun x => decide (dig i (rank x) = d))) :
    (scatterLoop rank src 0 dst 0 n i 0 (prefixF ml (mu + 1) c 0).1).1.toList.Perm src.toList ∧
    (scatterLoop rank src 0 dst 0 n i 0 (prefixF ml (mu + 1) c 0).1).1.size = src.size ∧
    (scatterLoop rank src 0 dst 0 n i 0 (prefixF ml (mu + 1) c 0).1).2.size = 256 ∧
    ∀ d : Nat, d < ml ∨ mu < d → (scatterLoop rank src 0 dst 0 n i 0 (prefixF ml (mu + 1) c 0).1).2[d]! = 0 := by
  have h0 : (0 : Nat) = src.toList.countP (fun x => decide (dig i (rank x) < ml)) := by
    symm; apply List.countP_eq_zero.2
    intro x hx; have := (hrange x hx).1; simp; omega
  obtain ⟨hp1, hp2⟩ := prefixF_spec (fun d => src.toList.countP (fun x => decide (dig i (rank x) < d)))
    (fun d => src.toList.countP (fun x => decide (dig i (rank x) = d)))
    (fun d => countP_lt_succ _ _ d) ml (mu + 1) c (fun d _ => hcnt d) (by omega) (by omega)
  rw [← h0] at hp1 hp2
  generalize hc2 : (prefixF ml (mu + 1) c 0).1 = c2 at hp1 hp2
  have hinv : ScatInv rank i src 0 c2 := by
    intro x hx
    rw [hp2, ite_eq_left (by have := hrange x hx; omega)]
    simp
  have hc2s : c2.size = 256 := by rw [hp1, hc]
  obtain ⟨hs1, hs2⟩ := scatterLoop_count rank src n hn i dst 0 c2
  refine ⟨?_, by rw [scatterLoop_size]; exact hd, by rw [hs1, hc2s], fun d hd' => ?_⟩
  · apply perm_of_pos src _ (posOf src (fun x => dig i (rank x))) (by rw [scatterLoop_size]; exact hd)
      (fun j hj => posOf_lt src _ hj) (fun j1 j2 h1 h2 h => posOf_inj src _ h1 h2 h)
    intro j hj
    exact scatterLoop_place rank src n hn i dst 0 c2 hc2s hinv hd j (Nat.zero_le _) (by omega)
  · have hno : ∀ x ∈ src.toList, dig i (rank x) ≠ d := by
      intro x hx e; have := hrange x hx; omega
    rw [hs2 d hno, hp2, ite_eq_right (by omega), hcnt]
    exact List.countP_eq_zero.2 (fun x hx => by simpa using hno x hx)

end

section
variable {α : Type} [Inhabited α]

theorem copyLoop_size' (src : Array α) (n : Nat) : ∀ dst k, (copyLoop src 0 dst 0 n k).size = dst.size := by
  intro dst k
  fun_induction copyLoop src 0 dst 0 n k with
  | case1 dst k hk ih => rw [ih]; exact Array.size_set! _ _ _
  | case2 => rfl

theorem copyLoop_frame (src : Array α) (n : Nat) :
    ∀ dst k, ∀ j, j < k → (copyLoop src 0 dst 0 n k)[j]! = dst[j]! := by
  intro dst k
  fun_induction copyLoop src 0 dst 0 n k with
  | case1 dst k hk ih =>
    intro j hj
    rw [ih j (by omega)]
    show (dst.set! (0 + k) (src[0 + k]!))[j]! = dst[j]!
    exact Array.getElem!_set!_ne _ _ _ _ (by omega)
  | case2 => intros; rfl

theorem copyLoop_get (src : Array α) (n : Nat) :
    ∀ dst k, n ≤ dst.size → ∀ j, k ≤ j → j < n → (copyLoop src 0 dst 0 n k)[j]! = src[j]! := by
  intro dst k
  fun_induction copyLoop src 0 dst 0 n k with
  | case1 dst k hk ih =>
    intro hd j hj1 hj2
    by_cases e : j = k
    · obtain rfl := e
      rw [copyLoop_frame src n _ (j + 1) j (by omega)]
      show (dst.set! (0 + j) (src[0 + j]!))[j]! = src[j]!
      rw [Nat.zero_add, Array.getElem!_set!_self _ _ _ (by omega)]
    · exact ih (by show n ≤ (dst.set! _ _).size; simp; omega) j (by omega) hj2
  | case2 => intro _ j hj1 hj2; omega

theorem copyLoop_perm (src dst : Array α) (n : Nat) (hn : n = src.size) (hd : dst.size = src.size) :
    (copyLoop src 0 dst 0 n 0).toList.Perm src.toList :=
  perm_of_pos src _ id (by rw [copyLoop_size']; exact hd) (fun j hj => hj) (fun _ _ _ _ h => h)
    (fun j hj => copyLoop_get src n dst 0 (by omega) j (Nat.zero_le _) (by omega))

/-- Loop invariant of the passes of `radixSortCore` on the whole array `a0`. -/
structure InvS (rank : α → UInt64) (a0 : Array α) (a t : Array α) (allocated inA : Bool) (count : Array Nat)
    (mlower mupper : UInt64) (bounded : Bool) (upper lower : UInt64) : Prop where
  sa : a.size = a0.size
  st : allocated = true → t.size = a0.size
  al : inA = false → allocated = true
  perm : (if inA = true then a else t).toList.Perm a0.toList
  sc : count.size = 256
  mu : mupper.toNat < 256
  zero : ∀ d : Nat, d < mlower.toNat ∨ mupper.toNat < d → count[d]! = 0
  bnd : bounded = true → ∀ x ∈ a0.toList, BSub lower (rank x) ∧ BSub (rank x) upper

/-- Facts after the counting loop of a pass over the current data `cur`. -/
structure CountOK (rank : α → UInt64) (a0 : Array α) (i : UInt64) (cur : Array α) (res : CountResult) : Prop where
  size : cur.size = a0.size
  perm : cur.toList.Perm a0.toList
  csize : res.count.size = 256
  cnt : ∀ d : Nat, res.count[d]! = cur.toList.countP (fun x => decide (dig i (rank x) = d))
  bnd : ∀ x ∈ a0.toList, BSub res.lower (rank x) ∧ BSub (rank x) res.upper

omit [Inhabited α] in
theorem CountOK.range {rank : α → UInt64} {a0 : Array α} {i : UInt64} {cur : Array α} {res : CountResult}
    (h : CountOK rank a0 i cur res) :
    ∀ x ∈ cur.toList, dig i res.lower ≤ dig i (rank x) ∧ dig i (rank x) ≤ dig i res.upper := by
  intro x hx
  have := h.bnd x (h.perm.mem_iff.1 hx)
  exact ⟨this.1.dig_le i, this.2.dig_le i⟩

theorem post_count {rank : α → UInt64} {a0 a t : Array α} {allocated inA : Bool} {count : Array Nat}
    {mlower mupper : UInt64} {bounded : Bool} {upper lower : UInt64}
    (h : InvS rank a0 a t allocated inA count mlower mupper bounded upper lower) (i : UInt64) :
    CountOK rank a0 i (if inA = true then a else t)
      (countLoop rank (if inA = true then a else t) 0 (a0.size - 0) i bounded 0
        (resetF mlower.toNat (mupper.toNat + 1) count) true 0 lower upper) := by
  have hcs : (if inA = true then a else t).size = a0.size := by
    cases inA
    · exact h.st (h.al rfl)
    · exact h.sa
  have hp := h.perm
  generalize (if inA = true then a else t) = cur at hcs hp
  have hn : a0.size - 0 = cur.size := by omega
  have hz := resetF_zero mlower.toNat (mupper.toNat + 1) count (fun d hd => h.zero d (by omega))
  have hs : (resetF mlower.toNat (mupper.toNat + 1) count).size = 256 := by rw [resetF_size, h.sc]
  obtain ⟨c1, c2⟩ := countLoop_count rank cur (a0.size - 0) hn i bounded 0 _ true 0 lower upper hs
  refine ⟨hcs, hp, c1, fun d => by rw [c2 d, hz d]; simp, ?_⟩
  intro x hx
  cases bounded
  · obtain ⟨-, -, h3⟩ := countLoop_unbounded rank cur (a0.size - 0) hn i 0
      (resetF mlower.toNat (mupper.toNat + 1) count) true 0 lower upper
    exact h3 x (by simpa using hp.mem_iff.2 hx)
  · obtain ⟨e1, e2⟩ := countLoop_bounded rank cur (a0.size - 0) i 0
      (resetF mlower.toNat (mupper.toNat + 1) count) true 0 lower upper
    rw [e1, e2]; exact h.bnd rfl x hx

end

section
variable {α : Type} [Inhabited α]

omit [Inhabited α] in
theorem inv_noscatter {rank : α → UInt64} {a0 a t : Array α} {allocated inA : Bool} {count : Array Nat}
    {mlower mupper : UInt64} {bounded : Bool} {upper lower : UInt64} {i : UInt64} {cur : Array α}
    {res : CountResult} {b' : Bool}
    (h : InvS rank a0 a t allocated inA count mlower mupper bounded upper lower)
    (pc : CountOK rank a0 i cur res) :
    InvS rank a0 a t allocated inA res.count (res.lower >>> i &&& 255) (res.upper >>> i &&& 255) b'
      res.upper res.lower where
  sa := h.sa
  st := h.st
  al := h.al
  perm := h.perm
  sc := pc.csize
  mu := dig_lt i res.upper
  zero := fun d hd => by
    rw [pc.cnt d]
    apply List.countP_eq_zero.2
    intro x hx
    have := pc.range x hx
    have h1 : dig i res.lower = (res.lower >>> i &&& 255).toNat := rfl
    have h2 : dig i res.upper = (res.upper >>> i &&& 255).toNat := rfl
    simp only [decide_eq_true_eq]; omega
  bnd := fun _ => pc.bnd

theorem inv_scatterA {rank : α → UInt64} {a0 a t : Array α} {allocated inA : Bool} {count : Array Nat}
    {mlower mupper : UInt64} {bounded : Bool} {upper lower : UInt64} {i : UInt64} {cur : Array α}
    {res : CountResult} {b' : Bool}
    (h : InvS rank a0 a t allocated inA count mlower mupper bounded upper lower)
    (pc : CountOK rank a0 i cur res) (hcur : (if inA = true then a else t) = cur) (hinA : inA = true)
    (ts : Array α) (hts : ts.size = a0.size) (alloc' : Bool) (ha' : alloc' = true) (n : Nat) (hn : n = a0.size) :
    InvS rank a0 a
      (scatterLoop rank a 0 ts 0 n i 0
        (prefixF (res.lower >>> i &&& 255).toNat ((res.upper >>> i &&& 255).toNat + 1) res.count 0).1).1
      alloc' (!inA)
      (scatterLoop rank a 0 ts 0 n i 0
        (prefixF (res.lower >>> i &&& 255).toNat ((res.upper >>> i &&& 255).toNat + 1) res.count 0).1).2
      (res.lower >>> i &&& 255) (res.upper >>> i &&& 255) b' res.upper res.lower := by
  simp only [hinA, ite_true] at hcur
  subst hcur
  obtain ⟨p1, p2, p3, p4⟩ := pass_scatter rank i a ts n (by rw [hn, h.sa]) (by rw [hts, h.sa]) res.count pc.csize
    (dig i res.lower) (dig i res.upper) (dig_lt _ _) (dig_lt _ _) pc.range pc.cnt
  exact {
    sa := h.sa
    st := fun _ => p2.trans h.sa
    al := fun _ => ha'
    perm := by simp only [hinA, Bool.not_true]; exact p1.trans pc.perm
    sc := p3
    mu := dig_lt i res.upper
    zero := p4
    bnd := fun _ => pc.bnd }

theorem inv_scatterB {rank : α → UInt64} {a0 a t : Array α} {allocated inA : Bool} {count : Array Nat}
    {mlower mupper : UInt64} {bounded : Bool} {upper lower : UInt64} {i : UInt64} {cur : Array α}
    {res : CountResult} {b' : Bool}
    (h : InvS rank a0 a t allocated inA count mlower mupper bounded upper lower)
    (pc : CountOK rank a0 i cur res) (hcur : (if inA = true then a else t) = cur) (hinA : inA = false)
    (n : Nat) (hn : n = a0.size) :
    InvS rank a0
      (scatterLoop rank t 0 a 0 n i 0
        (prefixF (res.lower >>> i &&& 255).toNat ((res.upper >>> i &&& 255).toNat + 1) res.count 0).1).1
      t allocated (!inA)
      (scatterLoop rank t 0 a 0 n i 0
        (prefixF (res.lower >>> i &&& 255).toNat ((res.upper >>> i &&& 255).toNat + 1) res.count 0).1).2
      (res.lower >>> i &&& 255) (res.upper >>> i &&& 255) b' res.upper res.lower := by
  simp only [hinA, Bool.false_eq_true, ite_false] at hcur
  subst hcur
  have hts := h.st (h.al hinA)
  obtain ⟨p1, p2, p3, p4⟩ := pass_scatter rank i t a n (by rw [hn, hts]) (by rw [hts, h.sa]) res.count pc.csize
    (dig i res.lower) (dig i res.upper) (dig_lt _ _) (dig_lt _ _) pc.range pc.cnt
  exact {
    sa := p2.trans hts
    st := h.st
    al := fun e => by simp [hinA] at e
    perm := by simp only [hinA, Bool.not_false, ite_true]; exact p1.trans pc.perm
    sc := p3
    mu := dig_lt i res.upper
    zero := p4
    bnd := fun _ => pc.bnd }

theorem inv_init (rank : α → UInt64) (a0 : Array α) (lower : UInt64) :
    InvS rank a0 a0 RadixBuf.empty false true (Array.replicate 256 0) 0 255 false 0 lower where
  sa := rfl
  st := fun e => by simp at e
  al := fun e => by simp at e
  perm := by simp
  sc := by simp
  mu := by decide
  zero := fun d _ => by
    by_cases hd : d < 256
    · rw [getElem!_pos _ d (by simpa using hd)]; simp
    · rw [getElem!_neg _ d (by simpa using hd)]; rfl
  bnd := fun e => by simp at e

end

section
variable {α : Type} [Inhabited α]

theorem forIn_list_inv' {β σ : Type} (L : List β) (init : σ) (f : β → σ → Id (ForInStep σ))
    (I : σ → Prop) (h0 : I init) (hf : ∀ a s, I s → I (f a s).value) : I (forIn L init f) := by
  induction L generalizing init with
  | nil => exact h0
  | cons x xs ih =>
    simp only [List.forIn_cons]
    have := hf x init h0
    generalize f x init = r at this
    cases r with
    | done b => exact this
    | yield b => exact ih b this

theorem forIn_range_inv' {σ : Type} (r : Std.Legacy.Range) (init : σ) (f : Nat → σ → Id (ForInStep σ))
    (I : σ → Prop) (h0 : I init) (hf : ∀ a s, I s → I (f a s).value) : I (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list_inv' _ _ _ I h0 hf

theorem idbind' {σ β : Type} (x : Id σ) (f : σ → Id β) : (x >>= f) = f x := rfl
theorem idpure' {σ : Type} (x : σ) : (pure x : Id σ) = x := rfl

theorem bind_inv' {σ β : Type} (x : Id σ) (f : σ → Id β) (I : σ → Prop) (Q : β → Prop) (hx : I x)
    (hf : ∀ y, I y → Q (f y)) : Q (x >>= f) := hf x hx

theorem countLoop_ite (rank : α → UInt64) (c : Bool) (a t : Array α) (n : Nat) (i : UInt64) (b : Bool)
    (cnt : Array Nat) (l u : UInt64) :
    (if c = true then countLoop rank a 0 n i b 0 cnt true 0 l u else countLoop rank t 0 n i b 0 cnt true 0 l u) =
      countLoop rank (if c = true then a else t) 0 n i b 0 cnt true 0 l u := by
  cases c <;> rfl

/-- `InvS` on the state tuple of the pass loop. -/
def InvT (rank : α → UInt64) (a0 : Array α)
    (st : Array α × Array α × Bool × Bool × Array Nat × UInt64 × UInt64 × Bool × UInt64 × UInt64) : Prop :=
  InvS rank a0 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.1
    st.2.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.2

/-- `r` is a permutation of `a0` (kept opaque while unfolding `radixSortCore`). -/
def PermOf (a0 r : Array α) : Prop := r.toList.Perm a0.toList

theorem radixSortCore_perm_aux (bits : Nat) (rank : α → UInt64) (a0 : Array α) (lo hi : Nat) (hlo : lo = 0)
    (hhi : hi = a0.size) : PermOf a0 (radixSortCore bits rank a0 lo hi) := by
  unfold radixSortCore
  simp only [Id.run]
  split
  · exact List.Perm.refl _
  · refine bind_inv' _ _ (InvT rank a0) _ ?_ ?_
    · refine forIn_range_inv' (I := InvT rank a0) _ _ _ (inv_init rank a0 _) ?_
      intro pass ⟨a, t, allocated, inA, count, mlower, mupper, bounded, upper, lower⟩ hst
      subst hlo hhi
      dsimp only [InvT] at hst
      simp only [idbind', idpure', forIn_reset, forIn_prefix, countLoop_ite]
      split
      · exact hst
      have pc := post_count hst (8 * pass.toUInt64)
      generalize hcur : (if inA = true then a else t) = cur at pc ⊢
      generalize countLoop rank cur 0 (a0.size - 0) (8 * pass.toUInt64) bounded 0
        (resetF mlower.toNat (mupper.toNat + 1) count) true 0 lower upper = res at pc ⊢
      generalize 8 * pass.toUInt64 = i at pc ⊢
      repeat' split
      all_goals first
        | exact inv_noscatter hst pc
        | exact inv_scatterA hst pc hcur ‹_› _ (by simp [RadixBuf.copySlice, hst.sa]) _ rfl _ (by omega)
        | exact inv_scatterA hst pc hcur ‹_› _ (hst.st (by simpa using ‹¬(!allocated) = true›)) _
            (by simpa using ‹¬(!allocated) = true›) _ (by omega)
        | exact absurd (hst.al (by simpa using ‹¬inA = true›)) (by simpa using ‹(!allocated) = true›)
        | exact inv_scatterB hst pc hcur (by simpa using ‹¬inA = true›) _ (by omega)
    · intro ⟨a, t, allocated, inA, count, mlower, mupper, bounded, upper, lower⟩ hy
      subst hlo hhi
      dsimp only [InvT] at hy ⊢
      have hp := hy.perm
      cases inA
      · have hts := hy.st (hy.al rfl)
        simp only [Bool.false_eq_true, ite_false] at hp
        exact (copyLoop_perm t a (a0.size - 0) (by omega) (by rw [hy.sa, hts])).trans hp
      · simp only [ite_true] at hp
        exact hp

end

end NodupProof

open NodupProof

/-- Radix sorting a whole array (any rank width) permutes it. -/
theorem radixSortCore_perm {α : Type} [Inhabited α] (bits : Nat) (rank : α → UInt64) (a : Array α) :
    (radixSortCore bits rank a 0 a.size).toList.Perm a.toList :=
  radixSortCore_perm_aux bits rank a 0 a.size rfl rfl

theorem radixSortArray32_perm {α : Type} [Inhabited α] (rank : α → UInt32) (a : Array α) :
    (radixSortArray32 rank a).toList.Perm a.toList :=
  radixSortCore_perm 32 _ a

theorem radixSortArray64_perm {α : Type} [Inhabited α] (rank : α → UInt64) (a : Array α) :
    (radixSortArray64 rank a).toList.Perm a.toList :=
  radixSortCore_perm 64 rank a

/-- The radix sort keeps a duplicate-free array duplicate-free. -/
theorem radixSortArray32_nodup {α : Type} [Inhabited α] (rank : α → UInt32) (a : Array α)
    (h : a.toList.Nodup) : (radixSortArray32 rank a).toList.Nodup :=
  (radixSortArray32_perm rank a).nodup_iff.2 h

end Radix
end LeanKissat
