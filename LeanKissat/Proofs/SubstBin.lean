import LeanKissat.Proofs.SubstShadow

/-!
# `substitute_binaries`

Every binary clause `l ∨ o` is replaced by `repr[l] ∨ repr[o]` and moved to the watch list of
`repr[l]`; tautological ones are dropped and those with equal representatives become units. Large
watches are dropped.
-/

namespace LeanKissat
namespace Solver

/-- The representative of `l` in the array `repr`. -/
abbrev rpA (repr : Array UInt32) (l : Lit) : Lit := repr[l.toNat]!

/-- The substituted other literal of the binary clause `lit ∨ o` (none if tautological or a unit). -/
def keepO (repr : Array UInt32) (lit o : Lit) : Option Lit :=
  if rpA repr o = NOT (rpA repr lit) ∨ rpA repr o = rpA repr lit then none else some (rpA repr o)

/-- The binary others of a list of watch words. -/
def binW (L : List UInt32) : List Lit := L.filterMap (fun w => if watchIsBinary w then some (watchLit w) else none)

theorem binW_cons_bin {w : UInt32} {L : List UInt32} (h : watchIsBinary w = true) :
    binW (w :: L) = watchLit w :: binW L := by simp [binW, h]

theorem binW_cons_large {w : UInt32} {L : List UInt32} (h : watchIsBinary w = false) : binW (w :: L) = binW L := by
  simp [binW, h]

/-- The binary others of well-formed watch words are those of the parsed entries. -/
theorem binOthers_parse : ∀ (L : List UInt32), WordsOK L → binOthers (parseWatches L) = binW L := by
  intro L
  induction L using parseWatches.induct with
  | case1 => intro _; rfl
  | case2 w rest hb ih =>
    intro h
    rw [parseWatches_bin hb, binW_cons_bin hb]; simp only [binOthers]
    rw [ih ((wordsOK_bin hb).mp h)]
  | case3 w hb t rest ih =>
    intro h
    have hb' : watchIsBinary w = false := by simpa using hb
    rw [parseWatches_large hb', binW_cons_large hb']
    obtain ⟨ht, hr⟩ := (wordsOK_large hb').mp h
    rw [binW_cons_large ht]; simp only [binOthers]; exact ih hr
  | case4 w hb =>
    intro h
    have hb' : watchIsBinary w = false := by simpa using hb
    exact absurd h (wordsOK_large_nil hb')

theorem NOT_ne_self' (x : Lit) : x ≠ NOT x := fun h => NOT_ne x h.symm

/-- The watches of one literal in `substitute_binaries`. -/
theorem sbList_spec (repr : Array UInt32) (lit : Lit) (ws : WVec) : ∀ j out delayed units deleted,
    (sbList repr lit ws j out delayed units deleted).1.toList =
      out.toList ++ (if lit = rpA repr lit then
        ((binW (ws.data.toList.drop j)).filterMap (keepO repr lit)).map binaryWatch else []) ∧
    (sbList repr lit ws j out delayed units deleted).2.1.toList =
      delayed.toList ++ (if lit = rpA repr lit then [] else
        ((binW (ws.data.toList.drop j)).filterMap (keepO repr lit)).map binaryWatch) ∧
    (sbList repr lit ws j out delayed units deleted).2.2.1.toList = units.toList ++
      (binW (ws.data.toList.drop j)).filterMap
        (fun o => if rpA repr o = rpA repr lit ∧ lit < o then some (rpA repr lit) else none) := by
  intro j out delayed units deleted
  fun_induction sbList repr lit ws j out delayed units deleted with
  | case1 j out delayed units deleted h src hb ih =>
    have hj : j < ws.data.toList.length := by rw [Array.length_toList]; exact h
    have hw : ws.data.toList[j] = src := by simp only [Array.getElem_toList]; rfl
    rw [drop_eq_cons_getElem hj, hw, binW_cons_large (by simpa using hb)]
    exact ih
  | case2 j out delayed units deleted h src hb other reprLit reprOther hnot ih =>
    have hj : j < ws.data.toList.length := by rw [Array.length_toList]; exact h
    have hw : ws.data.toList[j] = src := by simp only [Array.getElem_toList]; rfl
    have hb' : watchIsBinary src = true := by simpa using hb
    rw [drop_eq_cons_getElem hj, hw, binW_cons_bin hb']
    have hk : keepO repr lit (watchLit src) = none := by
      unfold keepO; rw [ite_eq_left (Or.inl (by simpa using hnot))]
    have hu : ¬ (rpA repr (watchLit src) = rpA repr lit ∧ lit < watchLit src) := by
      rintro ⟨h1, -⟩
      have h2 : rpA repr (watchLit src) = NOT (rpA repr lit) := by simpa using hnot
      rw [h2] at h1; exact NOT_ne _ h1
    have hu' : (if rpA repr (watchLit src) = rpA repr lit ∧ lit < watchLit src then some (rpA repr lit) else none) =
        none := ite_eq_right hu
    obtain ⟨i1, i2, i3⟩ := ih
    try simp only [dite_eq_ite] at i1 i2 i3
    simp only [List.filterMap_cons, hk, hu']
    exact ⟨i1, i2, i3⟩
  | case3 j out delayed units deleted h src hb other reprLit reprOther hnot heq ih =>
    have hj : j < ws.data.toList.length := by rw [Array.length_toList]; exact h
    have hw : ws.data.toList[j] = src := by simp only [Array.getElem_toList]; rfl
    have hb' : watchIsBinary src = true := by simpa using hb
    rw [drop_eq_cons_getElem hj, hw, binW_cons_bin hb']
    have heq' : rpA repr (watchLit src) = rpA repr lit := by simpa using heq
    have hk : keepO repr lit (watchLit src) = none := by
      unfold keepO; rw [ite_eq_left (Or.inr heq')]
    obtain ⟨i1, i2, i3⟩ := ih
    try simp only [dite_eq_ite] at i1 i2 i3
    simp only [List.filterMap_cons, hk]
    refine ⟨i1, i2, ?_⟩
    rw [i3]
    by_cases hlt : lit < watchLit src
    · simp [hlt, heq', other, reprLit]
    · simp [hlt, other]
  | case4 j out delayed units deleted h src hb other reprLit reprOther hnot heq dst hrep ih =>
    have hj : j < ws.data.toList.length := by rw [Array.length_toList]; exact h
    have hw : ws.data.toList[j] = src := by simp only [Array.getElem_toList]; rfl
    have hb' : watchIsBinary src = true := by simpa using hb
    rw [drop_eq_cons_getElem hj, hw, binW_cons_bin hb']
    have hn1 : rpA repr (watchLit src) ≠ NOT (rpA repr lit) := by simpa using hnot
    have hn2 : rpA repr (watchLit src) ≠ rpA repr lit := by simpa using heq
    have hk : keepO repr lit (watchLit src) = some (rpA repr (watchLit src)) := by
      unfold keepO; rw [ite_eq_right (fun h => h.elim hn1 hn2)]
    have hrep' : lit = rpA repr lit := by simpa using hrep
    obtain ⟨i1, i2, i3⟩ := ih
    try simp only [dite_eq_ite] at i1 i2 i3
    have hu' : (if rpA repr (watchLit src) = rpA repr lit ∧ lit < watchLit src then some (rpA repr lit) else none) =
        none := ite_eq_right (fun h => hn2 h.1)
    simp only [List.filterMap_cons, hk, hu']
    simp only [show (lit = rpA repr lit) = True from eq_true hrep', ite_true] at i1 i2 ⊢
    refine ⟨by rw [i1]; simp [dst, reprOther, other], i2, i3⟩
  | case5 j out delayed units deleted h src hb other reprLit reprOther hnot heq dst hrep ih =>
    have hj : j < ws.data.toList.length := by rw [Array.length_toList]; exact h
    have hw : ws.data.toList[j] = src := by simp only [Array.getElem_toList]; rfl
    have hb' : watchIsBinary src = true := by simpa using hb
    rw [drop_eq_cons_getElem hj, hw, binW_cons_bin hb']
    have hn1 : rpA repr (watchLit src) ≠ NOT (rpA repr lit) := by simpa using hnot
    have hn2 : rpA repr (watchLit src) ≠ rpA repr lit := by simpa using heq
    have hk : keepO repr lit (watchLit src) = some (rpA repr (watchLit src)) := by
      unfold keepO; rw [ite_eq_right (fun h => h.elim hn1 hn2)]
    have hrep' : ¬ lit = rpA repr lit := by simpa using hrep
    obtain ⟨i1, i2, i3⟩ := ih
    try simp only [dite_eq_ite] at i1 i2 i3
    have hu' : (if rpA repr (watchLit src) = rpA repr lit ∧ lit < watchLit src then some (rpA repr lit) else none) =
        none := ite_eq_right (fun h => hn2 h.1)
    simp only [List.filterMap_cons, hk, hu']
    simp only [show (lit = rpA repr lit) = False from eq_false hrep', ite_false] at i1 i2 ⊢
    refine ⟨i1, by rw [i2]; simp [dst, reprOther, other], i3⟩
  | case6 j out delayed units deleted h =>
    have : ws.data.toList.length ≤ j := by rw [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le this]; simp [binW]

/-! ### The loop over the literals -/

/-- The substituted binary watch words of the clauses of literal `l` with the words `W`. -/
def kw (repr : Array UInt32) (l : Lit) (W : List UInt32) : List UInt32 :=
  ((binW W).filterMap (keepO repr l)).map binaryWatch

/-- The units from the clauses of literal `l` with the words `W`. -/
def kun (repr : Array UInt32) (l : Lit) (W : List UInt32) : List Lit :=
  (binW W).filterMap (fun o => if rpA repr o = rpA repr l ∧ l < o then some (rpA repr l) else none)

/-- The words of literal `m` after the loop below `i` (the clauses of the literals `l < i` with
  representative `m`, in order). -/
def sbW (repr : Array UInt32) (W0 : Lit → List UInt32) (i : Nat) (m : Lit) : List UInt32 :=
  if m.toNat < i then (List.range i).flatMap
    (fun l => if rpA repr (UInt32.ofNat l) = m then kw repr (UInt32.ofNat l) (W0 (UInt32.ofNat l)) else [])
  else W0 m

theorem sbLoop_spec (repr : Array UInt32) (n : Nat) (hn : n < 2 ^ 31) (s0 : Solver)
    (hlt : ∀ l : Lit, l.toNat < n → (rpA repr l).toNat < n) (hle : ∀ l : Lit, l.toNat < n → rpA repr l ≤ l)
    (hsz : n ≤ s0.watches.size) :
    ∀ i s units deleted, i ≤ n → s = { s0 with watches := s.watches } → s.watches.size = s0.watches.size →
      (∀ m : Lit, (s.watchesOf m).data.toList = sbW repr (fun l => (s0.watchesOf l).data.toList) i m) →
      let r := sbLoop repr n i s units deleted
      r.1 = { s0 with watches := r.1.watches } ∧ r.1.watches.size = s0.watches.size ∧
      (∀ m : Lit, (r.1.watchesOf m).data.toList = sbW repr (fun l => (s0.watchesOf l).data.toList) n m) ∧
      r.2.1.toList = units.toList ++ (List.range' i (n - i)).flatMap
        (fun l => kun repr (UInt32.ofNat l) (s0.watchesOf (UInt32.ofNat l)).data.toList) := by
  intro i s units deleted
  induction i, s, units, deleted using sbLoop.induct repr n with
  | case1 i s units deleted hi lit out delayed units' deleted' heq s1 reprLit s2 ih =>
    intro hin hs hsz' hw
    rw [sbLoop, ite_eq_left hi]
    dsimp only
    rw [heq]
    dsimp only
    have hlit : lit.toNat = i := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    have hW0 : (s.watchesOf lit).data.toList = (s0.watchesOf lit).data.toList := by
      rw [hw lit]; unfold sbW; rw [ite_eq_right (by omega)]
    obtain ⟨o1, o2, o3⟩ := sbList_spec repr lit (s.watchesOf lit) 0 #[] #[] units deleted
    rw [heq] at o1 o2 o3
    simp only [List.drop_zero, hW0, List.nil_append] at o1 o2 o3
    have hrl : reprLit = rpA repr lit := by simp only [reprLit, rpA, hlit]
    have hrlt : (rpA repr lit).toNat < n := hlt lit (by omega)
    have hrle : rpA repr lit ≤ lit := hle lit (by omega)
    have hwsz : lit.toNat < s.watches.size := by omega
    -- the watches after the step
    have hs1 : ∀ m : Lit, (s1.watchesOf m).data.toList = if m = lit then out.toList else (s.watchesOf m).data.toList := by
      intro m; simp only [s1]; rw [watchesOf_modify]
      by_cases e : m = lit
      · rw [ite_eq_left ⟨e, hwsz⟩, ite_eq_left e]
      · rw [ite_eq_right (fun h => e h.1), ite_eq_right e]
    have hs2 : ∀ m : Lit, (s2.watchesOf m).data.toList =
        if lit = rpA repr lit then (s1.watchesOf m).data.toList
        else if m = rpA repr lit then (s1.watchesOf m).data.toList ++ delayed.toList else (s1.watchesOf m).data.toList := by
      intro m
      simp only [s2]
      by_cases e : lit = rpA repr lit
      · have hc : (lit == reprLit) = true := by rw [hrl, ← e]; exact beq_self_eq_true lit
        rw [dite_eq_left hc, ite_eq_left e]
      · have hc : ¬ (lit == reprLit) = true := by rw [hrl, beq_iff_eq]; exact e
        rw [dite_eq_right hc, ite_eq_right e, watchesOf_modify]
        by_cases e2 : m = rpA repr lit
        · rw [ite_eq_left ⟨by rw [e2, hrl], by rw [modifyWatches_size, hrl]; omega⟩, ite_eq_left e2]
          subst e2; simp [hrl]
        · rw [ite_eq_right (fun h => e2 (h.1.trans hrl)), ite_eq_right e2]
    have hs2e : s2 = { s0 with watches := s2.watches } := by
      have : s2 = { s with watches := s2.watches } := by
        simp only [s2, s1]; split <;> rfl
      rw [this, hs]
    have hs2z : s2.watches.size = s0.watches.size := by
      simp only [s2, s1]; split <;> simp [modifyWatches_size, hsz']
    have key : ∀ m : Lit, (s2.watchesOf m).data.toList =
        if m = lit then (if lit = rpA repr lit then kw repr lit (s0.watchesOf lit).data.toList else [])
        else if m = rpA repr lit ∧ lit ≠ rpA repr lit then
          (s.watchesOf m).data.toList ++ kw repr lit (s0.watchesOf lit).data.toList
        else (s.watchesOf m).data.toList := by
      intro m
      rw [hs2]
      by_cases e : lit = rpA repr lit
      · rw [ite_eq_left e, hs1]
        by_cases hm : m = lit
        · rw [ite_eq_left hm, ite_eq_left hm, o1, ite_eq_left e, ite_eq_left e]; rfl
        · rw [ite_eq_right hm, ite_eq_right hm, ite_eq_right (fun h => h.2 e)]
      · rw [ite_eq_right e]
        by_cases hm : m = lit
        · have hm' : m ≠ rpA repr lit := fun h => e (hm ▸ h)
          rw [ite_eq_right hm', hs1, ite_eq_left hm, ite_eq_left hm, o1, ite_eq_right e, ite_eq_right e]
        · rw [ite_eq_right hm]
          by_cases e2 : m = rpA repr lit
          · rw [ite_eq_left e2, ite_eq_left ⟨e2, e⟩, hs1, ite_eq_right hm, o2, ite_eq_right e]; rfl
          · rw [ite_eq_right e2, ite_eq_right (fun h => e2 h.1), hs1, ite_eq_right hm]
    have hw2 : ∀ m : Lit, (s2.watchesOf m).data.toList = sbW repr (fun l => (s0.watchesOf l).data.toList) (i + 1) m := by
      intro m
      rw [key m]
      have hsplit : (List.range (i + 1)).flatMap (fun l => if rpA repr (UInt32.ofNat l) = m then
          kw repr (UInt32.ofNat l) (s0.watchesOf (UInt32.ofNat l)).data.toList else []) =
          (List.range i).flatMap (fun l => if rpA repr (UInt32.ofNat l) = m then
            kw repr (UInt32.ofNat l) (s0.watchesOf (UInt32.ofNat l)).data.toList else []) ++
          (if rpA repr lit = m then kw repr lit (s0.watchesOf lit).data.toList else []) := by
        rw [List.range_succ, List.flatMap_append]; simp [lit]
      unfold sbW
      by_cases hm : m = lit
      · subst hm
        have hnone : (List.range i).flatMap (fun l => if rpA repr (UInt32.ofNat l) = lit then
            kw repr (UInt32.ofNat l) (s0.watchesOf (UInt32.ofNat l)).data.toList else []) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro l hl
          simp at hl
          rw [ite_eq_right]; intro e
          have h1 := hle (UInt32.ofNat l) (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)
          rw [e] at h1
          have := UInt32.le_iff_toNat_le.mp h1
          rw [hlit, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)] at this; omega
        rw [ite_eq_left rfl, ite_eq_left (show lit.toNat < i + 1 by omega), hsplit, hnone, List.nil_append]
        by_cases e : lit = rpA repr lit
        · rw [ite_eq_left e, ite_eq_left e.symm]
        · rw [ite_eq_right e, ite_eq_right (fun h => e h.symm)]
      · rw [ite_eq_right hm, hw m]
        unfold sbW
        by_cases hmi : m.toNat < i
        · rw [ite_eq_left (by omega : m.toNat < i + 1), hsplit]
          by_cases e2 : m = rpA repr lit ∧ lit ≠ rpA repr lit
          · rw [ite_eq_left e2, ite_eq_left hmi, ite_eq_left e2.1.symm]
          · rw [ite_eq_right e2, ite_eq_left hmi]
            by_cases e3 : rpA repr lit = m
            · have : lit = rpA repr lit := by
                apply Classical.byContradiction; intro h; exact e2 ⟨e3.symm, h⟩
              exact absurd (this.trans e3) (fun h => hm h.symm)
            · rw [ite_eq_right e3, List.append_nil]
        · have hmi' : ¬ m.toNat < i + 1 := by
            intro h
            have : m.toNat = i := by omega
            exact hm (UInt32.toNat_inj.mp (this.trans hlit.symm))
          rw [ite_eq_right hmi', ite_eq_right hmi, ite_eq_right]
          intro e2
          have := UInt32.le_iff_toNat_le.mp hrle
          rw [← e2.1] at this; omega
    obtain ⟨r1, r2, r3, r4⟩ := ih (by omega) hs2e hs2z hw2
    refine ⟨r1, r2, r3, r4.trans ?_⟩
    rw [o3, List.append_assoc]
    congr 1
    rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]
    simp [kun, lit]
  | case2 i s units deleted hi =>
    intro hin hs hsz' hw
    rw [sbLoop, ite_eq_right hi]
    have : i = n := by omega
    subst this
    exact ⟨hs, hsz', hw, by simp⟩

/-! ### The binary clauses after the loop -/

theorem parse_map_bw : ∀ (L : List Lit), (∀ x ∈ L, x.toNat < 2 ^ 31) →
    parseWatches (L.map binaryWatch) = L.map WEntry.bin := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons x L ih =>
    intro h
    have hx := h x (by simp)
    rw [List.map_cons, parseWatches_bin (binary_is_binary x hx), watchLit_binary x hx, ih (fun y hy => h y (by simp [hy]))]
    rfl

theorem wordsOK_map_bw : ∀ (L : List Lit), (∀ x ∈ L, x.toNat < 2 ^ 31) → WordsOK (L.map binaryWatch) := by
  intro L
  induction L with
  | nil => intro _; trivial
  | cons x L ih =>
    intro h
    rw [List.map_cons, wordsOK_bin (binary_is_binary x (h x (by simp)))]
    exact ih (fun y hy => h y (by simp [hy]))

theorem flatMap_map_bw (f : Nat → List Lit) (L : List Nat) :
    L.flatMap (fun l => (f l).map binaryWatch) = (L.flatMap f).map binaryWatch := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, ih]

/-- The substituted others of literal `l`. -/
def kO (repr : Array UInt32) (l : Lit) (W : List UInt32) : List Lit := (binW W).filterMap (keepO repr l)

/-- The others of `m` after the loop over all literals below `n`. -/
def sbO (repr : Array UInt32) (W0 : Lit → List UInt32) (n : Nat) (m : Lit) : List Lit :=
  (List.range n).flatMap (fun l => if rpA repr (UInt32.ofNat l) = m then kO repr (UInt32.ofNat l) (W0 (UInt32.ofNat l)) else [])

theorem sbW_eq (repr : Array UInt32) (W0 : Lit → List UInt32) (n : Nat) {m : Lit} (hm : m.toNat < n) :
    sbW repr W0 n m = (sbO repr W0 n m).map binaryWatch := by
  unfold sbW sbO; rw [ite_eq_left hm, ← flatMap_map_bw]
  congr 1; funext l; split <;> rfl

theorem mem_kO {repr : Array UInt32} {l : Lit} {W : List UInt32} {b : Lit} :
    b ∈ kO repr l W ↔ ∃ o ∈ binW W, keepO repr l o = some b := by
  unfold kO; rw [List.mem_filterMap]

theorem mem_sbO {repr : Array UInt32} {W0 : Lit → List UInt32} {n : Nat} {m b : Lit} :
    b ∈ sbO repr W0 n m ↔ ∃ l < n, rpA repr (UInt32.ofNat l) = m ∧ b ∈ kO repr (UInt32.ofNat l) (W0 (UInt32.ofNat l)) := by
  unfold sbO; rw [List.mem_flatMap]
  constructor
  · rintro ⟨l, hl, hb⟩
    by_cases e : rpA repr (UInt32.ofNat l) = m
    · rw [ite_eq_left e] at hb; exact ⟨l, by simpa using hl, e, hb⟩
    · rw [ite_eq_right e] at hb; simp at hb
  · rintro ⟨l, hl, e, hb⟩
    exact ⟨l, by simpa using hl, by rw [ite_eq_left e]; exact hb⟩

/-! ### Counting -/

theorem sum_map_add {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]; omega

theorem sum_map_zero {α : Type} (L : List α) (f : α → Nat) (h : ∀ x ∈ L, f x = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sum_swap (L M : List Nat) (f : Nat → Nat → Nat) :
    (L.map (fun l => (M.map (fun o => f l o)).sum)).sum = (M.map (fun o => (L.map (fun l => f l o)).sum)).sum := by
  induction L with
  | nil => simp [sum_map_zero]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add]

theorem sum_single (n : Nat) (hn : n < 2 ^ 31) (x : Lit) (hx : x.toNat < n) (c : Nat) :
    ((List.range n).map (fun o => if UInt32.ofNat o = x then c else 0)).sum = c := by
  have key : ∀ k, k ≤ n → ((List.range k).map (fun o => if UInt32.ofNat o = x then c else 0)).sum =
      if x.toNat < k then c else 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hkx : (UInt32.ofNat k = x) ↔ k = x.toNat := by
        constructor
        · intro e; rw [← e, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
        · intro e; subst e; simp
      by_cases e : k = x.toNat
      · rw [ite_eq_left (hkx.mpr e), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      · rw [ite_eq_right (fun h => e (hkx.mp h))]
        by_cases h2 : x.toNat < k
        · rw [ite_eq_left h2, ite_eq_left (by omega)]; omega
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
  rw [key n (Nat.le_refl _), ite_eq_left hx]

/-- Counting the elements of a list of literals below `n` with a property. -/
theorem countP_sum (n : Nat) (hn : n < 2 ^ 31) (p : Lit → Bool) :
    ∀ (L : List Lit), (∀ x ∈ L, x.toNat < n) →
      L.countP p = ((List.range n).map (fun o => if p (UInt32.ofNat o) then L.count (UInt32.ofNat o) else 0)).sum := by
  intro L
  induction L with
  | nil => intro _; simp [sum_map_zero]
  | cons x L ih =>
    intro h
    have hx := h x (by simp)
    rw [List.countP_cons, ih (fun y hy => h y (by simp [hy]))]
    have : ((List.range n).map (fun o => if p (UInt32.ofNat o) then (x :: L).count (UInt32.ofNat o) else 0)) =
        (List.range n).map (fun o => (if p (UInt32.ofNat o) then L.count (UInt32.ofNat o) else 0) +
          (if UInt32.ofNat o = x then (if p x then 1 else 0) else 0)) := by
      apply List.map_congr_left; intro o _
      rw [List.count_cons]
      by_cases e : UInt32.ofNat o = x
      · subst e; cases p (UInt32.ofNat o) <;> simp
      · have : (x == UInt32.ofNat o) = false := by simpa using (Ne.symm e)
        simp [e, this]
    rw [this, sum_map_add, sum_single n hn x hx]

section Count
variable (repr : Array UInt32) (W0 : Lit → List UInt32) (n : Nat)

/-- The number of clauses `l ∨ o` with representatives `a` and `b`. -/
def cntF (a b : Lit) : Nat :=
  ((List.range n).map (fun l => ((List.range n).map (fun o =>
    if rpA repr (UInt32.ofNat l) = a ∧ rpA repr (UInt32.ofNat o) = b then
      (binW (W0 (UInt32.ofNat l))).count (UInt32.ofNat o) else 0)).sum)).sum

theorem count_kO (l b : Lit) (hn : n < 2 ^ 31) (hO : ∀ o ∈ binW (W0 l), o.toNat < n) :
    (kO repr l (W0 l)).count b =
      if b ≠ NOT (rpA repr l) ∧ b ≠ rpA repr l then
        ((List.range n).map (fun o => if rpA repr (UInt32.ofNat o) = b then
          (binW (W0 l)).count (UInt32.ofNat o) else 0)).sum
      else 0 := by
  unfold kO
  rw [List.count_filterMap]
  split
  · rename_i hc
    rw [countP_sum n hn _ _ hO]
    apply congrArg; apply List.map_congr_left; intro o _
    have : (keepO repr l (UInt32.ofNat o) == some b) = (rpA repr (UInt32.ofNat o) == b) := by
      unfold keepO
      by_cases e : rpA repr (UInt32.ofNat o) = b
      · rw [ite_eq_right (by rw [e]; exact fun h => h.elim hc.1 hc.2)]; simp [e]
      · split
        · simp [e]
        · simp
    rw [this]; simp
  · rename_i hc
    apply List.countP_eq_zero.mpr
    intro o _ h
    unfold keepO at h
    split at h
    · simp at h
    · rename_i h2; simp at h; rw [← h] at hc
      exact hc ⟨fun e => h2 (Or.inl e), fun e => h2 (Or.inr e)⟩

theorem count_sbO (a b : Lit) (hn : n < 2 ^ 31) (hO : ∀ l : Lit, l.toNat < n → ∀ o ∈ binW (W0 l), o.toNat < n) :
    (sbO repr W0 n a).count b = if b ≠ NOT a ∧ b ≠ a then cntF repr W0 n a b else 0 := by
  unfold sbO
  rw [List.count_flatMap]
  have h1 : ∀ l ∈ List.range n, (List.count b ∘ fun l => if rpA repr (UInt32.ofNat l) = a then
      kO repr (UInt32.ofNat l) (W0 (UInt32.ofNat l)) else []) l =
      if b ≠ NOT a ∧ b ≠ a then ((List.range n).map (fun o =>
        if rpA repr (UInt32.ofNat l) = a ∧ rpA repr (UInt32.ofNat o) = b then
          (binW (W0 (UInt32.ofNat l))).count (UInt32.ofNat o) else 0)).sum else 0 := by
    intro l hl
    have hl' : l < n := by simpa using hl
    simp only [Function.comp]
    by_cases e : rpA repr (UInt32.ofNat l) = a
    · rw [ite_eq_left e, count_kO repr W0 n _ b hn (hO _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)), e]
      split
      · apply congrArg; apply List.map_congr_left; intro o _
        by_cases e2 : rpA repr (UInt32.ofNat o) = b
        · rw [ite_eq_left e2, ite_eq_left ⟨rfl, e2⟩]
        · rw [ite_eq_right e2, ite_eq_right (fun h => e2 h.2)]
      · rfl
    · rw [ite_eq_right e]
      split
      · simp only [List.count_nil]; symm
        apply sum_map_zero; intro o _; rw [ite_eq_right (fun h => e h.1)]
      · simp
  rw [List.map_congr_left h1]
  split
  · rfl
  · apply sum_map_zero; intro x _; rfl

theorem cntF_symm (a b : Lit) (hn : n < 2 ^ 31)
    (hcnt : ∀ l o : Lit, l.toNat < n → o.toNat < n → (binW (W0 l)).count o = (binW (W0 o)).count l) :
    cntF repr W0 n a b = cntF repr W0 n b a := by
  unfold cntF
  rw [sum_swap]
  apply congrArg; apply List.map_congr_left; intro o ho
  apply congrArg; apply List.map_congr_left; intro l hl
  have ho' : o < n := by simpa using ho
  have hl' : l < n := by simpa using hl
  by_cases e : rpA repr (UInt32.ofNat l) = a ∧ rpA repr (UInt32.ofNat o) = b
  · rw [ite_eq_left e, ite_eq_left ⟨e.2, e.1⟩]
    exact hcnt _ _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)
      (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)
  · rw [ite_eq_right e, ite_eq_right (fun h => e ⟨h.2, h.1⟩)]

theorem count_sbO_symm (a b : Lit) (hn : n < 2 ^ 31)
    (hO : ∀ l : Lit, l.toNat < n → ∀ o ∈ binW (W0 l), o.toNat < n)
    (hcnt : ∀ l o : Lit, l.toNat < n → o.toNat < n → (binW (W0 l)).count o = (binW (W0 o)).count l) :
    (sbO repr W0 n a).count b = (sbO repr W0 n b).count a := by
  rw [count_sbO repr W0 n a b hn hO, count_sbO repr W0 n b a hn hO, cntF_symm repr W0 n a b hn hcnt]
  have : (b ≠ NOT a ∧ b ≠ a) ↔ (a ≠ NOT b ∧ a ≠ b) := by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun e => h1 (by rw [e, NOT_NOT]), fun e => h2 e.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun e => h1 (by rw [e, NOT_NOT]), fun e => h2 e.symm⟩
  by_cases h : b ≠ NOT a ∧ b ≠ a
  · rw [ite_eq_left h, ite_eq_left (this.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.mpr h'))]

end Count

/-! ### The binary clauses of the result -/

section Res
variable {repr : Array UInt32} {n : Nat} {s0 X : Solver}

/-- The watch lists of `X` are those after the loop of `substitute_binaries` on `s0`. -/
def SBW (repr : Array UInt32) (n : Nat) (s0 X : Solver) : Prop :=
  ∀ m : Lit, (X.watchesOf m).data.toList = sbW repr (fun l => (s0.watchesOf l).data.toList) n m

theorem sb_entries_lt (h : SBW repr n s0 X) (hn : n < 2 ^ 31)
    (hO : ∀ l : Lit, l.toNat < n → ∀ o ∈ binW (s0.watchesOf l).data.toList, o.toNat < n)
    (hlt : ∀ l : Lit, l.toNat < n → (rpA repr l).toNat < n) {m : Lit} (hm : m.toNat < n) :
    X.entries m = (sbO repr (fun l => (s0.watchesOf l).data.toList) n m).map WEntry.bin := by
  unfold entries; rw [h m, sbW_eq _ _ _ hm, parse_map_bw]
  intro x hx
  obtain ⟨l, hl, e, hx⟩ := mem_sbO.mp hx
  obtain ⟨o, ho, hk⟩ := mem_kO.mp hx
  unfold keepO at hk
  split at hk
  · simp at hk
  · simp at hk; rw [← hk]
    have hl' : (UInt32.ofNat l).toNat < n := by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega
    have := hlt o (hO _ hl' o ho); omega

theorem sb_entries_ge (h : SBW repr n s0 X) {m : Lit} (hm : ¬ m.toNat < n) : X.entries m = s0.entries m := by
  unfold entries; rw [h m]; unfold sbW; rw [ite_eq_right hm]

theorem sb_words (h : SBW repr n s0 X) (hn : n < 2 ^ 31) (hW : ∀ l, WordsOK (s0.watchesOf l).data.toList)
    (hO : ∀ l : Lit, l.toNat < n → ∀ o ∈ binW (s0.watchesOf l).data.toList, o.toNat < n)
    (hlt : ∀ l : Lit, l.toNat < n → (rpA repr l).toNat < n) : ∀ m, WordsOK (X.watchesOf m).data.toList := by
  intro m
  rw [h m]
  by_cases hm : m.toNat < n
  · rw [sbW_eq _ _ _ hm]
    apply wordsOK_map_bw
    intro x hx
    obtain ⟨l, hl, e, hx⟩ := mem_sbO.mp hx
    obtain ⟨o, ho, hk⟩ := mem_kO.mp hx
    unfold keepO at hk
    split at hk
    · simp at hk
    · simp at hk; rw [← hk]
      have hl' : (UInt32.ofNat l).toNat < n := by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega
      have := hlt o (hO _ hl' o ho); omega
  · unfold sbW; rw [ite_eq_right hm]; exact hW m

theorem count_binOthers (o : Lit) : ∀ (E : List WEntry), (binOthers E).count o = E.count (.bin o) := by
  intro E
  induction E with
  | nil => rfl
  | cons e E ih =>
    cases e with
    | bin x =>
      simp only [binOthers, List.count_cons, ih]
      by_cases h : x = o
      · subst h; simp
      · simp [h]
    | large b r => simp only [binOthers, List.count_cons, ih]; simp

theorem count_map_bin' (o : Lit) (L : List Lit) : (L.map WEntry.bin).count (.bin o) = L.count o := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : x = o
    · subst h; simp
    · simp [h]

theorem ofNat_lit_lt {n : Nat} (hn : n < 2 ^ 31) {l : Nat} (hl : l < n) : (UInt32.ofNat l).toNat < n := by
  rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; exact hl

/-- The binary clauses after `substitute_binaries`. -/
theorem sb_binWatched (h : SBW repr n s0 X) (hn : n < 2 ^ 31) (hW : ∀ l, WordsOK (s0.watchesOf l).data.toList)
    (hB : ∀ a b, s0.BinWatched a b → a.toNat < n ∧ b.toNat < n)
    (hlt : ∀ l : Lit, l.toNat < n → (rpA repr l).toNat < n) (a b : Lit) :
    X.BinWatched a b ↔ a.toNat < n ∧ ∃ l o, s0.BinWatched l o ∧ rpA repr l = a ∧ keepO repr l o = some b := by
  have hO : ∀ l : Lit, l.toNat < n → ∀ o ∈ binW (s0.watchesOf l).data.toList, o.toNat < n := by
    intro l _ o ho
    rw [← binOthers_parse _ (hW l), mem_binOthers] at ho
    exact (hB l o ho).2
  have hmemO : ∀ l o, o ∈ binW (s0.watchesOf l).data.toList ↔ s0.BinWatched l o := by
    intro l o; rw [← binOthers_parse _ (hW l), mem_binOthers]; rfl
  by_cases ha : a.toNat < n
  · unfold BinWatched
    rw [sb_entries_lt h hn hO hlt ha, List.mem_map]
    simp only [WEntry.bin.injEq, exists_eq_right]
    rw [mem_sbO]
    constructor
    · rintro ⟨l, hl, e, hx⟩
      obtain ⟨o, ho, hk⟩ := mem_kO.mp hx
      exact ⟨ha, _, o, (hmemO _ _).mp ho, e, hk⟩
    · rintro ⟨-, l, o, hlo, e, hk⟩
      have hl := (hB l o hlo).1
      refine ⟨l.toNat, hl, by simp [e], ?_⟩
      rw [show UInt32.ofNat l.toNat = l by simp]
      exact mem_kO.mpr ⟨o, (hmemO _ _).mpr hlo, hk⟩
  · unfold BinWatched
    rw [sb_entries_ge h ha]
    constructor
    · intro hab; exact absurd (hB a b hab).1 ha
    · rintro ⟨h', -⟩; exact absurd h' ha

end Res

section Res2
variable {repr : Array UInt32} {n : Nat} {s0 X : Solver}

theorem keepO_rev {l o b : Lit} (hk : keepO repr l o = some b) : keepO repr o l = some (rpA repr l) ∧ rpA repr o = b ∧
    b ≠ rpA repr l ∧ b ≠ NOT (rpA repr l) := by
  unfold keepO at hk ⊢
  split at hk
  · simp at hk
  · rename_i hc
    simp at hk
    refine ⟨?_, hk, fun e => hc (Or.inr (hk.trans e)), fun e => hc (Or.inl (hk.trans e))⟩
    rw [ite_eq_right]
    rintro (e | e)
    · apply hc; left; rw [e, NOT_NOT]
    · exact hc (Or.inr e.symm)

theorem sb_bin (h : SBW repr n s0 X) (hn : n < 2 ^ 31) (hW : ∀ l, WordsOK (s0.watchesOf l).data.toList)
    (hB : ∀ a b, s0.BinWatched a b → s0.BinWatched b a ∧ a.toNat < n ∧ b.toNat < n)
    (hlt : ∀ l : Lit, l.toNat < n → (rpA repr l).toNat < n) (a b : Lit) (hab : X.BinWatched a b) :
    X.BinWatched b a ∧ a.toNat < n ∧ b.toNat < n ∧ a ≠ b := by
  have hB' : ∀ a b, s0.BinWatched a b → a.toNat < n ∧ b.toNat < n := fun a b h => (hB a b h).2
  obtain ⟨ha, l, o, hlo, e, hk⟩ := (sb_binWatched h hn hW hB' hlt a b).mp hab
  obtain ⟨k1, k2, k3, -⟩ := keepO_rev hk
  obtain ⟨hol, hl, ho⟩ := hB l o hlo
  have hb : b.toNat < n := by rw [← k2]; exact hlt o ho
  refine ⟨(sb_binWatched h hn hW hB' hlt b a).mpr ⟨hb, o, l, hol, k2, by rw [k1, e]⟩, ha, hb, ?_⟩
  intro e'; apply k3; rw [e, e']

theorem sb_btaut (h : SBW repr n s0 X) (hn : n < 2 ^ 31) (hW : ∀ l, WordsOK (s0.watchesOf l).data.toList)
    (hB : ∀ a b, s0.BinWatched a b → s0.BinWatched b a ∧ a.toNat < n ∧ b.toNat < n)
    (hlt : ∀ l : Lit, l.toNat < n → (rpA repr l).toNat < n) (a b : Lit) (hab : X.BinWatched a b) : b ≠ NOT a := by
  have hB' : ∀ a b, s0.BinWatched a b → a.toNat < n ∧ b.toNat < n := fun a b h => (hB a b h).2
  obtain ⟨-, l, o, -, e, hk⟩ := (sb_binWatched h hn hW hB' hlt a b).mp hab
  obtain ⟨-, -, -, k4⟩ := keepO_rev hk
  rw [← e]; exact k4

theorem sb_cnt (h : SBW repr n s0 X) (hn : n < 2 ^ 31) (hW : ∀ l, WordsOK (s0.watchesOf l).data.toList)
    (hB : ∀ a b, s0.BinWatched a b → a.toNat < n ∧ b.toNat < n)
    (hC : ∀ a b, (s0.entries a).count (.bin b) = (s0.entries b).count (.bin a))
    (hlt : ∀ l : Lit, l.toNat < n → (rpA repr l).toNat < n) (a b : Lit) :
    (X.entries a).count (.bin b) = (X.entries b).count (.bin a) := by
  have hO : ∀ l : Lit, l.toNat < n → ∀ o ∈ binW (s0.watchesOf l).data.toList, o.toNat < n := by
    intro l _ o ho
    rw [← binOthers_parse _ (hW l), mem_binOthers] at ho
    exact (hB l o ho).2
  have hcnt : ∀ l o : Lit, l.toNat < n → o.toNat < n →
      (binW (s0.watchesOf l).data.toList).count o = (binW (s0.watchesOf o).data.toList).count l := by
    intro l o _ _
    rw [← binOthers_parse _ (hW l), ← binOthers_parse _ (hW o), count_binOthers, count_binOthers]
    exact hC l o
  have hzero : ∀ x y : Lit, ¬ x.toNat < n → (s0.entries x).count (.bin y) = 0 := by
    intro x y hx
    apply List.count_eq_zero.mpr
    intro hm; exact hx (hB x y hm).1
  have hsbO_lt : ∀ m y : Lit, ¬ y.toNat < n → (sbO repr (fun l => (s0.watchesOf l).data.toList) n m).count y = 0 := by
    intro m y hy
    apply List.count_eq_zero.mpr
    intro hm
    obtain ⟨l, hl, -, hx⟩ := mem_sbO.mp hm
    obtain ⟨o, ho, hk⟩ := mem_kO.mp hx
    obtain ⟨-, k2, -⟩ := keepO_rev hk
    apply hy; rw [← k2]; exact hlt o (hO _ (ofNat_lit_lt hn hl) o ho)
  by_cases ha : a.toNat < n <;> by_cases hb : b.toNat < n
  · rw [sb_entries_lt h hn hO hlt ha, sb_entries_lt h hn hO hlt hb, count_map_bin', count_map_bin']
    exact count_sbO_symm repr _ n a b hn hO hcnt
  · rw [sb_entries_lt h hn hO hlt ha, sb_entries_ge h hb, count_map_bin', hsbO_lt a b hb, hzero b a hb]
  · rw [sb_entries_ge h ha, sb_entries_lt h hn hO hlt hb, count_map_bin', hsbO_lt b a ha, hzero a b ha]
  · rw [sb_entries_ge h ha, sb_entries_ge h hb]; exact hC a b

theorem sb_allBin (h : SBW repr n s0 X) (hn : n < 2 ^ 31) (hW : ∀ l, WordsOK (s0.watchesOf l).data.toList)
    (hB : ∀ a b, s0.BinWatched a b → a.toNat < n ∧ b.toNat < n)
    (hlt : ∀ l : Lit, l.toNat < n → (rpA repr l).toNat < n) : AllBin X n := by
  have hO : ∀ l : Lit, l.toNat < n → ∀ o ∈ binW (s0.watchesOf l).data.toList, o.toNat < n := by
    intro l _ o ho
    rw [← binOthers_parse _ (hW l), mem_binOthers] at ho
    exact (hB l o ho).2
  intro i hi w hw
  have hm : (UInt32.ofNat i).toNat < n := ofNat_lit_lt hn hi
  have e := h (UInt32.ofNat i)
  have hw' : w ∈ (X.watchesOf (UInt32.ofNat i)).data.toList := by
    show w ∈ (X.watches[(UInt32.ofNat i).toNat]!).data.toList
    rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; exact hw
  rw [e, sbW_eq _ _ _ hm, List.mem_map] at hw'
  obtain ⟨x, hx, rfl⟩ := hw'
  obtain ⟨l, hl, -, hx⟩ := mem_sbO.mp hx
  obtain ⟨o, ho, hk⟩ := mem_kO.mp hx
  obtain ⟨-, k2, -⟩ := keepO_rev hk
  have hxn : x.toNat < n := by rw [← k2]; exact hlt o (hO _ (ofNat_lit_lt hn hl) o ho)
  exact ⟨binary_is_binary x (by omega), by rw [watchLit_binary x (by omega)]; exact hxn⟩

end Res2


section Sem
variable {Φ : (Nat → Bool) → Prop} {repr : Array UInt32} {n : Nat} {s1 : Solver}

/-- The representatives below `n`, relative to the state `s1` before `substitute_binaries`:
  equivalent, smallest in their class, closed under negation, and true together in `s1`. -/
structure RepOK (Φ : (Nat → Bool) → Prop) (s1 : Solver) (n : Nat) (repr : Array UInt32) : Prop where
  lt : ∀ l : Lit, l.toNat < n → (rpA repr l).toNat < n
  le : ∀ l : Lit, l.toNat < n → rpA repr l ≤ l
  dual : ∀ l : Lit, l.toNat < n → rpA repr (NOT l) = NOT (rpA repr l)
  idem : ∀ l : Lit, l.toNat < n → rpA repr (rpA repr l) = rpA repr l
  equiv : ∀ l : Lit, l.toNat < n → Equiv Φ l (rpA repr l)
  tru : ∀ l : Lit, l.toNat < n → s1.IsTrue l → s1.IsTrue (rpA repr l)
  tru' : ∀ l : Lit, l.toNat < n → s1.IsTrue (rpA repr l) → s1.IsTrue l
  nv : ∀ l : Lit, l.toNat < n → rpA repr l ≠ l → nvF s1.flags s1.asg (IDX (rpA repr l)).toNat = false

theorem implied_equiv {a b a' b' : Lit} (h : Implied Φ [a, b]) (ha : Equiv Φ a a') (hb : Equiv Φ b b') :
    Implied Φ [a', b'] := by
  intro β hβ
  obtain ⟨x, hx, hv⟩ := h β hβ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨a', by simp, by rw [← ha.val hβ]; exact hv⟩
  · exact ⟨b', by simp, by rw [← hb.val hβ]; exact hv⟩

/-- The watch invariant of a binary clause at the root. -/
theorem invSAt_bin0 {T : Solver} (hL : T.LevelOK) (h0 : T.level = 0) {a b : Lit}
    (hab : T.IsFalse b → T.IsTrue a) (P : Nat) : T.InvSAt P [a, b] := by
  have hlv : ∀ x, T.IsTrue x → T.lvl x = 0 := fun x hx => by
    have := hL.trueLe x hx; rw [h0] at this; simpa using this
  refine ⟨fun w0 w1 rest hc' k0 k1 _ h1' => ?_, fun a' b' rest hc' k hb _ => ?_,
    fun _ _ _ _ hc' => by simp at hc'⟩
  · simp only [List.cons.injEq] at hc'
    obtain ⟨e0, e1, -⟩ := hc'
    subst e0 e1
    have := hab h1'.1
    exact ⟨a, by simp, this, by rw [hlv _ this]; exact Nat.zero_le _⟩
  · simp only [List.cons.injEq] at hc'
    obtain ⟨e0, e1, -⟩ := hc'
    subst e0 e1
    have := hab hb.1
    exact ⟨a, by simp, this, by rw [hlv _ this]; exact Nat.zero_le _⟩

/-- In a propagated state at the root, a binary clause with a false literal has its other literal
  true. -/
theorem binComp_of {Y : Solver} (hY : SearchInv Φ Y) (h0 : Y.level = 0) (hp : Y.propagate = Y.trailL.length)
    {a b : Lit} (hab : Y.BinWatched a b) (hf : Y.IsFalse b) : Y.IsTrue a := by
  have hc := hY.inv.core
  obtain ⟨k, hk⟩ := propFalse_of_complete hc.valCons hc.trueOnTrail hc.lvlVar hp hf
  have hinv := hY.invS [a, b] (Or.inr ⟨a, b, hab, rfl⟩)
  have hnb : Y.IsTrue (NOT b) := (hc.valCons (NOT b)).1.mpr (by rw [NOT_NOT]; exact hf)
  have hlb : Y.lvl b = 0 := by
    have := hY.inv.levelOK.trueLe _ hnb; rw [h0, hc.lvlVar b] at this; simpa using this
  obtain ⟨t, ht, htt, -⟩ := hinv.binRoot rfl hk hlb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact htt
  · exact absurd ⟨htt, hf⟩ (hc.valCons t).2

variable {W : Array WVec}

theorem sb_implied (h : SBW repr n s1 { s1 with watches := W }) (hn : n < 2 ^ 31)
    (hW : ∀ l, WordsOK (s1.watchesOf l).data.toList)
    (hB : ∀ a b, s1.BinWatched a b → a.toNat < n ∧ b.toNat < n) (hR : RepOK Φ s1 n repr)
    (hI : ∀ a b, s1.BinWatched a b → Implied Φ [a, b]) (a b : Lit)
    (hab : ({ s1 with watches := W } : Solver).BinWatched a b) : Implied Φ [a, b] := by
  obtain ⟨-, l, o, hlo, e, hk⟩ := (sb_binWatched h hn hW hB hR.lt a b).mp hab
  obtain ⟨-, k2, -⟩ := keepO_rev hk
  obtain ⟨hl, ho⟩ := hB l o hlo
  rw [← e, ← k2]
  exact implied_equiv (hI l o hlo) (hR.equiv l hl) (hR.equiv o ho)

theorem sb_nv (h : SBW repr n s1 { s1 with watches := W }) (hn : n < 2 ^ 31)
    (hW : ∀ l, WordsOK (s1.watchesOf l).data.toList)
    (hB : ∀ a b, s1.BinWatched a b → a.toNat < n ∧ b.toNat < n) (hR : RepOK Φ s1 n repr)
    (hNV : ∀ a b, s1.BinWatched a b → nvF s1.flags s1.asg (IDX a).toNat = false ∧
      nvF s1.flags s1.asg (IDX b).toNat = false) (a b : Lit)
    (hab : ({ s1 with watches := W } : Solver).BinWatched a b) :
    nvF s1.flags s1.asg (IDX a).toNat = false ∧ nvF s1.flags s1.asg (IDX b).toNat = false := by
  obtain ⟨-, l, o, hlo, e, hk⟩ := (sb_binWatched h hn hW hB hR.lt a b).mp hab
  obtain ⟨-, k2, -⟩ := keepO_rev hk
  obtain ⟨hl, ho⟩ := hB l o hlo
  have key : ∀ x : Lit, x.toNat < n → nvF s1.flags s1.asg (IDX x).toNat = false →
      nvF s1.flags s1.asg (IDX (rpA repr x)).toNat = false := by
    intro x hx h0
    by_cases hx' : rpA repr x = x
    · rw [hx']; exact h0
    · exact hR.nv x hx hx'
  rw [← e, ← k2]
  exact ⟨key l hl (hNV l o hlo).1, key o ho (hNV l o hlo).2⟩

theorem sb_comp (hc : s1.Core) (h : SBW repr n s1 { s1 with watches := W }) (hn : n < 2 ^ 31) (he : n % 2 = 0)
    (hW : ∀ l, WordsOK (s1.watchesOf l).data.toList)
    (hB : ∀ a b, s1.BinWatched a b → a.toNat < n ∧ b.toNat < n) (hR : RepOK Φ s1 n repr)
    (hBC : ∀ a b, s1.BinWatched a b → s1.IsFalse b → s1.IsTrue a) (a b : Lit)
    (hab : ({ s1 with watches := W } : Solver).BinWatched a b) (hf : s1.IsFalse b) : s1.IsTrue a := by
  obtain ⟨-, l, o, hlo, e, hk⟩ := (sb_binWatched h hn hW hB hR.lt a b).mp hab
  obtain ⟨-, k2, -⟩ := keepO_rev hk
  obtain ⟨hl, ho⟩ := hB l o hlo
  have hno : (NOT o).toNat < n := not_lt_even he ho
  have h1 : s1.IsTrue (rpA repr (NOT o)) := by
    rw [hR.dual o ho, k2]; exact (hc.valCons (NOT b)).1.mpr (by rw [NOT_NOT]; exact hf)
  have h2 : s1.IsTrue (NOT o) := hR.tru' _ hno h1
  have h3 : s1.IsFalse o := by have := (hc.valCons (NOT o)).1.mp h2; rwa [NOT_NOT] at this
  rw [← e]; exact hR.tru l hl (hBC l o hlo h3)

/-- After the loop of `substitute_binaries` the state without its large clauses satisfies the
  search invariants. -/
theorem sb_searchInv {A : Arena} (hY : SearchInv Φ { s1 with arena := A }) (hl0 : s1.level = 0)
    (hp : s1.propagate = s1.trailL.length) (hlay : s1.arena.Layout)
    (hrefY : A.chain 0 A.sizeWards = s1.arena.chain 0 s1.arena.sizeWards)
    (hn : n = 2 * s1.vars.toNat) (hR : RepOK Φ s1 n repr)
    (hsz : W.size = s1.watches.size) (h : SBW repr n s1 { s1 with watches := W }) :
    SearchInv Φ (sh { s1 with watches := W }) := by
  have hws := hY.inv.ws
  have hn31 : n < 2 ^ 31 := by have := hws.varsBound; simp only at this; omega
  have hev : n % 2 = 0 := by omega
  have hW : ∀ l, WordsOK (s1.watchesOf l).data.toList := hws.words
  have hBY : ∀ a b, s1.BinWatched a b → s1.BinWatched b a ∧ a.toNat < n ∧ b.toNat < n := by
    intro a b hab
    obtain ⟨h1, h2, h3, -⟩ := hws.bin a b hab
    exact ⟨h1, by rw [hn]; exact validLit_lt h2, by rw [hn]; exact validLit_lt h3⟩
  have hB : ∀ a b, s1.BinWatched a b → a.toNat < n ∧ b.toNat < n := fun a b h => (hBY a b h).2
  have hlv : ∀ x : Lit, x.toNat < n → ({ s1 with watches := W } : Solver).ValidLit x := by
    intro x hx; unfold ValidLit; rw [IDX_toNat]; simp only; omega
  have hc : s1.Core := core_congr (t := s1) (v := { s1 with arena := A }) rfl rfl hY.inv.core
  have hL : ({ s1 with arena := A } : Solver).LevelOK := hY.inv.levelOK
  have hsh : sh { s1 with watches := W } =
      { ({ s1 with arena := A } : Solver) with
        watches := (sh { s1 with watches := W }).watches
        arena := (sh { s1 with watches := W }).arena } := rfl
  have hrefs : (sh { s1 with watches := W }).refsL = s1.refsL := sh_refsL (s := { s1 with watches := W }) hlay
  have hO : ∀ l : Lit, l.toNat < n → ∀ o ∈ binW (s1.watchesOf l).data.toList, o.toNat < n := by
    intro l _ o ho
    rw [← binOthers_parse _ (hW l), mem_binOthers] at ho; exact (hB l o ho).2
  have F1 : ∀ m, WordsOK (({ s1 with watches := W } : Solver).watchesOf m).data.toList := sb_words h hn31 hW hO hR.lt
  have F2 : ∀ l b r, WEntry.large b r ∈ ({ s1 with watches := W } : Solver).entries l → r ∈ s1.refsL := by
    intro l b r hm
    by_cases hl : l.toNat < n
    · rw [sb_entries_lt h hn31 hO hR.lt hl] at hm; simp at hm
    · rw [sb_entries_ge h hl] at hm
      have := (hws.refOK l b r hm).1
      have e : ({ s1 with arena := A } : Solver).refsL = s1.refsL := hrefY
      rw [e] at this; exact this
  have F3 : ∀ a b, ({ s1 with watches := W } : Solver).BinWatched a b →
      ({ s1 with watches := W } : Solver).BinWatched b a ∧ ({ s1 with watches := W } : Solver).ValidLit a ∧
      ({ s1 with watches := W } : Solver).ValidLit b ∧ a ≠ b := by
    intro a b hab
    obtain ⟨h1, h2, h3, h4⟩ := sb_bin h hn31 hW hBY hR.lt a b hab
    exact ⟨h1, hlv a h2, hlv b h3, h4⟩
  have F4 : ∀ a b, (({ s1 with watches := W } : Solver).entries a).count (.bin b) =
      (({ s1 with watches := W } : Solver).entries b).count (.bin a) := sb_cnt h hn31 hW hB hws.binCnt hR.lt
  have F5 : ∀ a b, ({ s1 with watches := W } : Solver).BinWatched a b → Implied Φ [a, b] :=
    sb_implied h hn31 hW hB hR (fun a b hab => hY.inv.db [a, b] (Or.inr ⟨a, b, hab, rfl⟩))
  have F6 : ∀ a b, ({ s1 with watches := W } : Solver).BinWatched a b →
      nvF s1.flags s1.asg (IDX a).toNat = false ∧ nvF s1.flags s1.asg (IDX b).toNat = false :=
    sb_nv h hn31 hW hB hR (fun a b hab => by
      have hd := hY.act.db [a, b] (Or.inr ⟨a, b, hab, rfl⟩)
      obtain ⟨-, h2, h3, -⟩ := hws.bin a b hab
      exact ⟨hd a (by simp) h2, hd b (by simp) h3⟩)
  have F7 : ∀ a b, ({ s1 with watches := W } : Solver).BinWatched a b →
      ({ s1 with arena := A } : Solver).InvSAt s1.propagate [a, b] := fun a b hab =>
    invSAt_bin0 hL hl0 (sb_comp hc h hn31 hev hW hB hR (fun x y hxy hf => binComp_of hY hl0 hp hxy hf) a b hab) _
  exact searchInv_bin hY hl0 hsh ((gAll_spec _ hlay).2.1) (sh_noLive hlay) (by rw [hrefs]; exact hrefY.symm)
    F1 (fun l b r hm => by rw [hrefs]; exact F2 l b r hm) F3
    (by show 2 * s1.vars.toNat ≤ W.size; rw [hsz]; exact hws.watchesSize) F4 F5 F6 F7
    (fun l hl => by
      show ({ s1 with watches := W } : Solver).entries l = []
      rw [sb_entries_ge h (by simp only [sh] at hl; omega)]; exact hws.high l hl)
    (fun a b hab => sb_btaut h hn31 hW hBY hR.lt a b hab)

end Sem

end Solver
end LeanKissat
