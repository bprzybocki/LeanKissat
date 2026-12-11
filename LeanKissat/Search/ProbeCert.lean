import LeanKissat.Core.Watch
import LeanKissat.Core.SortLits
import LeanKissat.Proofs.Vec
import LeanKissat.Proofs.Loop

/-!
# Certificates of the probing propagation loops

The propagation loops of the backbone computation (`backbone.c`) and of transitive reduction
(`transitive.c`) stop because every assignment fills a zero entry of `values` (an unassigned
literal) and pushes one trail literal: the measure is `freeSlots s + (trail.size - i)`. This
needs the literals of the binary watches to lie inside `values` (`BinOK`); during the reduction of
`src` the removed watches of `src` hold `ILLEGAL_LIT`, which the transitive watch loop skips
(`TBinOK src`). The certificates are erased proof arguments, not runtime checks.
-/

namespace LeanKissat
namespace Solver

/-! ### Loop and vector lemmas (used by the certificates and the proofs) -/

/-- A loop over `[:n]` that may stop early: `P j` before index `j`, `Q` at the end. -/
theorem forIn_range_idx_done {β : Type} (P : Nat → β → Prop) (Q : β → Prop) (n : Nat)
    (f : Nat → β → Id (ForInStep β))
    (hf : ∀ j b, j < n → P j b → (∃ c, f j b = ForInStep.yield c ∧ P (j + 1) c) ∨
      (∃ c, f j b = ForInStep.done c ∧ Q c))
    (hn : ∀ b, P n b → Q b) (b : β) (hb : P 0 b) : Q (forIn [:n] b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have key : ∀ (m a : Nat) (b : β), a + m = n → P a b → Q (forIn (List.range' a m) b f) := by
    intro m
    induction m with
    | zero => intro a b h hb; simp only [Nat.add_zero] at h; subst h; exact hn b hb
    | succ m ih =>
      intro a b h hb
      rw [List.range'_succ, List.forIn_cons]
      rcases hf a b (by omega) hb with ⟨c, hc, hP⟩ | ⟨c, hc, hQ⟩
      · rw [hc]; exact ih (a + 1) c (by omega) hP
      · rw [hc]; exact hQ
  exact key _ 0 b (by simp [Std.Legacy.Range.size]) hb

theorem wvec_get!_eq (ws : WVec) (p : Nat) (hp : p < ws.data.toList.length) : ws.get! p = ws.data.toList[p] := by
  show ws.data[p]! = _
  rw [getElem!_pos ws.data p (by simpa using hp)]; simp

theorem removeFromVector_spec (ws : WVec) (x : UInt32) :
    (removeFromVector ws x).data.toList = ws.data.toList.erase x := by
  unfold removeFromVector
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun i : Nat => (i < ws.size ∧ ws.get! i = x ∧ ∀ q < i, ws.get! q ≠ x) ∨
      (i = ws.size ∧ ∀ q < ws.size, ws.get! q ≠ x))
    (P := fun w : WVec => w.data.toList = ws.data.toList.erase x) ?_ ?_
  · refine forIn_range_idx_done (fun j (st : Nat) => st = ws.size ∧ ∀ q < j, ws.get! q ≠ x)
      (fun st => (st < ws.size ∧ ws.get! st = x ∧ ∀ q < st, ws.get! q ≠ x) ∨ (st = ws.size ∧ ∀ q < ws.size, ws.get! q ≠ x))
      _ _ ?_ ?_ _ ⟨rfl, fun q h => absurd h (Nat.not_lt_zero _)⟩
    · intro j st hj ⟨hst, hq⟩
      by_cases hx : (ws.get! j == x) = true
      · right; exact ⟨j, by rw [ite_eq_left hx]; rfl, Or.inl ⟨hj, by simpa using hx, hq⟩⟩
      · left
        refine ⟨st, by rw [ite_eq_right hx]; rfl, hst, fun q hq' => ?_⟩
        by_cases e : q = j
        · subst e; simpa using hx
        · exact hq q (by omega)
    · intro st ⟨hst, hq⟩; exact Or.inr ⟨hst, hq⟩
  intro i hi
  have hsz : ws.size = ws.data.toList.length := by simp [WVec.size]
  have hget : ∀ q (hq : q < ws.size), ws.get! q = ws.data.toList[q]'(by omega) := fun q hq => wvec_get!_eq ws q (by omega)
  rcases hi with ⟨hlt, hix, hfirst⟩ | ⟨hieq, hnone⟩
  · -- the shifting loop
    have key := forIn_range'_all (fun k (w : WVec) => i + 1 ≤ k ∧ w.size = ws.size ∧ ∀ q, q < ws.size →
        w.get! q = if q < i then ws.get! q else if q < k - 1 then ws.get! (q + 1) else ws.get! q)
      (fun j (w : WVec) => (pure (ForInStep.yield (w.set! (j - 1) (w.get! j))) : Id (ForInStep WVec))) ws.size
      (fun j w hj ⟨h0, h1, h2⟩ => by
        refine ⟨_, rfl, by omega, by simp [WVec.set!, WVec.size] at h1 ⊢; exact h1, fun q hq => ?_⟩
        rw [WVec.get!_set!, h1]
        by_cases e : j - 1 = q
        · rw [ite_eq_left ⟨e, hq⟩, h2 j hj, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
          congr 1; omega
        · rw [ite_eq_right (fun h => e h.1), h2 q hq]
          by_cases hqi : q < i
          · rw [ite_eq_left hqi, ite_eq_left hqi]
          · rw [ite_eq_right hqi, ite_eq_right hqi]
            by_cases hq1 : q < j - 1
            · rw [ite_eq_left hq1, ite_eq_left (by omega)]
            · rw [ite_eq_right hq1, ite_eq_right (by omega)])
      (ws.size - (i + 1)) (i + 1) ws (by omega) ⟨Nat.le_refl _, rfl, fun q hq => by
        by_cases h : q < i
        · rw [ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right (by omega)]⟩
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hrs : Std.Legacy.Range.size [i + 1:ws.size] = ws.size - (i + 1) := by
      simp [Std.Legacy.Range.size]
    rw [hrs]
    generalize forIn (m := Id) (List.range' (i + 1) (ws.size - (i + 1))) ws _ = w at key
    obtain ⟨_, k1, k2⟩ := key
    show (if i < ws.size then w.shrink (ws.size - 1) else w).data.toList = _
    rw [ite_eq_left hlt]
    show (w.data.shrink (ws.size - 1)).toList = _
    rw [Array.toList_shrink]
    -- the first occurrence
    have hidx : ws.data.toList.idxOf? x = some i := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨by omega, by rw [← hget i hlt]; exact hix, fun q hq => by rw [← hget q (by omega)]; exact hfirst q hq⟩
    rw [List.erase_eq_eraseIdx, hidx]
    dsimp only
    have hw1 : w.data.toList.length = ws.size := by simpa [WVec.size] using k1
    have hl1 : (List.take (ws.size - 1) w.data.toList).length = ws.size - 1 := by simp [hw1]
    have hl2 : (ws.data.toList.eraseIdx i).length = ws.size - 1 := by
      rw [List.length_eraseIdx_of_lt (by omega)]; omega
    apply List.ext_getElem (by rw [hl1, hl2])
    intro q h1 h2
    have hq1 : q < ws.size - 1 := by omega
    have hqw : q < w.data.toList.length := by omega
    rw [List.getElem_take, ← wvec_get!_eq w q hqw, k2 q (by omega), List.getElem_eraseIdx]
    by_cases hqi : q < i
    · rw [ite_eq_left hqi, dite_eq_left_of_eq_true (eq_true hqi), hget q (by omega)]
    · rw [ite_eq_right hqi, dite_eq_right_of_eq_false (eq_false hqi), ite_eq_left hq1, hget (q + 1) (by omega)]
  · subst hieq
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hrs : Std.Legacy.Range.size [ws.size + 1:ws.size] = 0 := by simp [Std.Legacy.Range.size]
    rw [hrs]
    show (if ws.size < ws.size then ws.shrink (ws.size - 1) else ws).data.toList = _
    rw [ite_eq_right (Nat.lt_irrefl _)]
    symm; apply List.erase_of_not_mem
    intro hm
    obtain ⟨q, hq, e⟩ := List.getElem_of_mem hm
    exact hnone q (by omega) (by rw [hget q (by omega)]; exact e)


/-! ### The measure -/

/-- The number of zero bytes of `v` below `n`. -/
def countZ (v : ByteArray) : Nat → Nat
  | 0 => 0
  | n + 1 => countZ v n + if v.get! n = 0 then 1 else 0

theorem countZ_congr {a b : ByteArray} : ∀ n, (∀ k, k < n → a.get! k = b.get! k) → countZ a n = countZ b n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [countZ]; rw [countZ_congr n (fun k hk => h k (by omega)), h n (by omega)]

theorem countZ_set_le (v : ByteArray) (j : Nat) {x : UInt8} (hx : x ≠ 0) :
    ∀ n, countZ (v.set! j x) n ≤ countZ v n
  | 0 => Nat.le_refl _
  | n + 1 => by
    simp only [countZ]
    have ih := countZ_set_le v j hx n
    have key : (if (v.set! j x).get! n = 0 then 1 else 0) ≤ (if v.get! n = 0 then 1 else 0) := by
      rw [ByteArray.get!_set!]
      by_cases c : j = n ∧ j < v.size
      · rw [ite_eq_left c, ite_eq_right hx]; exact Nat.zero_le _
      · rw [ite_eq_right c]; exact Nat.le_refl _
    omega

theorem countZ_set_lt (v : ByteArray) {j : Nat} {x : UInt8} (hx : x ≠ 0) (hj : j < v.size)
    (h0 : v.get! j = 0) : ∀ n, j < n → countZ (v.set! j x) n < countZ v n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [countZ]
    by_cases e : j = n
    · subst e
      rw [countZ_congr j (fun k hk => ByteArray.get!_set!_ne v j k x (by omega)),
        ByteArray.get!_set!_self v j x hj, h0]
      simp [hx]
    · have ih := countZ_set_lt v hx hj h0 n (by omega)
      rw [ByteArray.get!_set!_ne v j n x e]
      omega

/-- Assigning `l` (`values[l] = TRUE`, `values[NOT l] = FALSE`) does not add zero entries. -/
theorem countZ_assign_le (v : ByteArray) (l : Lit) (n : Nat) :
    countZ ((v.set! l.toNat VAL_TRUE).set! (NOT l).toNat VAL_FALSE) n ≤ countZ v n :=
  Nat.le_trans (countZ_set_le _ _ (by decide) n) (countZ_set_le _ _ (by decide) n)

/-- Assigning an unassigned literal `l < n ≤ values.size` fills a zero entry. -/
theorem countZ_assign_lt (v : ByteArray) {l : Lit} {n : Nat} (hl : l.toNat < n) (hn : n ≤ v.size)
    (h0 : v.get! l.toNat = 0) :
    countZ ((v.set! l.toNat VAL_TRUE).set! (NOT l).toNat VAL_FALSE) n < countZ v n :=
  Nat.lt_of_le_of_lt (countZ_set_le _ _ (by decide) n) (countZ_set_lt v (by decide) (by omega) h0 n hl)

/-- The unassigned literals (zero entries of `values` below `2 * vars`). -/
def freeSlots (s : Solver) : Nat := countZ s.asg.values (2 * s.vars.toNat)

theorem Bool.or3_left {a b c : Bool} (h : ¬ (a || b || c) = true) : a = false := by
  cases a <;> simp_all

theorem vZero : ∀ v : UInt8, vPos v = false → vNeg v = false → v = 0 := by decide

/-! ### The certificates -/

/-- The binary watch words of `ws` hold literals below `n`. -/
def WBin (n : Nat) (ws : WVec) : Prop :=
  ∀ w ∈ ws.data.toList, watchIsBinary w = true → (watchLit w).toNat < n

/-- `WBin`, except that the removed binary watches (`ILLEGAL_LIT`) are allowed. -/
def WBinT (n : Nat) (ws : WVec) : Prop :=
  ∀ w ∈ ws.data.toList, watchIsBinary w = true → (watchLit w).toNat < n ∨ watchLit w = ILLEGAL_LIT

/-- The binary watch literals lie inside `values`. -/
structure BinOK (s : Solver) : Prop where
  vsize : 2 * s.vars.toNat ≤ s.asg.values.size
  bins : ∀ l : Lit, WBin (2 * s.vars.toNat) (s.watchesOf l)

/-- `BinOK` during the transitive reduction of `src`: the watches of `src` may hold `ILLEGAL_LIT`. -/
structure TBinOK (src : Lit) (s : Solver) : Prop where
  vsize : 2 * s.vars.toNat ≤ s.asg.values.size
  bins : ∀ l : Lit, l ≠ src → WBin (2 * s.vars.toNat) (s.watchesOf l)
  srcB : WBinT (2 * s.vars.toNat) (s.watchesOf src)

/-- The watches, the variables and the size of `values` are kept. -/
def WFrame (s t : Solver) : Prop :=
  t.watches = s.watches ∧ t.vars = s.vars ∧ t.asg.values.size = s.asg.values.size

theorem WFrame.refl (s : Solver) : WFrame s s := ⟨rfl, rfl, rfl⟩

theorem WFrame.trans {s t u : Solver} (h1 : WFrame s t) (h2 : WFrame t u) : WFrame s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem BinOK.of_frame {s t : Solver} (h : BinOK s) (hf : WFrame s t) : BinOK t := by
  obtain ⟨hw, hv, hs⟩ := hf
  exact ⟨by rw [hv, hs]; exact h.vsize, fun l => by unfold watchesOf; rw [hw, hv]; exact h.bins l⟩

theorem TBinOK.of_frame {src : Lit} {s t : Solver} (h : TBinOK src s) (hf : WFrame s t) : TBinOK src t := by
  obtain ⟨hw, hv, hs⟩ := hf
  exact ⟨by rw [hv, hs]; exact h.vsize, fun l hl => by unfold watchesOf; rw [hw, hv]; exact h.bins l hl,
    by unfold watchesOf; rw [hw, hv]; exact h.srcB⟩

theorem BinOK.tbin {s : Solver} (h : BinOK s) (src : Lit) : TBinOK src s :=
  ⟨h.vsize, fun l _ => h.bins l, fun w hw hb => Or.inl (h.bins src w hw hb)⟩

/-- The measure relation of a propagation step: the frame is kept, the trail grows, and the free
  slots plus the trail size do not grow. -/
def PMeas (s t : Solver) : Prop :=
  WFrame s t ∧ s.asg.trail.size ≤ t.asg.trail.size ∧
    t.freeSlots + t.asg.trail.size ≤ s.freeSlots + s.asg.trail.size

theorem PMeas.refl (s : Solver) : PMeas s s := ⟨WFrame.refl s, Nat.le_refl _, Nat.le_refl _⟩

theorem PMeas.trans {s t u : Solver} (h1 : PMeas s t) (h2 : PMeas t u) : PMeas s u :=
  ⟨h1.1.trans h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h2.2.2 h1.2.2⟩

theorem PMeas.of_frame {s t : Solver} (hf : WFrame s t) (ht : t.asg.trail = s.asg.trail)
    (hv : t.asg.values = s.asg.values) : PMeas s t := by
  refine ⟨hf, by rw [ht]; exact Nat.le_refl _, ?_⟩
  unfold freeSlots; rw [ht, hv, hf.2.1]; exact Nat.le_refl _

/-- The step of an assignment of `l` (values and one trail literal). -/
theorem PMeas.assign {s t : Solver} (l : Lit) (hw : t.watches = s.watches) (hv : t.vars = s.vars)
    (hval : t.asg.values = (s.asg.values.set! l.toNat VAL_TRUE).set! (NOT l).toNat VAL_FALSE)
    (htr : t.asg.trail.size = s.asg.trail.size + 1)
    (hin : l.toNat < 2 * s.vars.toNat) (hs : 2 * s.vars.toNat ≤ s.asg.values.size)
    (h0 : s.asg.values.get! l.toNat = 0) : PMeas s t := by
  refine ⟨⟨hw, hv, by rw [hval]; simp⟩, by omega, ?_⟩
  unfold freeSlots
  rw [hval, hv, htr]
  have := countZ_assign_lt s.asg.values hin hs h0
  omega

/-! ### Watch-list membership -/

theorem WVec.getElem_mem (ws : WVec) (p : Nat) (h : p < ws.size) : ws[p] ∈ ws.data.toList := by
  show ws.data[p]'h ∈ ws.data.toList
  exact Array.getElem_mem_toList h

theorem WBin.get {n : Nat} {ws : WVec} (h : WBin n ws) {p : Nat} (hp : p < ws.size)
    (hb : watchIsBinary ws[p] = true) : (watchLit ws[p]).toNat < n :=
  h _ (WVec.getElem_mem ws p hp) hb

theorem WBin.remove {n : Nat} {ws : WVec} (h : WBin n ws) (x : UInt32) : WBin n (removeFromVector ws x) := by
  intro w hw hb
  rw [removeFromVector_spec] at hw
  exact h w (List.mem_of_mem_erase hw) hb

theorem WBinT.remove {n : Nat} {ws : WVec} (h : WBinT n ws) (x : UInt32) : WBinT n (removeFromVector ws x) := by
  intro w hw hb
  rw [removeFromVector_spec] at hw
  exact h w (List.mem_of_mem_erase hw) hb

theorem WBin.wbinT {n : Nat} {ws : WVec} (h : WBin n ws) : WBinT n ws := fun w hw hb => Or.inl (h w hw hb)

theorem watchLit_binaryWatch_illegal : watchLit (binaryWatch ILLEGAL_LIT) = ILLEGAL_LIT := by decide

theorem WBinT.set_illegal {n : Nat} {ws : WVec} (h : WBinT n ws) (q : Nat) :
    WBinT n (ws.set! q (binaryWatch ILLEGAL_LIT)) := by
  intro w hw hb
  have hw' : w ∈ ws.data.toList.set q (binaryWatch ILLEGAL_LIT) := by
    simpa [WVec.set!, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] using hw
  rcases List.mem_or_eq_of_mem_set hw' with hm | e
  · exact h w hm hb
  · subst e; exact Or.inr watchLit_binaryWatch_illegal

/-- The watch list of `l` after modifying the one of `k`. -/
theorem watchesOf_modify (s : Solver) (k l : Lit) (f : WVec → WVec) :
    (s.modifyWatches k f).watchesOf l = if l = k ∧ k.toNat < s.watches.size then f (s.watchesOf k)
      else s.watchesOf l := by
  unfold modifyWatches watchesOf
  dsimp only
  simp only [getElem!_def, Array.getElem?_modify]
  by_cases e : l = k
  · subst e
    by_cases hk : l.toNat < s.watches.size
    · simp [hk]
    · simp [hk]
  · have hne : k.toNat ≠ l.toNat := fun h => e (UInt32.toNat_inj.mp h).symm
    simp [e, hne]

end Solver
end LeanKissat
