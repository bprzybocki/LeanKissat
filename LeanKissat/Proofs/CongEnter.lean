import LeanKissat.Proofs.CongInv
import LeanKissat.Proofs.CongFlush
import LeanKissat.Proofs.CongSort

/-!
# Congruence closure: entering dense mode and `extract_binaries`

`init_closure` and `kissat_enter_dense_mode (solver, &binaries)`: the irredundant binary clauses
with unassigned literals are saved (`flush_large_watches`, without duplicates) and all watches
are removed. `extract_binaries` strengthens irredundant ternary clauses with three unassigned
literals by saved binary clauses into new binary clauses, which are deduplicated. C asserts that
the number of pushed pairs is the number `extracted` of strengthened clauses.

`find_binary` relies on the saved pairs being sorted by their first literal (`enter_sorted`):
`sortGroups` sorts every group of pairs with the same first literal by the second literal and
records its offset and size, so `find_binary` finds exactly the saved pairs (`findBinary_iff`).
A strengthened pair of a live clause has two distinct, non-complementary, unassigned literals
(`cand_spec`), so `add_binary_clause` pushes exactly one pair and learns no unit
(`addBinaryClause_push`); the pushed pairs are new (not found) and the radix sort with the
adjacent deduplication keeps a duplicate-free subset of them (`dedupLoop_spec`).
-/

namespace LeanKissat
namespace Closure
open Solver

variable {Φ : (Nat → Bool) → Prop}

namespace EnterAux

theorem foldl_push_toList {α : Type} (f : Nat → α) :
    ∀ (L : List Nat) (acc : Array α), (L.foldl (fun acc i => acc.push (f i)) acc).toList = acc.toList ++ L.map f := by
  intro L
  induction L with
  | nil => intro acc; simp
  | cons i L ih => intro acc; rw [List.foldl_cons, ih]; simp

theorem toPairs_toList (irr : U32Vec) : (toPairs irr).toList = pairsOf irr := by
  unfold toPairs pairsOf
  rw [foldl_push_toList (fun i => (irr.get! (2 * i), irr.get! (2 * i + 1))), List.range_eq_range']
  rfl

theorem range_map_get (n i : Nat) (hi : i < n) : ((List.range n).toArray.map UInt32.ofNat)[i]! = UInt32.ofNat i := by
  rw [getElem!_pos _ i (by simpa using hi)]
  simp

theorem replicate_get_nil (n k : Nat) : ((Array.replicate n (#[] : Array Nat))[k]!) = #[] := by
  by_cases h : k < n
  · rw [getElem!_pos _ k (by simpa using h)]; simp
  · rw [getElem!_neg _ k (by simpa using h)]; rfl

/-- A literal of a database clause that is valid and unassigned is a closure literal. -/
theorem litE_of_db {u : Solver} (hS : SearchInv Φ u) {c : List Lit} (hc : u.InDB c) {x : Lit} (hx : x ∈ c)
    (hv : u.ValidLit x) (h0 : u.value x = 0) : LitE u x := by
  refine ⟨hv, h0, ?_⟩
  have hN := hS.act.db c hc x hx hv
  have hun : ¬ u.IsTrue x ∧ ¬ u.IsFalse x := by
    unfold IsTrue IsFalse; unfold value at h0; rw [h0]; exact ⟨by decide, by decide⟩
  have hA := asgF_of_unassigned hS.inv.core hun
  unfold nvF at hN; rw [hA] at hN
  cases e : actF u.flags (IDX x).toNat
  · rw [e] at hN; simp at hN
  · rfl

end EnterAux
open EnterAux

/-- `init_closure` and entering dense mode. -/
theorem enter_spec {u : Solver} (hR : Root Φ u) :
    EI Φ u { init u with binaries := toPairs u.enterDenseModeIrr.1 } u.enterDenseModeIrr.2 ∧
      (toPairs u.enterDenseModeIrr.1).toList.Nodup := by
  have hS := hR.inv
  have F := flushLargeWatchesIrredundant_spec hS.inv hS.marks
  have f8 := flushLargeWatchesIrredundant_act u
  have f9 := flushLargeWatchesIrredundant_fx u
  have hnd := flushLargeWatchesIrredundant_nodup hS.inv hS.marks
  have e : u.enterDenseModeIrr =
      (u.flushLargeWatchesIrredundant.1, { u.flushLargeWatchesIrredundant.2 with watching := false }) := rfl
  rw [e]
  generalize u.flushLargeWatchesIrredundant = R at F f8 f9 hnd
  obtain ⟨irr, s2⟩ := R
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := F
  dsimp only at f1 f2 f3 f4 f5 f6 f7 f8 f9 hnd ⊢
  have x2 : stripX s2 = stripX u := (stripX_of_strip f1).trans rfl
  have ex : ∀ {α : Type} (g : Solver → α), (∀ x, g (stripX x) = g x) → g s2 = g u := by
    intro α g hg; rw [← hg s2, ← hg u, x2]
  have s2ar : s2.arena = u.arena := by have := congrArg Solver.arena f1; exact this
  have s2v : s2.vars = u.vars := ex (·.vars) (fun _ => rfl)
  have s2m : s2.marks = u.marks := ex (·.marks) (fun _ => rfl)
  have s2an : s2.analyzed = u.analyzed := ex (·.analyzed) (fun _ => rfl)
  have hvb := hS.inv.ws.varsBound
  refine ⟨⟨⟨hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- fr
    refine ⟨?_, by rw [s2ar]; exact GSet.refl _, fun x _ h1 h2 => ?_, f8, f9⟩
    · have := congrArg (fun x : Solver => ({ x with outOfResources := false, marks := ByteArray.empty, analyzed := U32Vec.empty, watching := false } : Solver)) x2
      exact this
    · have h1' : u.arena.garbage x = true := by rw [← s2ar]; exact h1
      rw [h1'] at h2; cases h2
  · -- ci
    refine ⟨?_, fun l hl => ?_, fun p hp => ?_, fun id hid => ?_⟩
    · show ((List.range (2 * u.vars.toNat)).toArray.map UInt32.ofNat).size = _; simp
    · show SameVal Φ l ((List.range (2 * u.vars.toNat)).toArray.map UInt32.ofNat)[l.toNat]!
      rw [range_map_get _ _ hl, UInt32.ofNat_toNat]; exact SameVal.refl _ _
    · exact absurd hp (by simp [init])
    · exact absurd hid (by simp [init])
  · -- bins
    intro p hp
    rw [toPairs_toList] at hp
    obtain ⟨g1, g2, g3, g4⟩ := f6 p hp
    obtain ⟨-, k2, k3, -⟩ := hS.inv.ws.bin _ _ g1
    have hdb : u.InDB [p.1, p.2] := Or.inr ⟨p.1, p.2, g1, rfl⟩
    exact ⟨hS.inv.db _ hdb, litE_of_db hS hdb (by simp) k2 g2, litE_of_db hS hdb (by simp) k3 g3, g4,
      hS.x.btaut _ _ g1⟩
  · -- bcomp
    intro a b hab ha hb hlt
    rw [toPairs_toList]
    exact f7 a b (validLit_lt (hS.inv.ws.bin a b hab).2.1) hab ha hb hlt
  · intro id hid; exact absurd hid (by simp [init])
  · intro id hid; exact absurd hid (by simp [init])
  · -- links
    intro i hi hne
    exact absurd (range_map_get _ i hi) hne
  · -- rneg
    intro i hi
    have hi' : (litOf i).toNat = i := by simp; omega
    have hn : (NOT (litOf i)).toNat < 2 * u.vars.toNat := NOT_lt (by omega) (by rw [hi']; exact hi)
    show ((List.range (2 * u.vars.toNat)).toArray.map UInt32.ofNat)[(NOT (litOf i)).toNat]! =
      NOT ((List.range (2 * u.vars.toNat)).toArray.map UInt32.ofNat)[i]!
    rw [range_map_get _ _ hn, range_map_get _ _ hi, UInt32.ofNat_toNat]
  · intro id hid; exact absurd hid (by simp [init])
  · intro x _ id hid; rw [show ({ init u with binaries := toPairs irr } : Closure).occurrences = Array.replicate (2 * u.vars.toNat) #[] from rfl, replicate_get_nil] at hid; simp at hid
  · intro id hid; exact absurd hid (by simp [init])
  · exact f2
  · exact f4
  · intro l id hid; rw [show ({ init u with binaries := toPairs irr } : Closure).occurrences = Array.replicate (2 * u.vars.toNat) #[] from rfl, replicate_get_nil] at hid; simp at hid
  · intro l hl; simp [init] at hl
  · rfl
  · show (Array.replicate u.vars.toNat false).size = u.vars.toNat; simp
  · intro i hi
    have e0 : (Array.replicate u.vars.toNat false)[i]! = false := by
      by_cases hl : i < u.vars.toNat
      · rw [getElem!_pos _ i (by simpa using hl)]; simp
      · rw [getElem!_neg _ i (by simpa using hl)]; rfl
    exact absurd ((show (Array.replicate u.vars.toNat false)[i]! = true from hi).symm.trans e0) (by decide)
  · exact MarksClean.congr s2m s2v hS.marks
  · show s2.analyzed.size = 0; rw [s2an]; exact hS.anaEmpty
  · exact f3
  · show s2.marks.size = u.marks.size; rw [s2m]
  · rw [toPairs_toList]; exact hnd

/-- Entering dense mode leaves the watching mode. -/
theorem enter_watching (u : Solver) : u.enterDenseModeIrr.2.watching = false := rfl

/-- Entering dense mode empties the watch lists of the literals. -/
theorem enter_wlow {u : Solver} (hR : Root Φ u) :
    ∀ l, l < 2 * u.vars.toNat → (u.enterDenseModeIrr.2.watches[l]!).data.size = 0 :=
  (flushLargeWatchesIrredundant_spec hR.inv.inv hR.inv.marks).2.2.1

namespace EnterAux

/-- The pairs are sorted by their first literal. -/
abbrev Sorted1 (L : List (Lit × Lit)) : Prop := L.Pairwise (fun p q => p.1.toNat ≤ q.1.toNat)

/-- The invariant of the outer loop of `flush_large_watches` for sortedness. -/
def FLSo (s : Solver) (L : Nat) (st : U32Vec × ByteArray × Array WVec × Solver) : Prop :=
  FLO s L st ∧ Sorted1 (pairsOf st.1) ∧ ∀ pr ∈ pairsOf st.1, pr.1.toNat < L

theorem step_sorted {s : Solver} (hs : SInv Φ s) (hmk : MarksClean s) (l : Nat)
    (hl : l < 2 * s.vars.toNat) (st : U32Vec × ByteArray × Array WVec × Solver) (h : FLSo s l st) :
    Sorted1 (pairsOf (flwLoop (UInt32.ofNat l) (st.2.2.2.value (UInt32.ofNat l)) st.2.2.1[l]! 0 st.1 st.2.1 st.2.2.2
        #[]).1) ∧
      ∀ pr ∈ pairsOf (flwLoop (UInt32.ofNat l) (st.2.2.2.value (UInt32.ofNat l)) st.2.2.1[l]! 0 st.1 st.2.1
        st.2.2.2 #[]).1, pr.1.toNat < l + 1 := by
  obtain ⟨irr, marks, wss, s'⟩ := st
  obtain ⟨⟨_, f2, _, _, _, f6, f7, _, _⟩, hn, hb⟩ := h
  dsimp only at f2 f6 f7 hn hb ⊢
  have hvb := hs.ws.varsBound
  have hlit : (UInt32.ofNat l).toNat = l := by simp; omega
  generalize hlitd : UInt32.ofNat l = lit at hlit ⊢
  have hws : wss[l]! = s.watches[l]! := f6 l (Nat.le_refl _)
  have hR : parseWatches (wss[l]!).data.toList = s.entries lit := by
    rw [hws]; unfold Solver.entries Solver.watchesOf; rw [hlit]
  have hWok : WordsOK (wss[l]!).data.toList := by
    rw [hws]; have := hs.ws.words lit; unfold Solver.watchesOf at this; rw [hlit] at this; exact this
  have hloop := flw_loop lit (s'.value lit) (wss[l]!) (parseWatches (wss[l]!).data.toList)
    (irr, marks, s', #[]) 0 (by simp; exact (encode_parse _ hWok).symm) (parse_wf _)
  have hbnd : ∀ b, WEntry.bin b ∈ parseWatches (wss[l]!).data.toList → b.toNat < marks.size := by
    intro b hbin
    rw [hR] at hbin
    have hv := (hs.ws.bin lit b hbin).2.2.1
    unfold ValidLit at hv
    rw [IDX_toNat] at hv
    have := hmk.2
    omega
  obtain ⟨Q, hQ, hQ1, -⟩ := FlushNodup.run_nodup lit (s'.value lit) (pairsOf irr)
    (parseWatches (wss[l]!).data.toList) (irr, marks, s', #[]) [] f7 (by simp) (fun pr hpr => by simp at hpr)
    List.nodup_nil hbnd
  rw [← hloop] at hQ
  rw [hQ]
  refine ⟨List.pairwise_append.mpr ⟨hn, ?_, fun a ha b hb' => ?_⟩, fun pr hpr => ?_⟩
  · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun {a b} ha hb _ => ?_) (List.pairwise_of_forall (fun _ _ => trivial))
    rw [hQ1 a ha, hQ1 b hb]; exact Nat.le_refl _
  · have h1 := hb a ha
    rw [hQ1 b hb', hlit]
    omega
  · rcases List.mem_append.mp hpr with hpr | hpr
    · have := hb pr hpr; omega
    · rw [hQ1 pr hpr, hlit]; omega

theorem flushLargeWatchesIrredundant_sorted {s : Solver} (hs : SInv Φ s) (hmk : MarksClean s) :
    Sorted1 (pairsOf s.flushLargeWatchesIrredundant.1) := by
  unfold flushLargeWatchesIrredundant
  refine id_bind_inv (Q := FLSo s (2 * s.vars.toNat)) ?_ (fun st hst => hst.2.1)
  apply forIn_range_all (FLSo s) _ _ ?_ _ ?_
  · intro j st hj hst
    exact ⟨_, rfl, flo_step hs j hj st hst.1, step_sorted hs hmk j hj st hst⟩
  · have hp0 : pairsOf U32Vec.empty = [] := rfl
    refine ⟨⟨rfl, rfl, hmk.1, rfl, fun j hj => absurd hj (by omega), fun _ _ => rfl, rfl, fun pr hpr => ?_,
      fun a b ha => absurd ha (by omega)⟩, ?_, fun pr hpr => ?_⟩
    · exact absurd hpr (by dsimp only; rw [hp0]; simp)
    · dsimp only; rw [hp0]; exact List.Pairwise.nil
    · exact absurd hpr (by dsimp only; rw [hp0]; simp)

end EnterAux

/-- The saved binary clauses of dense mode are sorted by their first literal. -/
theorem enter_sorted {u : Solver} (hR : Root Φ u) :
    (toPairs u.enterDenseModeIrr.1).toList.Pairwise (fun p q => p.1.toNat ≤ q.1.toNat) := by
  rw [toPairs_toList]
  exact flushLargeWatchesIrredundant_sorted hR.inv.inv hR.inv.marks

namespace EnterAux

/-! ### `find_binary`: the sorted groups of the saved binary clauses -/

/-- The binary search of `find_binary` on a slice sorted by the second literal finds exactly the
  second literals of the slice. -/
theorem binSearch_iff (bins : Array (Lit × Lit)) (other : Lit) :
    ∀ (n l r : Nat), r - l = n →
    (∀ i j, l ≤ i → i ≤ j → j < r → bins[i]!.2.toNat ≤ bins[j]!.2.toNat) →
    (binSearch bins other l r = true ↔ ∃ m, l ≤ m ∧ m < r ∧ bins[m]!.2 = other) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro l r hn hs
  rw [binSearch]
  by_cases hlr : l < r
  · simp only [hlr, ↓reduceDIte]
    have hm1 : l ≤ (l + r) / 2 := by omega
    have hm2 : (l + r) / 2 < r := by omega
    split
    · rename_i hlt
      rw [ih (r - ((l + r) / 2 + 1)) (by omega) ((l + r) / 2 + 1) r rfl
        (fun i j h1 h2 h3 => hs i j (by omega) h2 h3)]
      constructor
      · rintro ⟨m, h1, h2, h3⟩; exact ⟨m, by omega, h2, h3⟩
      · rintro ⟨m, h1, h2, h3⟩
        refine ⟨m, ?_, h2, h3⟩
        apply Classical.byContradiction; intro hc
        have := hs m ((l + r) / 2) h1 (by omega) hm2
        rw [h3] at this
        rw [UInt32.lt_iff_toNat_lt] at hlt
        omega
    · rename_i hlt
      split
      · rename_i hgt
        rw [ih ((l + r) / 2 - l) (by omega) l ((l + r) / 2) rfl (fun i j h1 h2 h3 => hs i j h1 h2 (by omega))]
        constructor
        · rintro ⟨m, h1, h2, h3⟩; exact ⟨m, h1, by omega, h3⟩
        · rintro ⟨m, h1, h2, h3⟩
          refine ⟨m, h1, ?_, h3⟩
          apply Classical.byContradiction; intro hc
          have := hs ((l + r) / 2) m hm1 (by omega) h2
          rw [h3] at this
          rw [GT.gt, UInt32.lt_iff_toNat_lt] at hgt
          omega
      · rename_i hgt
        simp only [true_iff]
        refine ⟨(l + r) / 2, hm1, hm2, ?_⟩
        rw [UInt32.lt_iff_toNat_lt] at hlt
        rw [GT.gt, UInt32.lt_iff_toNat_lt] at hgt
        exact UInt32.toNat_inj.mp (by omega)
  · simp only [hlr, ↓reduceDIte]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro m h1 h2; omega

theorem groupEnd_spec (bins : Array (Lit × Lit)) (lit : Lit) (q : Nat) (hq : q ≤ bins.size) :
    groupEnd bins lit q ≤ bins.size ∧ (∀ m, q ≤ m → m < groupEnd bins lit q → bins[m]!.1 = lit) ∧
    (groupEnd bins lit q < bins.size → bins[groupEnd bins lit q]!.1 ≠ lit) := by
  rw [groupEnd]
  split
  · rename_i h1
    split
    · rename_i h2
      obtain ⟨a1, a2, a3⟩ := groupEnd_spec bins lit (q + 1) (by omega)
      refine ⟨a1, fun m hm1 hm2 => ?_, a3⟩
      by_cases e : m = q
      · subst e; exact beq_iff_eq.mp h2
      · exact a2 m (by omega) hm2
    · rename_i h2
      refine ⟨hq, fun m hm1 hm2 => absurd hm2 (by omega), fun _ e => h2 (by simp [e])⟩
  · exact ⟨hq, fun m hm1 hm2 => absurd hm2 (by omega), fun h => absurd h (by omega)⟩
termination_by bins.size - q

theorem perm_of_slice {α : Type} [Inhabited α] (a b : Array α) (lo hi : Nat) (hlh : lo ≤ hi)
    (hs : b.size = a.size) (hf : ∀ j, (j < lo ∨ hi ≤ j) → b[j]! = a[j]!)
    (hp : (b.extract lo hi).toList.Perm (a.extract lo hi).toList) : b.toList.Perm a.toList := by
  rw [Array.toList_extract, Array.toList_extract, List.extract_eq_take_drop, List.extract_eq_take_drop] at hp
  rw [Sorting.SliceProof.list_split3 b.toList hlh, Sorting.SliceProof.list_split3 a.toList hlh,
    Sorting.SliceProof.take_eq_of_frame a b lo hs (fun j h => hf j (Or.inl h)),
    Sorting.SliceProof.drop_eq_of_frame a b hi hs (fun j h => hf j (Or.inr h))]
  exact (List.perm_append_left_iff _).2 ((List.perm_append_right_iff _).2 hp)

theorem mem_extract_of {α : Type} [Inhabited α] (a : Array α) {lo hi j : Nat} (h1 : lo ≤ j) (h2 : j < hi)
    (h3 : hi ≤ a.size) : a[j]! ∈ (a.extract lo hi).toList := by
  rw [getElem!_pos a j (by omega)]
  rw [Array.mem_toList_iff, Array.mem_iff_getElem]
  refine ⟨j - lo, by simp; omega, ?_⟩
  rw [Array.getElem_extract]
  congr 1; omega

theorem of_mem_extract {α : Type} [Inhabited α] (a : Array α) {lo hi : Nat} {x : α}
    (h : x ∈ (a.extract lo hi).toList) : ∃ k, lo ≤ k ∧ k < hi ∧ k < a.size ∧ a[k]! = x := by
  rw [Array.mem_toList_iff, Array.mem_iff_getElem] at h
  obtain ⟨i, hi, e⟩ := h
  simp only [Array.size_extract] at hi
  rw [Array.getElem_extract] at e
  refine ⟨lo + i, by omega, by omega, by omega, ?_⟩
  rw [getElem!_pos a (lo + i) (by omega)]; exact e

theorem mem_iff_get {α : Type} [Inhabited α] (a : Array α) (x : α) :
    x ∈ a.toList ↔ ∃ m, m < a.size ∧ a[m]! = x := by
  rw [Array.mem_toList_iff, Array.mem_iff_getElem]
  constructor
  · rintro ⟨m, hm, e⟩; exact ⟨m, hm, by rw [getElem!_pos a m hm]; exact e⟩
  · rintro ⟨m, hm, e⟩; exact ⟨m, hm, by rw [getElem!_pos a m hm] at e; exact e⟩

/-- Sorting a group of `extract_binaries` by the second literal. -/
theorem sortStep_spec (bins : Array (Lit × Lit)) (p q : Nat) (hq : q ≤ bins.size) :
    (if q - p < 32 then Sorting.sortArrayRange (fun a b => a.2 < b.2) lessSnd_asymm bins p q hq
      else Radix.radixSortArrayRange32 (fun a => a.2) bins p q).size = bins.size ∧
    (∀ j, (j < p ∨ q ≤ j) → (if q - p < 32 then Sorting.sortArrayRange (fun a b => a.2 < b.2) lessSnd_asymm bins p q hq
      else Radix.radixSortArrayRange32 (fun a => a.2) bins p q)[j]! = bins[j]!) ∧
    ((if q - p < 32 then Sorting.sortArrayRange (fun a b => a.2 < b.2) lessSnd_asymm bins p q hq
      else Radix.radixSortArrayRange32 (fun a => a.2) bins p q).extract p q).toList.Perm (bins.extract p q).toList ∧
    (∀ i j, p ≤ i → i ≤ j → j < q →
      (if q - p < 32 then Sorting.sortArrayRange (fun a b => a.2 < b.2) lessSnd_asymm bins p q hq
        else Radix.radixSortArrayRange32 (fun a => a.2) bins p q)[i]!.2.toNat ≤
      (if q - p < 32 then Sorting.sortArrayRange (fun a b => a.2 < b.2) lessSnd_asymm bins p q hq
        else Radix.radixSortArrayRange32 (fun a => a.2) bins p q)[j]!.2.toNat) := by
  split
  · refine ⟨Sorting.sortArrayRange_size _ _ _ _ _ _, Sorting.sortArrayRange_frame _ _ _ _ _ hq,
      Sorting.sortArrayRange_slice_perm _ _ _ _ _ hq, fun i j h1 h2 h3 => ?_⟩
    exact Sorting.sortArrayRange_sorted (fun a b => a.2 < b.2) lessSnd_asymm (fun a => a.2.toNat)
      (fun x y => by simp [UInt32.lt_iff_toNat_lt]) bins p q hq i j h1 h2 h3
  · refine ⟨Radix.radixSortCore_size _ _ _ _ _, Radix.radixSortCore_frame _ _ _ _ _ hq,
      Radix.radixSortCore_slice_perm _ _ _ _ _ hq, fun i j h1 h2 h3 => ?_⟩
    have := Radix.radixSortCore_sorted 32 (Or.inl rfl) (fun x : Lit × Lit => x.2.toUInt64)
      (fun _ x => by simp; exact UInt32.toNat_lt _) bins p q hq i j h1 h2 h3
    simp only [UInt32.toNat_toUInt64] at this
    exact this

/-- The invariant of the sorting loop of `extract_binaries` at the group boundary `p`: the
  groups before `p` are sorted by the second literal and their offsets and sizes are recorded. -/
structure SGI (B : Array (Lit × Lit)) (N p : Nat) (cur : Array (Lit × Lit)) (offs : Array (Nat × Nat)) :
    Prop where
  size : cur.size = B.size
  fst : ∀ j : Nat, cur[j]!.1 = B[j]!.1
  perm : cur.toList.Perm B.toList
  rest : ∀ j : Nat, p ≤ j → cur[j]! = B[j]!
  osize : offs.size = N
  grp : ∀ x : Nat, x < N → ∀ m : Nat, (offs[x]!.1 ≤ m ∧ m < offs[x]!.1 + offs[x]!.2) ↔
    (m < p ∧ (B[m]!.1).toNat = x)
  srt : ∀ x : Nat, x < N → ∀ i j : Nat, offs[x]!.1 ≤ i → i ≤ j → j < offs[x]!.1 + offs[x]!.2 →
    cur[i]!.2.toNat ≤ cur[j]!.2.toNat
  bd : p ≤ B.size
  bnd : 0 < p → p < B.size → B[p-1]!.1 ≠ B[p]!.1

theorem sgi_init (B : Array (Lit × Lit)) (N : Nat) : SGI B N 0 B (Array.replicate N (0, 0)) := by
  have e : ∀ x, x < N → (Array.replicate N ((0 : Nat), (0 : Nat)))[x]! = (0, 0) := by
    intro x hx; rw [getElem!_pos _ x (by simpa using hx)]; simp
  refine ⟨rfl, fun _ => rfl, List.Perm.refl _, fun _ _ => rfl, by simp, fun x hx m => ?_,
    fun x hx i j h1 h2 h3 => ?_, Nat.zero_le _, fun h => absurd h (by omega)⟩
  · rw [e x hx]; simp
  · rw [e x hx] at h3; simp at h3

theorem sgi_step {B : Array (Lit × Lit)} {N p : Nat} {cur : Array (Lit × Lit)} {offs : Array (Nat × Nat)}
    (hsB : ∀ i j, i ≤ j → j < B.size → (B[i]!.1).toNat ≤ (B[j]!.1).toNat)
    (hvB : ∀ j, j < B.size → (B[j]!.1).toNat < N)
    (h : SGI B N p cur offs) (hp : p < B.size) (hq0 : groupEnd cur cur[p]!.1 (p + 1) ≤ cur.size) :
    SGI B N (groupEnd cur cur[p]!.1 (p + 1))
      (if groupEnd cur cur[p]!.1 (p + 1) - p < 32 then
        Sorting.sortArrayRange (fun a b => a.2 < b.2) lessSnd_asymm cur p (groupEnd cur cur[p]!.1 (p + 1)) hq0
      else Radix.radixSortArrayRange32 (fun a => a.2) cur p (groupEnd cur cur[p]!.1 (p + 1)))
      (offs.set! cur[p]!.1.toNat (p, groupEnd cur cur[p]!.1 (p + 1) - p)) := by
  have hge := groupEnd_ge cur cur[p]!.1 (p + 1)
  obtain ⟨g1, g2, g3⟩ := groupEnd_spec cur cur[p]!.1 (p + 1) (by rw [h.size]; omega)
  generalize hlit : cur[p]!.1 = lit at hge g1 g2 g3 hq0 ⊢
  generalize hq : groupEnd cur lit (p + 1) = q at hge g1 g2 g3 hq0 ⊢
  have hcs := h.size
  have hBp : B[p]!.1 = lit := by rw [← h.rest p (Nat.le_refl _), hlit]
  have hBg : ∀ m, p ≤ m → m < q → B[m]!.1 = lit := by
    intro m h1 h2
    by_cases e : m = p
    · subst e; exact hBp
    · rw [← h.rest m h1]; exact g2 m (by omega) h2
  obtain ⟨s1, s2, s3, s4⟩ := sortStep_spec cur p q hq0
  generalize (if q - p < 32 then Sorting.sortArrayRange (fun a b => a.2 < b.2) lessSnd_asymm cur p q hq0
      else Radix.radixSortArrayRange32 (fun a => a.2) cur p q) = S at s1 s2 s3 s4 ⊢
  have hlN : lit.toNat < N := by rw [← hBp]; exact hvB p hp
  have hos := h.osize
  -- the literals before `p` are smaller than `lit`
  have hbefore : ∀ m, m < p → (B[m]!.1).toNat < lit.toNat := by
    intro m hm
    have h1 := hsB m (p - 1) (by omega) (by omega)
    have h2 := hsB (p - 1) p (by omega) hp
    have h3 := h.bnd (by omega) hp
    rw [hBp] at h2 h3
    have : (B[p - 1]!.1).toNat ≠ lit.toNat := fun e => h3 (UInt32.toNat_inj.mp e)
    omega
  have hfst : ∀ j : Nat, S[j]!.1 = B[j]!.1 := by
    intro j
    by_cases hj : p ≤ j ∧ j < q
    · have hm := mem_extract_of S hj.1 hj.2 (by omega)
      obtain ⟨k, k1, k2, _, k4⟩ := of_mem_extract cur (s3.subset hm)
      rw [← k4, h.rest k k1, hBg k k1 k2, hBg j hj.1 hj.2]
    · rw [s2 j (by omega)]; exact h.fst j
  have hget : ∀ x : Nat, (offs.set! lit.toNat (p, q - p))[x]! = if x = lit.toNat then (p, q - p) else offs[x]! := by
    intro x
    split
    · rename_i e; subst e; rw [Array.getElem!_set!_self _ _ _ (by rw [hos]; exact hlN)]
    · rename_i e; rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]
  refine ⟨by rw [s1, hcs], hfst, ?_, fun j hj => ?_, by simp [hos], fun x hx m => ?_, fun x hx i j h1 h2 h3 => ?_,
    by omega, fun _ h2 => ?_⟩
  · exact (perm_of_slice cur S p q (by omega) s1 s2 s3).trans h.perm
  · rw [s2 j (Or.inr hj)]; exact h.rest j (by omega)
  · rw [hget x]
    split
    · rename_i e; subst e
      dsimp only
      constructor
      · rintro ⟨m1, m2⟩; exact ⟨by omega, by rw [hBg m m1 (by omega)]⟩
      · rintro ⟨m1, m2⟩
        refine ⟨?_, by omega⟩
        apply Classical.byContradiction; intro hc
        have := hbefore m (by omega)
        omega
    · rename_i e
      rw [h.grp x hx m]
      constructor
      · rintro ⟨m1, m2⟩; exact ⟨by omega, m2⟩
      · rintro ⟨m1, m2⟩
        refine ⟨?_, m2⟩
        apply Classical.byContradiction; intro hc
        rw [hBg m (by omega) m1] at m2
        exact e m2.symm
  · rw [hget x] at h1 h3
    by_cases e : x = lit.toNat
    · simp only [e, ↓reduceIte] at h1 h3
      exact s4 i j h1 h2 (by omega)
    · simp only [e, ↓reduceIte] at h1 h3
      have hj := ((h.grp x hx j).mp ⟨by omega, h3⟩).1
      rw [s2 i (Or.inl (by omega)), s2 j (Or.inl hj)]
      exact h.srt x hx i j h1 h2 h3
  · have hq1 : B[q - 1]!.1 = lit := hBg (q - 1) (by omega) (by omega)
    have hq2 : B[q]!.1 ≠ lit := by rw [← h.rest q (by omega)]; exact g3 (by omega)
    rw [hq1]; exact fun e => hq2 e.symm

theorem sortGroups_spec {B : Array (Lit × Lit)} {N : Nat}
    (hsB : ∀ i j, i ≤ j → j < B.size → (B[i]!.1).toNat ≤ (B[j]!.1).toNat)
    (hvB : ∀ j, j < B.size → (B[j]!.1).toNat < N) :
    ∀ (k p : Nat) (cur : Array (Lit × Lit)) (hn : B.size ≤ cur.size) (offs : Array (Nat × Nat)), B.size - p = k →
      SGI B N p cur offs → SGI B N B.size (sortGroups B.size cur hn p offs).1 (sortGroups B.size cur hn p offs).2 := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro p cur hn offs hk h
  rw [sortGroups]
  by_cases hp : p < B.size
  · simp only [hp, ↓reduceDIte]
    have hge := groupEnd_ge cur cur[p]!.1 (p + 1)
    exact ih _ (by omega) _ _ _ _ rfl (sgi_step hsB hvB h hp (groupEnd_le cur _ _ (by omega)))
  · simp only [hp, ↓reduceDIte]
    have : p = B.size := by have := h.bd; omega
    subst this; exact h

/-- `find_binary` finds exactly the saved binary clauses. -/
theorem findBinary_iff {B bins : Array (Lit × Lit)} {offs : Array (Nat × Nat)} {N : Nat}
    (hG : SGI B N B.size bins offs) (hvB : ∀ j, j < B.size → (B[j]!.1).toNat < N) (x y : Lit) :
    findBinary bins offs x y = true ↔ (if x > y then (y, x) else (x, y)) ∈ B.toList := by
  unfold findBinary
  generalize (if x > y then (y, x) else (x, y)) = pr
  obtain ⟨lit, other⟩ := pr
  dsimp only
  have hbs := hG.size
  have key : (lit, other) ∈ B.toList ↔ ∃ m, m < B.size ∧ (B[m]!.1).toNat = lit.toNat ∧ bins[m]!.2 = other := by
    rw [← hG.perm.mem_iff, mem_iff_get]
    constructor
    · rintro ⟨m, hm, e⟩
      refine ⟨m, by omega, by rw [← hG.fst m, e], by rw [e]⟩
    · rintro ⟨m, hm, e1, e2⟩
      refine ⟨m, by omega, ?_⟩
      have e3 : bins[m]!.1 = lit := by rw [hG.fst m]; exact UInt32.toNat_inj.mp e1
      rw [← e3, ← e2]
  rw [key]
  by_cases hl : lit.toNat < N
  · generalize ho : offs[lit.toNat]! = os
    obtain ⟨o, sz⟩ := os
    dsimp only
    have hg := hG.grp lit.toNat hl
    have hs := hG.srt lit.toNat hl
    rw [ho] at hg hs
    dsimp only at hg hs
    rw [binSearch_iff bins other _ o (o + sz) rfl hs]
    constructor
    · rintro ⟨m, h1, h2, h3⟩
      obtain ⟨a1, a2⟩ := (hg m).mp ⟨h1, h2⟩
      exact ⟨m, a1, a2, h3⟩
    · rintro ⟨m, h1, h2, h3⟩
      obtain ⟨a1, a2⟩ := (hg m).mpr ⟨h1, h2⟩
      exact ⟨m, a1, a2, h3⟩
  · have ho : offs[lit.toNat]! = (0, 0) := by
      rw [getElem!_neg offs lit.toNat (by rw [hG.osize]; exact hl)]; rfl
    rw [ho]
    dsimp only
    rw [binSearch]
    simp only [Nat.lt_irrefl, ↓reduceDIte, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro m hm e
    have := hvB m hm
    omega

/-! ### The clause loop of `extract_binaries` -/

/-- The solver during `extract_binaries` relative to the solver `v` before: only the flags (but
  not the active, fixed and eliminated ones) and the statistics change. -/
structure LS (v s : Solver) : Prop where
  st : strip s = strip v
  act : actF s.flags = actF v.flags
  fx : fxS s.flags = fxS v.flags

theorem LS.refl (v : Solver) : LS v v := ⟨rfl, rfl, rfl⟩

section LSf
variable {v s : Solver}
theorem LS.arena (h : LS v s) : s.arena = v.arena := by
  have := congrArg Solver.arena h.st; exact this
theorem LS.asg (h : LS v s) : s.asg = v.asg := by
  have := congrArg Solver.asg h.st; exact this
theorem LS.value (h : LS v s) (l : Lit) : s.value l = v.value l := by unfold Solver.value; rw [h.asg]
theorem LS.watching (h : LS v s) : s.watching = v.watching := by
  have := congrArg Solver.watching h.st; exact this
theorem LS.inconsistent (h : LS v s) : s.inconsistent = v.inconsistent := by
  have := congrArg Solver.inconsistent h.st; exact this
theorem LS.watches (h : LS v s) : s.watches = v.watches := by
  have := congrArg Solver.watches h.st; exact this
theorem LS.options (h : LS v s) : s.options = v.options := by
  have := congrArg Solver.options h.st; exact this
theorem LS.vars (h : LS v s) : s.vars = v.vars := by
  have := congrArg Solver.vars h.st; exact this
theorem LS.marks (h : LS v s) : s.marks = v.marks := by
  have := congrArg Solver.marks h.st; exact this
theorem LS.analyzed (h : LS v s) : s.analyzed = v.analyzed := by
  have := congrArg Solver.analyzed h.st; exact this

theorem strip_newUnwatched (s : Solver) (a b : Lit) : strip (s.newUnwatchedBinaryClause a b) = strip s := by
  unfold newUnwatchedBinaryClause newBinaryClauseAux
  simp only [Bool.false_eq_true, ↓reduceIte]
  have e1 : strip (s.markAddedLiteral a) = strip s := rfl
  have e2 : strip ((s.markAddedLiteral a).markAddedLiteral b) = strip (s.markAddedLiteral a) := rfl
  exact (show strip (((s.markAddedLiteral a).markAddedLiteral b).incClause false false true) =
    strip ((s.markAddedLiteral a).markAddedLiteral b) from rfl).trans (e2.trans e1)

theorem LS.newUnwatched (h : LS v s) (a b : Lit) : LS v (s.newUnwatchedBinaryClause a b) :=
  ⟨(strip_newUnwatched s a b).trans h.st,
    (actF_newBinaryClauseAux s false false a b).trans h.act, (fxS_newBinaryClauseAux s false false a b).trans h.fx⟩

theorem LS.deleteBinary (h : LS v s) (a b : Lit) : LS v (s.deleteBinary a b) :=
  ⟨(strip_deleteBinary s a b).trans h.st, (actF_deleteBinary s a b).trans h.act,
    (fxS_deleteBinary s a b).trans h.fx⟩
end LSf

/-- The shape of a candidate of the clause loop. -/
theorem ebCand_some {bins : Array (Lit × Lit)} {offs : Array (Nat × Nat)} {s : Solver} {d : Ref} {l k : Lit}
    (he : ebCand bins offs s d = some (l, k)) :
    s.arena.redundant d = false ∧ s.arena.size d = 3 ∧
    s.value (s.arena.lit d 0) = 0 ∧ s.value (s.arena.lit d 1) = 0 ∧ s.value (s.arena.lit d 2) = 0 ∧
    ((l = s.arena.lit d 1 ∧ k = s.arena.lit d 2 ∧ (findBinary bins offs (NOT (s.arena.lit d 0)) l = true ∨
        findBinary bins offs (NOT (s.arena.lit d 0)) k = true)) ∨
      (l = s.arena.lit d 0 ∧ k = s.arena.lit d 2 ∧ (findBinary bins offs (NOT (s.arena.lit d 1)) l = true ∨
        findBinary bins offs (NOT (s.arena.lit d 1)) k = true)) ∨
      (l = s.arena.lit d 0 ∧ k = s.arena.lit d 1 ∧ (findBinary bins offs (NOT (s.arena.lit d 2)) l = true ∨
        findBinary bins offs (NOT (s.arena.lit d 2)) k = true))) := by
  unfold ebCand at he
  dsimp only at he
  split at he
  · cases he
  rename_i hr
  split at he
  · cases he
  rename_i hsz
  split at he
  · cases he
  rename_i hv
  have hr' : s.arena.redundant d = false := by simpa using hr
  have hsz' : s.arena.size d = 3 := by simpa using hsz
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hv
  obtain ⟨⟨v0, v1⟩, v2⟩ := hv
  refine ⟨hr', hsz', v0, v1, v2, ?_⟩
  split at he
  · rename_i h1
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inl ⟨rfl, rfl, by simpa using h1⟩
  split at he
  · rename_i _ h1
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inr (Or.inl ⟨rfl, rfl, by simpa using h1⟩)
  split at he
  · rename_i _ _ h1
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inr (Or.inr ⟨rfl, rfl, by simpa using h1⟩)
  · cases he

/-- A found binary clause is implied. -/
theorem fb_imp {u : Solver} {B bins : Array (Lit × Lit)} {offs : Array (Nat × Nat)} {N : Nat}
    (hG : SGI B N B.size bins offs) (hvB : ∀ j, j < B.size → (B[j]!.1).toNat < N)
    (hB : ∀ p ∈ B.toList, BinE Φ u p) {x y : Lit} (hf : findBinary bins offs x y = true) :
    Implied Φ [x, y] := by
  have hm := (findBinary_iff hG hvB x y).mp hf
  have hi := (hB _ hm).imp
  refine hi.perm (fun z hz => ?_)
  split at hz <;> simp at hz <;> rcases hz with rfl | rfl <;> simp

/-- The strengthened binary clause of a live irredundant ternary clause `{a, l, k}` with the
  implied binary clause `NOT a ∨ l` or `NOT a ∨ k`. -/
theorem cand_gen {u : Solver} (hS : SearchInv Φ u) {d : Ref} (hlive : u.LiveRef d) {a l k : Lit}
    (hCsub : ∀ z ∈ u.clauseL d, z = a ∨ z = l ∨ z = k) (hl : l ∈ u.clauseL d) (hk : k ∈ u.clauseL d)
    (hlk : l ≠ k) (h0l : u.value l = 0) (h0k : u.value k = 0)
    (h2 : Implied Φ [NOT a, l] ∨ Implied Φ [NOT a, k]) :
    l ≠ NOT k ∧ BinE Φ u (if l < k then (l, k) else (k, l)) := by
  have hdb : u.InDB (u.clauseL d) := Or.inl ⟨d, hlive, rfl⟩
  have hC : Implied Φ (u.clauseL d) := hS.inv.db _ hdb
  have hval := (hS.inv.ws.live d hlive).2.2.2.2.2.2
  have hnt := hS.x.taut d hlive
  have hlk' : Implied Φ [l, k] := by
    intro β hβ
    obtain ⟨z, hz, hzv⟩ := hC β hβ
    rcases hCsub z hz with rfl | rfl | rfl
    · rcases h2 with h2 | h2
      · obtain ⟨w, hw, hwv⟩ := h2 β hβ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · rw [litVal_NOT, hzv] at hwv; simp at hwv
        · exact ⟨w, by simp, hwv⟩
      · obtain ⟨w, hw, hwv⟩ := h2 β hβ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · rw [litVal_NOT, hzv] at hwv; simp at hwv
        · exact ⟨w, by simp, hwv⟩
    · exact ⟨z, by simp, hzv⟩
    · exact ⟨z, by simp, hzv⟩
  have hn1 : k ≠ NOT l := fun e => hnt l hl (e ▸ hk)
  have hn2 : l ≠ NOT k := fun e => hnt k hk (e ▸ hl)
  have e1 := litE_of_db hS hdb hl (hval l hl) h0l
  have e2 := litE_of_db hS hdb hk (hval k hk) h0k
  have hne : l.toNat ≠ k.toNat := fun e => hlk (UInt32.toNat_inj.mp e)
  refine ⟨hn2, ?_⟩
  split
  · rename_i hlt
    exact ⟨hlk'.perm (fun z hz => by simpa using hz), e1, e2, hlt, hn1⟩
  · rename_i hlt
    rw [UInt32.lt_iff_toNat_lt] at hlt
    refine ⟨hlk'.perm (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp), e2, e1,
      by show k < l; rw [UInt32.lt_iff_toNat_lt]; omega, hn2⟩

/-- A candidate of a live clause of the clause loop: two distinct, non-complementary, unassigned
  literals that form an implied binary clause. -/
theorem cand_spec {u v s : Solver} {c : Closure} (h : EI Φ u c v) (hs : LS v s)
    {B bins : Array (Lit × Lit)} {offs : Array (Nat × Nat)} {N : Nat}
    (hG : SGI B N B.size bins offs) (hvB : ∀ j, j < B.size → (B[j]!.1).toNat < N)
    (hB : ∀ p ∈ B.toList, BinE Φ u p)
    {d : Ref} (hd : d ∈ (v.arena.clauseRefsFrom 0).toList) (hg : v.arena.garbage d = false)
    {l k : Lit} (he : ebCand bins offs s d = some (l, k)) :
    l ≠ k ∧ l ≠ NOT k ∧ s.value l = 0 ∧ s.value k = 0 ∧ BinE Φ u (if l < k then (l, k) else (k, l)) := by
  have hS := h.root.inv
  have hl := hS.inv.layout
  have hch := h.fr.gset.chain hl
  have hdu : d ∈ u.arena.chain 0 u.arena.sizeWards := by rw [← hch]; exact Arena.mem_clauseRefsFrom hd
  have hgu : u.arena.garbage d = false := by
    cases e : u.arena.garbage d
    · rfl
    · have := (h.fr.gset.flags hdu).2.2 e; rw [hg] at this; cases this
  have hlive : u.LiveRef d := ⟨hdu, hgu⟩
  obtain ⟨-, hsz, v0, v1, v2, hc⟩ := ebCand_some he
  rw [hs.arena] at hsz v0 v1 v2 hc
  have hval : ∀ x, u.value x = s.value x := fun x => ((hs.value x).trans (stripE_value h.fr.st x)).symm
  obtain ⟨-, -, gl⟩ := h.fr.gset.size hl hdu
  have hC : u.clauseL d = [v.arena.lit d 0, v.arena.lit d 1, v.arena.lit d 2] := by
    show u.arena.litsL d = _
    rw [← gl]; unfold Arena.litsL; rw [hsz]; rfl
  have hnd := (hS.inv.ws.live d hlive).2.1
  rw [hC] at hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨ab, ac⟩, bc, -⟩ := hnd
  have hsub : ∀ z ∈ u.clauseL d, z = v.arena.lit d 0 ∨ z = v.arena.lit d 1 ∨ z = v.arena.lit d 2 := by
    intro z hz; rw [hC] at hz; simpa using hz
  have m0 : v.arena.lit d 0 ∈ u.clauseL d := by rw [hC]; simp
  have m1 : v.arena.lit d 1 ∈ u.clauseL d := by rw [hC]; simp
  have m2 : v.arena.lit d 2 ∈ u.clauseL d := by rw [hC]; simp
  rcases hc with ⟨rfl, rfl, hf⟩ | ⟨rfl, rfl, hf⟩ | ⟨rfl, rfl, hf⟩
  · obtain ⟨x1, x2⟩ := cand_gen hS hlive (a := v.arena.lit d 0) (fun z hz => by
      rcases hsub z hz with e | e | e <;> simp [e]) m1 m2 bc (by rw [hval]; exact v1) (by rw [hval]; exact v2)
      (hf.imp (fb_imp hG hvB hB) (fb_imp hG hvB hB))
    exact ⟨bc, x1, v1, v2, x2⟩
  · obtain ⟨x1, x2⟩ := cand_gen hS hlive (a := v.arena.lit d 1) (fun z hz => by
      rcases hsub z hz with e | e | e <;> simp [e]) m0 m2 ac (by rw [hval]; exact v0) (by rw [hval]; exact v2)
      (hf.imp (fb_imp hG hvB hB) (fb_imp hG hvB hB))
    exact ⟨ac, x1, v0, v2, x2⟩
  · obtain ⟨x1, x2⟩ := cand_gen hS hlive (a := v.arena.lit d 2) (fun z hz => by
      rcases hsub z hz with e | e | e <;> simp [e]) m0 m1 ab (by rw [hval]; exact v0) (by rw [hval]; exact v1)
      (hf.imp (fb_imp hG hvB hB) (fb_imp hG hvB hB))
    exact ⟨ab, x1, v0, v1, x2⟩

theorem abcUnit_invalid {s : Solver} {l k : Lit} (hlk : l ≠ k) (h0l : s.value l = 0) (h0k : s.value k = 0) :
    abcUnit s l k = INVALID_LIT := by
  unfold abcUnit
  simp [h0l, h0k, hlk, vFalse]

/-- The certificate of `add_binary_clause` for two distinct unassigned literals: no unit. -/
theorem abcPre_of {s : Solver} {l k : Lit} (hlk : l ≠ k) (h0l : s.value l = 0) (h0k : s.value k = 0) :
    AbcPre s l k := by
  intro _ _ _ _ h5
  rw [abcUnit_invalid hlk h0l h0k] at h5; simp at h5

/-- `add_binary_clause` in dense mode for two distinct, non-complementary, unassigned literals
  pushes the ordered pair. -/
theorem addBinaryClause_push {c : Closure} {s : Solver} {l k : Lit} (hab : AbcPre s l k)
    (hi : s.inconsistent = false) (hw : s.watching = false) (hlk : l ≠ k) (hn : l ≠ NOT k)
    (h0l : s.value l = 0) (h0k : s.value k = 0) :
    c.addBinaryClause s l k hab =
      ({ c with binaries := c.binaries.push (if l < k then (l, k) else (k, l)) }, s.newUnwatchedBinaryClause l k) := by
  have hu := abcUnit_invalid hlk h0l h0k
  unfold addBinaryClause
  split
  · rename_i h1; rw [hi] at h1; cases h1
  split
  · rename_i h2; exact absurd (beq_iff_eq.mp h2) hn
  dsimp only
  split
  · rename_i h3; rw [h0l] at h3; cases h3
  split
  · rename_i h4; rw [h0k] at h4; cases h4
  split
  · rename_i h5; rw [hu] at h5; simp at h5
  rw [hw]; rfl

/-- One live candidate of the clause loop (the non-garbage case of the certificate `EbPre`): the
  certificate of `add_binary_clause`, and the solver after adding the binary clause. -/
theorem ebStep_cert {u v s : Solver} {c c' : Closure} (h : EI Φ u c v) (hs : LS v s)
    {B bins : Array (Lit × Lit)} {offs : Array (Nat × Nat)} {N : Nat}
    (hG : SGI B N B.size bins offs) (hvB : ∀ j, j < B.size → (B[j]!.1).toNat < N)
    (hB : ∀ p ∈ B.toList, BinE Φ u p)
    {d : Ref} (hd : d ∈ (v.arena.clauseRefsFrom 0).toList) (hg : ¬ s.arena.garbage d = true)
    {l k : Lit} (he : ebCand bins offs s d = some (l, k)) (hw : v.watching = false) :
    AbcPre s l k ∧ ∀ hab, LS v (c'.addBinaryClause s l k hab).2 := by
  have hg' : v.arena.garbage d = false := by rw [← hs.arena]; simpa using hg
  obtain ⟨hlk, hn, h0l, h0k, -⟩ := cand_spec h hs hG hvB hB hd hg' he
  refine ⟨abcPre_of hlk h0l h0k, fun hab => ?_⟩
  have hi : s.inconsistent = false := by rw [hs.inconsistent, stripE_inconsistent h.fr.st]; exact h.root.inc
  rw [addBinaryClause_push hab hi (by rw [hs.watching]; exact hw) hlk hn h0l h0k]
  exact hs.newUnwatched l k

/-- The state of the clause loop: the pushed pairs `L` follow the sorted saved ones, are implied and
  are not saved ones. -/
def ELI (Φ : (Nat → Bool) → Prop) (u v : Solver) (B : Array (Lit × Lit)) (cIn : Closure)
    (r : Closure × Solver × Nat) : Prop :=
  LS v r.2.1 ∧ ∃ L : List (Lit × Lit), r.1 = { cIn with binaries := cIn.binaries ++ L.toArray } ∧
    L.length = r.2.2 ∧ ∀ p ∈ L, BinE Φ u p ∧ p ∉ B.toList

theorem ord_eq {l k : Lit} (hlk : l ≠ k) : (if l < k then (l, k) else (k, l)) = (if l > k then (k, l) else (l, k)) := by
  have hne : l.toNat ≠ k.toNat := fun e => hlk (UInt32.toNat_inj.mp e)
  by_cases h1 : l < k
  · have h2 : ¬ l > k := by rw [GT.gt, UInt32.lt_iff_toNat_lt]; rw [UInt32.lt_iff_toNat_lt] at h1; omega
    simp only [h1, h2, ↓reduceIte]
  · have h2 : l > k := by rw [GT.gt, UInt32.lt_iff_toNat_lt]; rw [UInt32.lt_iff_toNat_lt] at h1; omega
    simp only [h1, h2, ↓reduceIte]

/-- The clause loop of `extract_binaries`: every strengthened clause pushes one new implied pair. -/
theorem ebLoop_spec {u v : Solver} {c0 : Closure} (h : EI Φ u c0 v) (hw : v.watching = false)
    {B bins : Array (Lit × Lit)} {offs : Array (Nat × Nat)} {N : Nat}
    (hG : SGI B N B.size bins offs) (hvB : ∀ j, j < B.size → (B[j]!.1).toNat < N)
    (hB : ∀ p ∈ B.toList, BinE Φ u p) (last : Ref) (cIn : Closure) :
    ∀ (ds : List Ref) (c : Closure) (s : Solver) (n : Nat) (hp : EbPre bins offs last ds c s),
      (∀ d ∈ ds, d ∈ (v.arena.clauseRefsFrom 0).toList) → ELI Φ u v B cIn (c, s, n) →
      ELI Φ u v B cIn (ebLoop bins offs last ds c s n hp) := by
  intro ds
  induction ds with
  | nil => intro c s n hp _ hI; unfold ebLoop; exact hI
  | cons d ds ih =>
    intro c s n hp hds hI
    have hds' : ∀ x ∈ ds, x ∈ (v.arena.clauseRefsFrom 0).toList := fun x hx => hds x (List.mem_cons_of_mem _ hx)
    have hd := hds d List.mem_cons_self
    unfold ebLoop
    split
    · exact ih _ _ _ _ hds' hI
    split
    · exact hI
    split
    · exact ih _ _ _ _ hds' hI
    rename_i hg _ l k hl
    split
    · rename_i hf
      apply ih _ _ _ _ hds'
      obtain ⟨hs, L, hc, hL, hLp⟩ := hI
      dsimp only at hs hc hL
      have hg' : v.arena.garbage d = false := by rw [← hs.arena]; simpa using hg
      obtain ⟨hlk, hn, h0l, h0k, hbe⟩ := cand_spec h hs hG hvB hB hd hg' hl
      have hi : s.inconsistent = false := by rw [hs.inconsistent, stripE_inconsistent h.fr.st]; exact h.root.inc
      rw [addBinaryClause_push _ hi (by rw [hs.watching]; exact hw) hlk hn h0l h0k]
      refine ⟨hs.newUnwatched l k, L ++ [if l < k then (l, k) else (k, l)], ?_, by simp [hL], fun p hp => ?_⟩
      · subst hc
        show ({ cIn with binaries := (cIn.binaries ++ L.toArray).push (if l < k then (l, k) else (k, l)) } : Closure) = _
        congr 1
        simp
      · rcases List.mem_append.mp hp with hp | hp
        · exact hLp p hp
        · simp only [List.mem_singleton] at hp
          subst hp
          refine ⟨hbe, fun hm => ?_⟩
          rw [ord_eq hlk, ← findBinary_iff hG hvB] at hm
          rw [hm] at hf; cases hf
    · exact ih _ _ _ _ hds' hI

/-! ### Deduplication of the pushed pairs -/

theorem rk_toNat (p : Lit × Lit) : (rankLitpair p).toNat = p.1.toNat * 2 ^ 32 + p.2.toNat := by
  unfold rankLitpair
  have h1 := UInt32.toNat_lt p.1
  have h2 := UInt32.toNat_lt p.2
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  have e : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [e, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : p.1.toNat * 2 ^ 32 < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by omega)

/-- The rank of a pair as a number. -/
abbrev rkN (p : Lit × Lit) : Nat := (rankLitpair p).toNat

theorem rkN_inj {p q : Lit × Lit} (h : rkN p = rkN q) : p = q := by
  unfold rkN at h
  rw [rk_toNat, rk_toNat] at h
  have h1 := UInt32.toNat_lt p.2
  have h2 := UInt32.toNat_lt q.2
  have e1 : p.1.toNat = q.1.toNat := by omega
  have e2 : p.2.toNat = q.2.toNat := by omega
  exact Prod.ext (UInt32.toNat_inj.mp e1) (UInt32.toNat_inj.mp e2)

/-- The deduplication loop of `extract_binaries` keeps the saved pairs and a duplicate-free
  subset of the sorted pushed pairs; the solver only deletes binary clauses. -/
theorem dedupLoop_spec (all : Array (Lit × Lit)) (before : Nat) (bins : Array (Lit × Lit)) (v : Solver)
    (hsort : ∀ i j, before ≤ i → i ≤ j → j < all.size → rkN all[i]! ≤ rkN all[j]!) :
    ∀ (k p : Nat) (K : List (Lit × Lit)) (prev : Lit × Lit) (s : Solver), all.size - p = k → before ≤ p →
      LS v s → (∀ x ∈ K, x ∈ (all.extract before all.size).toList) → K.Pairwise (fun x y => rkN x < rkN y) →
      (p = before → K = []) →
      (before < p → (∃ j, before ≤ j ∧ j < p ∧ all[j]! = prev) ∧ ∀ x ∈ K, rkN x ≤ rkN prev) →
      LS v (dedupLoop all before p (bins ++ K.toArray) prev s).2 ∧
        ∃ K' : List (Lit × Lit), (dedupLoop all before p (bins ++ K.toArray) prev s).1 = bins ++ K'.toArray ∧
          (∀ x ∈ K', x ∈ (all.extract before all.size).toList) ∧ K'.Nodup := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro p K prev s hk hbp hs hK hpw h0 hprev
  rw [dedupLoop]
  by_cases hp : p < all.size
  · simp only [hp, ↓reduceIte]
    split
    · rename_i hc
      have hpush : (bins ++ K.toArray).push all[p]! = bins ++ (K ++ [all[p]!]).toArray := by simp
      rw [hpush]
      have hlt : ∀ x ∈ K, rkN x < rkN all[p]! := by
        intro x hx
        by_cases e : p = before
        · rw [h0 e] at hx; simp at hx
        · obtain ⟨⟨j, j1, j2, j3⟩, hle⟩ := hprev (by omega)
          have hne : all[p]! ≠ prev := by
            intro hq
            rw [hq] at hc
            simp [e] at hc
          have h1 := hsort j p j1 (by omega) hp
          rw [j3] at h1
          have h2 : rkN prev ≠ rkN all[p]! := fun q => hne (rkN_inj q).symm
          have := hle x hx
          omega
      refine ih _ (by omega) (p + 1) _ all[p]! s rfl (by omega) hs (fun x hx => ?_) ?_ (fun e => by omega)
        (fun _ => ⟨⟨p, hbp, by omega, rfl⟩, fun x hx => ?_⟩)
      · rcases List.mem_append.mp hx with hx | hx
        · exact hK x hx
        · simp only [List.mem_singleton] at hx; subst hx; exact mem_extract_of all hbp hp (Nat.le_refl _)
      · refine List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy; exact hlt x hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact Nat.le_of_lt (hlt x hx)
        · simp only [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _
    · rename_i hc
      have e : p ≠ before := by intro e; subst e; simp at hc
      refine ih _ (by omega) (p + 1) K prev _ rfl (by omega) (hs.deleteBinary _ _) hK hpw (fun e' => by omega)
        (fun _ => ?_)
      obtain ⟨⟨j, j1, j2, j3⟩, hle⟩ := hprev (by omega)
      exact ⟨⟨j, j1, by omega, j3⟩, hle⟩
  · simp only [hp, ↓reduceIte]
    exact ⟨hs, K, rfl, hK, hpw.imp (fun h => by intro e; rw [e] at h; omega)⟩

/-! ### `extract_binaries` -/

/-- `EI` after replacing the saved binary clauses by a superset of implied pairs and changing the
  solver only in flags and statistics. -/
theorem EI.of_bins {u v w : Solver} {c : Closure} (h : EI Φ u c v) (K : Array (Lit × Lit))
    (hsub : ∀ p ∈ c.binaries.toList, p ∈ K.toList) (hK : ∀ p ∈ K.toList, BinE Φ u p) (hs : LS v w) :
    EI Φ u { c with binaries := K } w := by
  have hst : stripE w = stripE v := stripE_of_strip hs.st
  refine ⟨⟨h.root, h.fr.of_strip hst hs.arena hs.act hs.fx, ⟨h.ci.rsize, h.ci.repr, h.ci.tab, h.ci.gates⟩, hK,
    fun a b h1 h2 h3 h4 => hsub _ (h.bcomp a b h1 h2 h3 h4), h.lits, h.shape, fun i hi hne => ?_, h.rneg, h.itec,
    h.occ, h.xnd, by rw [hs.watches]; exact h.wsz, fun l hl => by rw [hs.watches]; exact h.whigh l hl, h.occb,
    h.sch, h.hd, h.sched, by rw [hs.watching]; exact h.watching, h.schd⟩,
    MarksClean.congr hs.marks hs.vars h.marks, by rw [hs.analyzed]; exact h.ana,
    fun l hl => by rw [hs.watches]; exact h.wlow l hl, by rw [hs.marks]; exact h.msz⟩
  obtain ⟨a1, a2, a3, a4⟩ := h.links i hi hne
  exact ⟨a1, a2, hsub _ a3, hsub _ a4⟩

theorem sorted_get {B : Array (Lit × Lit)} (hs : Sorted1 B.toList) :
    ∀ i j, i ≤ j → j < B.size → (B[i]!.1).toNat ≤ (B[j]!.1).toNat := by
  intro i j hij hj
  rw [getElem!_pos B i (by omega), getElem!_pos B j hj]
  by_cases e : i = j
  · subst e; exact Nat.le_refl _
  · have := List.pairwise_iff_getElem.mp hs i j (by simp; omega) (by simpa using hj) (by omega)
    simpa using this

theorem extract_zero_eq {α : Type} [Inhabited α] (a b : Array α) (n : Nat) (hn : n ≤ a.size) (hb : b.size = n)
    (hf : ∀ j, j < n → a[j]! = b[j]!) : a.extract 0 n = b := by
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    rw [Array.getElem_extract]
    have := hf i (by omega)
    rw [getElem!_pos a i (by simp at h1; omega), getElem!_pos b i h2] at this
    simpa using this

theorem extract_append_eq {α : Type} (a : Array α) (L : List α) :
    ((a ++ L.toArray).extract a.size (a.size + L.length)).toList = L := by
  rw [Array.toList_extract, List.extract_eq_take_drop, Array.toList_append]
  simp

/-- The result of `extract_binaries`: the saved pairs are kept and new implied pairs are added
  without duplicates; the solver changes only in flags and statistics. -/
theorem extractBinaries_post {u v : Solver} {c : Closure} (h : EI Φ u c v) (hw : v.watching = false)
    (hnd : c.binaries.toList.Nodup) (hs : Sorted1 c.binaries.toList) (hb : c.ExtractBinPre v) :
    LS v (c.extractBinaries v hb).2 ∧ ∃ K : Array (Lit × Lit), (c.extractBinaries v hb).1 = { c with binaries := K } ∧
      (∀ p ∈ c.binaries.toList, p ∈ K.toList) ∧ (∀ p ∈ K.toList, BinE Φ u p) ∧ K.toList.Nodup := by
  unfold extractBinaries
  split
  · exact ⟨LS.refl v, c.binaries, rfl, fun p hp => hp, h.bins, hnd⟩
  rename_i hb0
  dsimp only
  have hB := h.bins
  have hvB : ∀ j, j < c.binaries.size → (c.binaries[j]!.1).toNat < 2 * v.vars.toNat := by
    intro j hj
    have hm : c.binaries[j]! ∈ c.binaries.toList := (mem_iff_get _ _).mpr ⟨j, hj, rfl⟩
    rw [stripE_vars h.fr.st]; exact validLit_lt (hB _ hm).l1.valid
  have hG := sortGroups_spec (sorted_get hs) hvB _ 0 c.binaries (Nat.le_refl _) (Array.replicate (2 * v.vars.toNat) (0, 0)) rfl
    (sgi_init _ _)
  have hE := ebLoop_spec h hw hG hvB hB v.lastIrredundant
    { c with binaries := (sortGroups c.binaries.size c.binaries (Nat.le_refl _) 0 (Array.replicate (2 * v.vars.toNat) (0, 0))).1 }
    (v.arena.clauseRefsFrom 0).toList _ v 0 (hb hb0) (fun d hd => hd)
    ⟨LS.refl v, [], by simp, rfl, by simp⟩
  generalize ebLoop _ _ _ _ _ _ _ _ = r at hE ⊢
  obtain ⟨r1, r2, n⟩ := r
  obtain ⟨hs2, L, hr1, hn, hLp⟩ := hE
  dsimp only at hs2 hr1 hn
  subst hr1 hn
  generalize sortGroups c.binaries.size c.binaries (Nat.le_refl _) 0 (Array.replicate (2 * v.vars.toNat) (0, 0)) = g at hG ⊢
  obtain ⟨bins, offs⟩ := g
  dsimp only at hG ⊢
  have hsz : (bins ++ L.toArray).size = bins.size + L.length := by simp
  have a1 : (Radix.radixSortArrayRange64 rankLitpair (bins ++ L.toArray) bins.size (bins.size + L.length)).size =
      bins.size + L.length := by rw [← hsz]; exact Radix.radixSortCore_size _ _ _ _ _
  have a2 : ∀ j, j < bins.size →
      (Radix.radixSortArrayRange64 rankLitpair (bins ++ L.toArray) bins.size (bins.size + L.length))[j]! = bins[j]! := by
    intro j hj
    unfold Radix.radixSortArrayRange64
    rw [Radix.radixSortCore_frame _ _ _ _ _ (by rw [hsz]; exact Nat.le_refl _) j (Or.inl hj)]
    rw [getElem!_pos _ j (by rw [hsz]; omega), getElem!_pos _ j hj, Array.getElem_append_left]
  have a3 : ((Radix.radixSortArrayRange64 rankLitpair (bins ++ L.toArray) bins.size (bins.size + L.length)).extract
      bins.size (bins.size + L.length)).toList.Perm L := by
    have := Radix.radixSortCore_slice_perm 64 rankLitpair (bins ++ L.toArray) bins.size (bins.size + L.length)
      (by rw [hsz]; exact Nat.le_refl _)
    rw [extract_append_eq] at this
    exact this
  have a4 : ∀ i j, bins.size ≤ i → i ≤ j → j < bins.size + L.length →
      rkN (Radix.radixSortArrayRange64 rankLitpair (bins ++ L.toArray) bins.size (bins.size + L.length))[i]! ≤
      rkN (Radix.radixSortArrayRange64 rankLitpair (bins ++ L.toArray) bins.size (bins.size + L.length))[j]! :=
    fun i j h1 h2 h3 => Radix.radixSortCore_sorted 64 (Or.inr rfl) rankLitpair (fun e => absurd e (by decide))
      (bins ++ L.toArray) bins.size (bins.size + L.length) (by rw [hsz]; exact Nat.le_refl _) i j h1 h2 h3
  generalize Radix.radixSortArrayRange64 rankLitpair (bins ++ L.toArray) bins.size (bins.size + L.length) = all
    at a1 a2 a3 a4 ⊢
  have hext : all.extract 0 bins.size = bins ++ ([] : List (Lit × Lit)).toArray := by
    rw [extract_zero_eq all bins bins.size (by omega) rfl a2]; simp
  rw [hext]
  have hD := dedupLoop_spec all bins.size bins v (fun i j h1 h2 h3 => a4 i j h1 h2 (by omega)) _ bins.size []
    (INVALID_LIT, INVALID_LIT) r2 rfl (Nat.le_refl _) hs2 (by simp) List.Pairwise.nil (fun _ => rfl)
    (fun e => absurd e (Nat.lt_irrefl _))
  generalize dedupLoop all bins.size bins.size (bins ++ ([] : List (Lit × Lit)).toArray) (INVALID_LIT, INVALID_LIT) r2
    = D at hD ⊢
  obtain ⟨kept, s3⟩ := D
  obtain ⟨hs3, K', hk, hK'1, hK'2⟩ := hD
  dsimp only at hs3 hk hK'1 ⊢
  subst hk
  have hmL : ∀ p ∈ K', p ∈ L := by
    intro p hp
    have := hK'1 p hp
    rw [a1] at this
    exact a3.mem_iff.mp this
  refine ⟨hs3, bins ++ K'.toArray, rfl, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · rw [Array.toList_append]; exact List.mem_append_left _ (hG.perm.mem_iff.mpr hp)
  · rw [Array.toList_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hB p (hG.perm.mem_iff.mp hp)
    · exact (hLp p (hmL p (by simpa using hp))).1
  · rw [Array.toList_append]
    refine List.nodup_append.mpr ⟨hG.perm.nodup_iff.mpr hnd, by simpa using hK'2, fun a ha b hb' hab => ?_⟩
    subst hab
    exact (hLp a (hmL a (by simpa using hb'))).2 (hG.perm.mem_iff.mp ha)


/-- The certificate of the clause loop of `extract_binaries`, from the step `ebStep_cert`. -/
theorem ebPre_of {u v : Solver} {c0 : Closure} (h : EI Φ u c0 v) (hw : v.watching = false)
    {B bins : Array (Lit × Lit)} {offs : Array (Nat × Nat)} {N : Nat}
    (hG : SGI B N B.size bins offs) (hvB : ∀ j, j < B.size → (B[j]!.1).toNat < N)
    (hB : ∀ p ∈ B.toList, BinE Φ u p) (last : Ref) :
    ∀ (ds : List Ref) (c : Closure) (s : Solver), (∀ d ∈ ds, d ∈ (v.arena.clauseRefsFrom 0).toList) → LS v s →
      EbPre bins offs last ds c s := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _; trivial
  | cons d ds ih =>
    intro c s hds hs
    have hds' : ∀ x ∈ ds, x ∈ (v.arena.clauseRefsFrom 0).toList := fun x hx => hds x (List.mem_cons_of_mem _ hx)
    refine ⟨ih c s hds' hs, ?_⟩
    exact fun hg l k he hf => ⟨(ebStep_cert (c' := c) h hs hG hvB hB (hds d List.mem_cons_self) hg he hw).1,
      fun hab => ih _ _ hds' ((ebStep_cert (c' := c) h hs hG hvB hB (hds d List.mem_cons_self) hg he hw).2 hab)⟩

end EnterAux

/-- `extract_binaries`. -/
theorem extractBinaries_spec {u v : Solver} {c : Closure} (h : EI Φ u c v)
    (hnd : c.binaries.toList.Nodup) (hs : c.binaries.toList.Pairwise (fun p q => p.1.toNat ≤ q.1.toNat)) :
    c.ExtractBinPre v ∧ ∀ hb, EI Φ u (c.extractBinaries v hb).1 (c.extractBinaries v hb).2 ∧
      (c.extractBinaries v hb).1.binaries.toList.Nodup := by
  have hw : v.watching = false := h.watching
  refine ⟨fun hb0 => ?_, fun hb => ?_⟩
  · have hvB : ∀ j, j < c.binaries.size → (c.binaries[j]!.1).toNat < 2 * v.vars.toNat := by
      intro j hj
      have hm : c.binaries[j]! ∈ c.binaries.toList := (mem_iff_get _ _).mpr ⟨j, hj, rfl⟩
      rw [stripE_vars h.fr.st]; exact validLit_lt (h.bins _ hm).l1.valid
    have hG := sortGroups_spec (sorted_get hs) hvB _ 0 c.binaries (Nat.le_refl _) (Array.replicate (2 * v.vars.toNat) (0, 0)) rfl
      (sgi_init _ _)
    exact ebPre_of h hw hG hvB h.bins _ _ _ _ (fun d hd => hd) (LS.refl v)
  · obtain ⟨hL, K, hK, hsub, hKb, hKn⟩ := extractBinaries_post h hw hnd hs hb
    rw [hK]
    exact ⟨EI.of_bins h K hsub hKb hL, hKn⟩

end Closure
end LeanKissat
