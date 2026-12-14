import LeanKissat.Proofs.KittenDecide

/-!
# Kitten proofs: importing literals and adding clauses keep the invariant
-/

namespace LeanKissat
namespace Kitten

private theorem or_one (n : Nat) : n ||| 1 = 2 * (n / 2) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    simp only [Nat.testBit_succ]
    rw [show (2 * (n / 2) + 1) / 2 = n / 2 by omega]
    simp

private theorem growSize_spec (n s : Nat) (h : 0 < s) (he : s % 2 = 0) :
    n < growSize s n h ∧ growSize s n h % 2 = 0 := by
  rw [growSize]
  split
  · exact growSize_spec n (2 * s) (by omega) (by omega)
  · omega
termination_by n + 1 - s

private theorem growSize_gt (n s : Nat) (h : 0 < s) : n < growSize s n h := by
  rw [growSize]
  split
  · exact growSize_gt n (2 * s) (by omega)
  · omega
termination_by n + 1 - s

private theorem enqueue_eq (k : Kitten) (idx : UInt32) :
    k.enqueue idx = { k with
      qfirst := if k.qlast = INVALID then idx else k.qfirst
      lnext := (if k.qlast = INVALID then k.lnext else k.lnext.set! k.qlast.toNat idx).set!
        idx.toNat INVALID
      lprev := k.lprev.set! idx.toNat k.qlast
      qlast := idx
      lstamp := k.lstamp.set! idx.toNat k.qstamp
      qstamp := k.qstamp + 1
      outOfResources := k.outOfResources || k.qstamp == 0xFFFFFFFFFFFFFFFF } := by
  unfold enqueue
  by_cases h : k.qlast = INVALID
  · simp only [h, beq_self_eq_true, ↓reduceIte]
  · have : (k.qlast == INVALID) = false := by simpa using h
    simp only [this, h, Bool.false_eq_true, ↓reduceIte]

private theorem snoc_get_lt (Q : List UInt32) (v : UInt32) {i : Nat} (hi : i < Q.length) :
    (Q ++ [v])[i]! = Q[i]! := by
  rw [getElem!_pos (Q ++ [v]) i (by simp; omega), getElem!_pos Q i hi, List.getElem_append_left hi]

private theorem snoc_get_last (Q : List UInt32) (v : UInt32) : (Q ++ [v])[Q.length]! = v := by
  rw [getElem!_pos (Q ++ [v]) Q.length (by simp)]; simp

private theorem QListP.snoc {n : Nat} {first last : UInt32} {N P : Array UInt32} {Q : List UInt32}
    (h : QListP n first last N P Q) (hn : n < 2 ^ 31) (hN : n + 1 ≤ N.size) (hP : n + 1 ≤ P.size) :
    QListP (n + 1) (if last = INVALID then UInt32.ofNat n else first) (UInt32.ofNat n)
      ((if last = INVALID then N else N.set! last.toNat (UInt32.ofNat n)).set!
        (UInt32.ofNat n).toNat INVALID)
      (P.set! (UInt32.ofNat n).toNat last) (Q ++ [UInt32.ofNat n]) := by
  have hv : (UInt32.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
  rw [hv]
  have hvQ : UInt32.ofNat n ∉ Q := fun hm => by have := (h.mem _).mp hm; omega
  have hQlt : ∀ i (hi : i < Q.length), Q[i].toNat < n := fun i hi => (h.mem _).mp (List.getElem_mem hi)
  have hlastI : last = INVALID ↔ Q = [] := by
    constructor
    · intro e
      cases hq : Q with
      | nil => rfl
      | cons a t =>
        exfalso
        have hl : 0 < Q.length := by rw [hq]; simp
        have := h.last
        rw [getLastD_pos _ hl, getElem!_pos Q _ (by omega)] at this
        have h2 := hQlt _ (by omega : Q.length - 1 < Q.length)
        rw [← this, e, toNat_INVALID] at h2; omega
    · intro e; rw [h.last, e]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h.nodup, by simp, fun a ha b hb => ?_⟩
    simp at hb; subst hb; intro e; subst e; exact hvQ ha
  · intro x
    rw [List.mem_append, h.mem, List.mem_singleton]
    constructor
    · rintro (hx | rfl)
      · omega
      · omega
    · intro hx
      by_cases e : x.toNat = n
      · right; apply UInt32.toNat_inj.mp; rw [e, hv]
      · left; omega
  · by_cases hl : Q = []
    · rw [ite_eq_left (hlastI.mpr hl), hl]; rfl
    · rw [ite_eq_right (fun e => hl (hlastI.mp e)), h.first]
      cases Q with
      | nil => exact absurd rfl hl
      | cons a t => rfl
  · simp
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hin : i < Q.length
    · rw [List.getElem_append_left hin]
      rw [gs_ne P (i := n) (j := Q[i].toNat) last (by have := hQlt i hin; omega), h.prev i hin]
      split
      · rfl
      · rw [snoc_get_lt Q _ (by omega)]
    · have hiq : i = Q.length := by omega
      subst hiq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [hv, gs_self _ _ _ (by omega)]
      split
      · rename_i h0
        exact hlastI.mpr (List.length_eq_zero_iff.mp h0)
      · rename_i h0
        rw [snoc_get_lt Q _ (by omega), h.last, getLastD_pos _ (by omega)]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi ⊢
    by_cases hin : i < Q.length
    · rw [List.getElem_append_left hin]
      have hqi := hQlt i hin
      rw [gs_ne _ (i := n) (j := Q[i].toNat) INVALID (by omega)]
      have hQne : Q ≠ [] := fun e => by rw [e] at hin; simp at hin
      rw [ite_eq_right (fun e => hQne (hlastI.mp e))]
      rw [ite_eq_right (by omega)]
      have hlast : last = Q[Q.length - 1]! := by rw [h.last, getLastD_pos _ (by omega)]
      by_cases heq : i + 1 = Q.length
      · have : Q[i] = last := by
          rw [hlast, getElem!_pos Q _ (by omega)]; congr 1; omega
        rw [this, gs_self _ _ _ (by
          have := hQlt (Q.length - 1) (by omega)
          rw [hlast, getElem!_pos Q _ (by omega)]; omega)]
        rw [show i + 1 = Q.length from heq, snoc_get_last]
      · have hne : last.toNat ≠ Q[i].toNat := by
          intro e
          have e' : last = Q[i] := UInt32.toNat_inj.mp e
          rw [hlast, getElem!_pos Q _ (by omega)] at e'
          have := h.inj (a := Q.length - 1) (b := i) (by omega) hin
            (by rw [getElem!_pos Q i hin, ← e', getElem!_pos Q _ (by omega)])
          omega
        rw [gs_ne N (i := last.toNat) (j := Q[i].toNat) (UInt32.ofNat n) hne, h.next i hin, ite_eq_right heq, snoc_get_lt Q _ (by omega)]
    · have hiq : i = Q.length := by omega
      subst hiq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have hs' : n < (if last = INVALID then N else N.set! last.toNat (UInt32.ofNat n)).size := by
        split
        · omega
        · simp only [Array.size_set!]; omega
      rw [hv, gs_self _ _ _ hs', ite_eq_left trivial]

private theorem ilit_toNat (iidx elit : UInt32) (h : iidx.toNat < 2 ^ 31) :
    (2 * iidx + (elit &&& 1)).toNat = 2 * iidx.toNat + elit.toNat % 2 := by
  rw [UInt32.toNat_add, toNat_two_mul h, toNat_and_one]
  have : elit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

private theorem or1_toNat (x : UInt32) : (x ||| 1).toNat = 2 * (x.toNat / 2) + 1 := by
  rw [UInt32.toNat_or]; exact or_one _

private theorem u64_lt_succ {qs : UInt64} (hw : qs ≠ 0xFFFFFFFFFFFFFFFF) : qs < qs + 1 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  have : qs.toNat ≠ 2 ^ 64 - 1 := fun e => hw (UInt64.toNat_inj.mp (by rw [e]; rfl))
  have := UInt64.toNat_lt qs
  simp only [UInt64.reduceToNat]
  omega

private theorem QListP.congr {n : Nat} {f l : UInt32} {N P N' P' : Array UInt32} {Q : List UInt32}
    (h : QListP n f l N P Q) (hN : ∀ v, v < n → N'[v]! = N[v]!) (hP : ∀ v, v < n → P'[v]! = P[v]!) :
    QListP n f l N' P' Q := by
  have hQ : ∀ i (hi : i < Q.length), Q[i].toNat < n := fun i hi => (h.mem _).mp (List.getElem_mem hi)
  refine ⟨h.nodup, h.mem, h.first, h.last, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hP _ (hQ i hi)]; exact h.prev i hi
  · rw [hN _ (hQ i hi)]; exact h.next i hi

private theorem QStampP.snoc {V V0 : Array Int8} {St St0 : Array UInt64} {qs : UInt64}
    {search : UInt32} {Q : List UInt32} {n : Nat} (h : QStampP V0 St0 qs search Q)
    (hQ : ∀ x ∈ Q, x.toNat < n) (hSt : ∀ v, v < n → St[v]! = St0[v]!) (hn : n < St.size)
    (hw : qs ≠ 0xFFFFFFFFFFFFFFFF) (hv : n < 2 ^ 32) :
    QStampP V (St.set! n qs) (qs + 1) (UInt32.ofNat n) (Q ++ [UInt32.ofNat n]) := by
  have hvn : (UInt32.ofNat n).toNat = n := toNat_ofNat_lt hv
  have hlt1 := u64_lt_succ hw
  have gQ : ∀ x ∈ Q, (St.set! n qs)[x.toNat]! = St0[x.toNat]! := fun x hx => by
    rw [gs_ne St qs (by have := hQ x hx; omega), hSt _ (hQ x hx)]
  have gN : (St.set! n qs)[(UInt32.ofNat n).toNat]! = qs := by rw [hvn, gs_self _ _ _ hn]
  have hmem : ∀ x, x ∈ Q ++ [UInt32.ofNat n] ↔ x ∈ Q ∨ x = UInt32.ofNat n := by simp
  refine ⟨fun a c ha hc hac => ?_, fun x hx => ?_, fun _ => ⟨by simp, fun x hx hsx => ?_⟩⟩
  · simp only [List.length_append, List.length_singleton] at ha hc
    have ha' : a < Q.length := by omega
    rw [List.getElem_append_left ha', gQ _ (List.getElem_mem ha')]
    by_cases hc' : c < Q.length
    · rw [List.getElem_append_left hc', gQ _ (List.getElem_mem hc')]
      exact h.inc a c ha' hc' hac
    · have : c = Q.length := by omega
      subst this
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [gN]
      exact h.lt _ (List.getElem_mem ha')
  · rcases (hmem x).mp hx with hx | rfl
    · rw [gQ x hx]; exact UInt64.lt_trans (h.lt x hx) hlt1
    · rw [gN]; exact hlt1
  · rw [gN] at hsx
    rcases (hmem x).mp hx with hx | rfl
    · rw [gQ x hx] at hsx
      exact absurd (UInt64.lt_trans hsx (h.lt x hx)) (UInt64.lt_irrefl _)
    · rw [gN] at hsx; exact absurd hsx (UInt64.lt_irrefl _)

/-! ### Importing a literal: the external variables -/

private theorem ImportsP.widen {I imports exports : Array UInt32} {evars ev : Nat}
    (h : ImportsP imports exports evars) (hz : ∀ e, evars ≤ e → imports[e]! = 0)
    (hg : ∀ e : Nat, I[e]! = imports[e]!) (h1 : evars ≤ ev) (h2 : ev ≤ I.size) (h3 : ev < 2 ^ 31) :
    ImportsP I exports ev := by
  refine ⟨fun i hi => ?_, fun e he hne => ?_, h2, h3, fun e he => by rw [hg]; exact hz e (by omega)⟩
  · rw [hg]; have := h.exp i hi; exact ⟨by omega, this.2⟩
  · rw [hg] at hne ⊢
    have he' : e < evars := Classical.byContradiction fun hc => hne (hz e (by omega))
    exact h.imp e he' hne

private theorem ImportsP.add {I exports : Array UInt32} {ev eidx : Nat} (h : ImportsP I exports ev)
    (he : eidx < ev) (h0 : I[eidx]! = 0) :
    ImportsP (I.set! eidx (UInt32.ofNat exports.size + 1)) (exports.push (UInt32.ofNat eidx)) ev := by
  have hn := h.exports_le
  have hlt := h.evars_lt
  have hv : (UInt32.ofNat exports.size + 1).toNat = exports.size + 1 := by
    rw [UInt32.toNat_add, toNat_ofNat_lt (by omega)]; simp only [UInt32.reduceToNat]; omega
  have hev : (UInt32.ofNat eidx).toNat = eidx := toNat_ofNat_lt (by omega)
  have hsz : eidx < I.size := by have := h.evars_le; omega
  refine ⟨fun i hi => ?_, fun e he' hne => ?_, by simp only [Array.size_set!]; exact h.evars_le,
    h.evars_lt, fun e he' => by rw [gs_ne _ _ (by omega)]; exact h.zero e he'⟩
  · simp only [Array.size_push] at hi
    by_cases hi' : i < exports.size
    · rw [gpush_lt _ _ hi']
      have := h.exp i hi'
      have hne : eidx ≠ exports[i]!.toNat := fun e => by
        rw [← e, h0] at this; simp at this
      rw [gs_ne _ _ hne]; exact this
    · have : i = exports.size := by omega
      subst this
      rw [gpush_eq, hev, gs_self _ _ _ hsz, hv]
      exact ⟨he, rfl⟩
  · by_cases e1 : e = eidx
    · subst e1
      rw [gs_self _ _ _ hsz, hv]
      simp only [Nat.add_sub_cancel, Array.size_push, Nat.lt_add_one, true_and]
      rw [gpush_eq, hev]
    · rw [gs_ne _ _ (Ne.symm e1)] at hne ⊢
      have := h.imp e he' hne
      rw [gpush_lt _ _ this.1]
      exact ⟨by simp only [Array.size_push]; omega, this.2⟩

/-- The external part of `import_literal`: `enlarge_external` if needed. -/
private theorem importExt (k : Kitten) (hI : ImportsP k.imports k.exports k.evars)
    (hes : k.imports.size = k.esize) (hz : ∀ e, k.evars ≤ e → k.imports[e]! = 0) (eidx : Nat)
    (he : eidx + 1 < 2 ^ 31) :
    ∃ (I : Array UInt32) (es ev : Nat),
      (if eidx ≥ k.evars then k.enlargeExternal eidx else k) =
        { k with imports := I, esize := es, evars := ev } ∧
      ImportsP I k.exports ev ∧ I.size = es ∧ eidx < ev ∧ (∀ e, ev ≤ e → I[e]! = 0) := by
  by_cases hge : eidx ≥ k.evars
  · rw [ite_eq_left hge]
    unfold enlargeExternal
    dsimp only
    by_cases hsz : k.esize ≤ eidx
    · rw [ite_eq_left hsz]
      have hgt := growSize_gt eidx (if k.esize ≠ 0 then 2 * k.esize else 1) (by split <;> omega)
      generalize growSize (if k.esize ≠ 0 then 2 * k.esize else 1) eidx _ = S at hgt ⊢
      have hg : ∀ e : Nat, (resized k.imports k.evars S 0)[e]! = k.imports[e]! := by
        intro e
        rw [gresized]
        by_cases h1 : e < S
        · rw [ite_eq_left h1]
          by_cases h2 : e < k.evars
          · rw [ite_eq_left h2]
          · rw [ite_eq_right h2]; exact (hz e (by omega)).symm
        · rw [ite_eq_right h1, hz e (by have := hI.evars_le; omega)]; rfl
      refine ⟨_, _, _, rfl, hI.widen hz hg (by omega) (by rw [size_resized]; omega) (by omega),
        size_resized _ _ _ _, by omega, fun e he' => by rw [hg]; exact hz e (by omega)⟩
    · rw [ite_eq_right hsz]
      refine ⟨_, _, _, rfl, hI.widen hz (fun _ => rfl) (by omega) (by omega) (by omega), hes,
        by omega, fun e he' => hz e (by omega)⟩
  · rw [ite_eq_right hge]
    exact ⟨k.imports, k.esize, k.evars, rfl, hI, hes, by omega, hz⟩

/-! ### Resizing the internal arrays -/

private theorem zerosFrom_resize (a b : Array Int8) (hs : a.size ≤ b.size) (hg : ∀ x : Nat, b[x]! = a[x]!) :
    ∀ i, zerosFrom b i = zerosFrom a i + (b.size - max i a.size) := by
  intro i
  induction hn : b.size - i generalizing i with
  | zero =>
    rw [zerosFrom_end b (by omega), zerosFrom_end a (by omega)]; omega
  | succ m ih =>
    rw [zerosFrom_succ b (by omega), ih (i + 1) (by omega), hg]
    by_cases hi : i < a.size
    · rw [zerosFrom_succ a hi]; omega
    · rw [zerosFrom_end a (by omega), zerosFrom_end a (by omega),
        getElem!_neg a i (by omega)]
      simp only [show (default : Int8) = 0 from rfl, ↓reduceIte]
      omega

private theorem zeros_resize (a b : Array Int8) (hs : a.size ≤ b.size) (hg : ∀ x : Nat, b[x]! = a[x]!) :
    zeros b = zeros a + (b.size - a.size) := by
  have := zerosFrom_resize a b hs hg 0
  unfold zeros; rw [this]; omega

/-- The arrays after the optional resize of `enlarge_internal` for the new variable `n`. -/
private structure ResOK (k : Kitten) (n : Nat) (M : Array Bool) (Ph : Array UInt8) (V : Array Int8)
    (Fa : Array Bool) (Lv Rs N P : Array UInt32) (St : Array UInt64) (W : Array (Array Katch))
    (S : Nat) : Prop where
  even : S % 2 = 0
  lits : 2 * n + 2 ≤ S
  size : k.size ≤ S
  vsize : V.size = S
  fsize : Fa.size = S
  wsize : W.size = S
  msize : M.size = S / 2
  phsize : Ph.size = S / 2
  lvsize : Lv.size = S / 2
  rssize : Rs.size = S / 2
  nsize : N.size = S / 2
  psize : P.size = S / 2
  stsize : St.size = S / 2
  marks : ∀ v : Nat, M[v]! = true → k.marks[v]! = true
  phases : ∀ v : Nat, Ph[v]! ≤ 1
  values : ∀ x : Nat, V[x]! = k.values[x]!
  levels : ∀ v, v < n → Lv[v]! = k.levels[v]!
  reasons : ∀ v, v < n → Rs[v]! = k.reasons[v]!
  lnext : ∀ v, v < n → N[v]! = k.lnext[v]!
  lprev : ∀ v, v < n → P[v]! = k.lprev[v]!
  lstamp : ∀ v, v < n → St[v]! = k.lstamp[v]!
  watches : ∀ l : Nat, (W[l]!).toList = (k.watches[l]!).toList

private theorem gresized_keep {α : Type} [Inhabited α] (a : Array α) (keep n : Nat) (z : α)
    {i : Nat} (h1 : i < keep) (h2 : i < n) : (resized a keep n z)[i]! = a[i]! := by
  rw [gresized, ite_eq_left h2, ite_eq_left h1]

private theorem resOK_resized (k : Kitten) (n S : Nat) (hS : S % 2 = 0)
    (hS2 : 2 * n + 2 ≤ S) (hkS : k.size ≤ S) (hph : ∀ v : Nat, k.phases[v]! ≤ 1)
    (hin : ∀ x, 2 * n ≤ x → k.values[x]! = 0) (hw : ∀ l, 2 * n ≤ l → (k.watches[l]!).toList = []) :
    ResOK k n (resized k.marks n (S / 2) false) (resized k.phases n (S / 2) 0)
      (resized k.values (2 * n) S 0) (resized k.failed (2 * n) S false)
      (resized k.levels n (S / 2) 0) (resized k.reasons n (S / 2) 0) (resized k.lnext n (S / 2) 0)
      (resized k.lprev n (S / 2) 0) (resized k.lstamp n (S / 2) 0)
      (resized k.watches (2 * n) S #[]) S := by
  refine ⟨hS, hS2, hkS, size_resized _ _ _ _, size_resized _ _ _ _, size_resized _ _ _ _,
    size_resized _ _ _ _, size_resized _ _ _ _, size_resized _ _ _ _, size_resized _ _ _ _,
    size_resized _ _ _ _, size_resized _ _ _ _, size_resized _ _ _ _, ?_, ?_, ?_,
    fun v hv => gresized_keep _ _ _ _ hv (by omega), fun v hv => gresized_keep _ _ _ _ hv (by omega),
    fun v hv => gresized_keep _ _ _ _ hv (by omega), fun v hv => gresized_keep _ _ _ _ hv (by omega),
    fun v hv => gresized_keep _ _ _ _ hv (by omega), ?_⟩
  · intro v hv
    rw [gresized] at hv
    by_cases h1 : v < S / 2
    · rw [ite_eq_left h1] at hv
      by_cases h2 : v < n
      · rw [ite_eq_left h2] at hv; exact hv
      · rw [ite_eq_right h2] at hv; exact absurd hv (by decide)
    · rw [ite_eq_right h1] at hv; exact absurd hv (by decide)
  · intro v
    rw [gresized]
    by_cases h1 : v < S / 2
    · rw [ite_eq_left h1]
      by_cases h2 : v < n
      · rw [ite_eq_left h2]; exact hph v
      · rw [ite_eq_right h2]; decide
    · rw [ite_eq_right h1]; decide
  · intro x
    rw [gresized]
    by_cases h1 : x < S
    · rw [ite_eq_left h1]
      by_cases h2 : x < 2 * n
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2, hin x (by omega)]
    · rw [ite_eq_right h1, hin x (by omega)]; rfl
  · intro l
    rw [gresized]
    by_cases h1 : l < S
    · rw [ite_eq_left h1]
      by_cases h2 : l < 2 * n
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2, hw l (by omega)]
    · rw [ite_eq_right h1, hw l (by omega)]; rfl

private theorem resOK_keep (k : Kitten) (n : Nat) (hS : k.size % 2 = 0) (hS2 : 2 * n + 2 ≤ k.size)
    (h1 : k.values.size = k.size) (h2 : k.failed.size = k.size) (h3 : k.watches.size = k.size)
    (h4 : k.marks.size = k.size / 2) (h5 : k.phases.size = k.size / 2)
    (h6 : k.levels.size = k.size / 2) (h7 : k.reasons.size = k.size / 2)
    (h8 : k.lnext.size = k.size / 2) (h9 : k.lprev.size = k.size / 2)
    (h10 : k.lstamp.size = k.size / 2) (hph : ∀ v : Nat, k.phases[v]! ≤ 1) :
    ResOK k n k.marks k.phases k.values k.failed k.levels k.reasons k.lnext k.lprev k.lstamp
      k.watches k.size :=
  ⟨hS, hS2, Nat.le_refl _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun _ h => h, hph,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl⟩

/-- The state after importing the new variable `k.exports.size` for the external variable
  `eidx`. -/
private def nvState (k : Kitten) (I : Array UInt32) (es ev eidx : Nat) (M : Array Bool)
    (Ph : Array UInt8) (V : Array Int8) (Fa : Array Bool) (Lv Rs N P : Array UInt32)
    (St : Array UInt64) (W : Array (Array Katch)) (S : Nat) : Kitten :=
  { k with
    imports := I.set! eidx (UInt32.ofNat k.exports.size + 1), esize := es, evars := ev,
    exports := k.exports.push (UInt32.ofNat eidx), marks := M, phases := Ph, values := V,
    failed := Fa, levels := Lv, reasons := Rs,
    lnext := (if k.qlast = INVALID then N else N.set! k.qlast.toNat (UInt32.ofNat k.exports.size)).set!
      (UInt32.ofNat k.exports.size).toNat INVALID
    lprev := P.set! (UInt32.ofNat k.exports.size).toNat k.qlast
    lstamp := St.set! (UInt32.ofNat k.exports.size).toNat k.qstamp
    watches := W, size := S, lits := 2 * k.exports.size + 2, unassigned := k.unassigned + 1
    qfirst := if k.qlast = INVALID then UInt32.ofNat k.exports.size else k.qfirst
    qlast := UInt32.ofNat k.exports.size, qstamp := k.qstamp + 1
    outOfResources := k.outOfResources || k.qstamp == 0xFFFFFFFFFFFFFFFF
    qsearch := UInt32.ofNat k.exports.size }

private theorem enlargeInternal_new (kB : Kitten) (n : Nat) (hl : kB.lits = 2 * n)
    (hle : 2 * n ≤ kB.size) (hS : kB.size % 2 = 0) (h1 : kB.values.size = kB.size)
    (h2 : kB.failed.size = kB.size) (h3 : kB.watches.size = kB.size)
    (h4 : kB.marks.size = kB.size / 2) (h5 : kB.phases.size = kB.size / 2)
    (h6 : kB.levels.size = kB.size / 2) (h7 : kB.reasons.size = kB.size / 2)
    (h8 : kB.lnext.size = kB.size / 2) (h9 : kB.lprev.size = kB.size / 2)
    (h10 : kB.lstamp.size = kB.size / 2) (hph : ∀ v : Nat, kB.phases[v]! ≤ 1)
    (hin : ∀ x, 2 * n ≤ x → kB.values[x]! = 0) (hw : ∀ l, 2 * n ≤ l → (kB.watches[l]!).toList = []) :
    ∃ (M : Array Bool) (Ph : Array UInt8) (V : Array Int8) (Fa : Array Bool)
      (Lv Rs N P : Array UInt32) (St : Array UInt64) (W : Array (Array Katch)) (S : Nat),
      ResOK kB n M Ph V Fa Lv Rs N P St W S ∧
      kB.enlargeInternal (2 * n + 2) = { kB with
        marks := M, phases := Ph, values := V, failed := Fa, levels := Lv, reasons := Rs,
        lnext := (if kB.qlast = INVALID then N else N.set! kB.qlast.toNat (UInt32.ofNat n)).set!
          (UInt32.ofNat n).toNat INVALID
        lprev := P.set! (UInt32.ofNat n).toNat kB.qlast
        lstamp := St.set! (UInt32.ofNat n).toNat kB.qstamp
        watches := W, size := S, lits := 2 * n + 2, unassigned := kB.unassigned + 1
        qfirst := if kB.qlast = INVALID then UInt32.ofNat n else kB.qfirst
        qlast := UInt32.ofNat n, qstamp := kB.qstamp + 1
        outOfResources := kB.outOfResources || kB.qstamp == 0xFFFFFFFFFFFFFFFF
        qsearch := UInt32.ofNat n } := by
  unfold enlargeInternal initQueue updateSearch
  have hn2 : 2 * n / 2 = n := by omega
  simp only [hl, hn2]
  by_cases hr : kB.size < 2 * n + 2
  · rw [ite_eq_left hr]
    have hg := growSize_spec (2 * n + 2) (if kB.size ≠ 0 then 2 * kB.size else 2)
      (by split <;> omega) (by split <;> omega)
    generalize growSize (if kB.size ≠ 0 then 2 * kB.size else 2) (2 * n + 2) _ = S at hg ⊢
    unfold resizeInternal
    simp only [hn2]
    rw [initQueueLoop, ite_eq_left (by omega)]
    dsimp only
    rw [initQueueLoop, ite_eq_right (by omega), enqueue_eq]
    dsimp only
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, ?_, rfl⟩
    exact resOK_resized kB n S hg.2 (by omega) (by omega) hph hin hw
  · rw [ite_eq_right hr]
    rw [initQueueLoop, ite_eq_left (by omega)]
    dsimp only
    rw [initQueueLoop, ite_eq_right (by omega), enqueue_eq]
    dsimp only
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, ?_, rfl⟩
    exact resOK_keep kB n hS (by omega) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hph

private theorem importLiteral_new (k : Kitten) (h : KSb k (wlOf k)) (elit : UInt32)
    (I : Array UInt32) (es ev : Nat)
    (hA : (if (elit / 2).toNat ≥ k.evars then k.enlargeExternal (elit / 2).toNat else k) =
      { k with imports := I, esize := es, evars := ev })
    (h0 : I[(elit / 2).toNat]! = 0) (hn : k.exports.size < 2 ^ 31) :
    ∃ (M : Array Bool) (Ph : Array UInt8) (V : Array Int8) (Fa : Array Bool)
      (Lv Rs N P : Array UInt32) (St : Array UInt64) (W : Array (Array Katch)) (S : Nat),
      ResOK k k.exports.size M Ph V Fa Lv Rs N P St W S ∧
      k.importLiteral elit = (2 * UInt32.ofNat k.exports.size + (elit &&& 1),
        nvState k I es ev (elit / 2).toNat M Ph V Fa Lv Rs N P St W S) := by
  unfold importLiteral
  dsimp only
  rw [hA]
  dsimp only
  rw [ite_eq_left (beq_iff_eq.mpr h0)]
  dsimp only
  have hv : (UInt32.ofNat k.exports.size).toNat = k.exports.size := toNat_ofNat_lt (by omega)
  have hL : (2 * UInt32.ofNat k.exports.size + (elit &&& 1) ||| 1).toNat + 1 =
      2 * k.exports.size + 2 := by
    rw [or1_toNat, ilit_toNat _ _ (by omega), hv]
    have : elit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  rw [hL, ite_eq_left (by rw [h.lits_eq]; omega)]
  have hw : ∀ l, 2 * k.exports.size ≤ l → (k.watches[l]!).toList = [] := by
    intro l hl
    cases hq : (k.watches[l]!).toList with
    | nil => rfl
    | cons w t =>
      exfalso
      have hm : w ∈ wlOf k l := by unfold wlOf; rw [hq]; exact List.mem_cons_self
      have hok := h.watch.ok l w hm
      have h1 := h.arena.lit_lt _ hok.cl 0 (by have := hok.two; omega)
      have h2 := h.arena.lit_lt _ hok.cl 1 (by have := hok.two; omega)
      rw [h.lits_eq] at h1 h2
      rcases hok.pos with e | e <;> omega
  obtain ⟨M, Ph, V, Fa, Lv, Rs, N, P, St, W, S, hR, e⟩ := enlargeInternal_new
    ({ k with
        imports := I.set! (elit / 2).toNat (UInt32.ofNat k.exports.size + 1)
        esize := es
        evars := ev
        exports := k.exports.push (UInt32.ofNat (elit / 2).toNat) } : Kitten)
    k.exports.size h.lits_eq (by rw [← h.lits_eq]; exact h.lits_le) h.size_even h.values_size
    h.failed_size h.watches_size h.marks_size h.phases_size h.levels_size h.reasons_size
    h.lnext_size h.lprev_size h.lstamp_size h.phases
    (fun x hx => h.vals.inactive x (by rw [h.lits_eq]; exact hx)) hw
  rw [e]
  exact ⟨M, Ph, V, Fa, Lv, Rs, N, P, St, W, S, { hR with }, rfl⟩

private theorem nvState_inv {k : Kitten} (h : KSb k (wlOf k)) (hs : k.status = 0)
    (hkw : k.outOfResources = false → KW k) {I : Array UInt32} {es ev eidx : Nat}
    (hI : ImportsP I k.exports ev) (hIs : I.size = es) (he : eidx < ev)
    (hz : ∀ e, ev ≤ e → I[e]! = 0) (h0 : I[eidx]! = 0) {M : Array Bool} {Ph : Array UInt8}
    {V : Array Int8} {Fa : Array Bool} {Lv Rs N P : Array UInt32} {St : Array UInt64}
    {W : Array (Array Katch)} {S : Nat} (hR : ResOK k k.exports.size M Ph V Fa Lv Rs N P St W S) :
    KSb (nvState k I es ev eidx M Ph V Fa Lv Rs N P St W S)
        (wlOf (nvState k I es ev eidx M Ph V Fa Lv Rs N P St W S)) ∧
      (∀ e, ev ≤ e → (nvState k I es ev eidx M Ph V Fa Lv Rs N P St W S).imports[e]! = 0) ∧
      ((nvState k I es ev eidx M Ph V Fa Lv Rs N P St W S).outOfResources = false →
        KW (nvState k I es ev eidx M Ph V Fa Lv Rs N P St W S)) := by
  have hI' := hI.add he h0
  have hn1 := hI'.exports_le
  have hev := hI.evars_lt
  simp only [Array.size_push] at hn1
  have hn : k.exports.size < 2 ^ 31 := by omega
  have hv : (UInt32.ofNat k.exports.size).toNat = k.exports.size := toNat_ofNat_lt (by omega)
  have hle := h.lits_eq
  have hwl : wlOf (nvState k I es ev eidx M Ph V Fa Lv Rs N P St W S) = wlOf k :=
    funext fun l => hR.watches l
  have hin : ∀ x, 2 * k.exports.size ≤ x → V[x]! = 0 := fun x hx => by
    rw [hR.values]; exact h.vals.inactive x (by omega)
  refine ⟨?_, ?_, ?_⟩
  · refine
      { size_even := hR.even, lits_le := hR.lits, lits_eq := ?_, values_size := hR.vsize,
        failed_size := hR.fsize, watches_size := hR.wsize, marks_size := hR.msize,
        phases_size := hR.phsize, levels_size := hR.lvsize, reasons_size := hR.rssize,
        lnext_size := ?_, lprev_size := ?_, lstamp_size := ?_, imports := hI', esize := ?_,
        vals := ?_, phases := hR.phases, arena := ?_, watch := ?_, units := h.units,
        learned := h.learned, endOrig := h.endOrig, inc := h.inc, failing := ?_,
        assumptions := ?_, assumptions_size := h.assumptions_size, status := h.status,
        status_flag := fun hne => absurd hs hne, propagated := h.propagated, trail_lt := ?_,
        trail_bound := ?_ }
    · show 2 * k.exports.size + 2 = 2 * (k.exports.push _).size
      simp only [Array.size_push]; omega
    · show ((if k.qlast = INVALID then N else N.set! k.qlast.toNat _).set! _ _).size = S / 2
      split <;> simp only [Array.size_set!] <;> exact hR.nsize
    · show (P.set! _ _).size = S / 2
      simp only [Array.size_set!]; exact hR.psize
    · show (St.set! _ _).size = S / 2
      simp only [Array.size_set!]; exact hR.stsize
    · show (I.set! _ _).size = es
      simp only [Array.size_set!]; exact hIs
    · refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_⟩
      · show V[x]! = 0 ∨ V[x]! = 1 ∨ V[x]! = -1
        rw [hR.values]; exact h.vals.vals x
      · show V[x ^^^ 1]! = -V[x]!
        rw [hR.values, hR.values]; exact h.vals.neg x
      · exact hin x (by change 2 * k.exports.size + 2 ≤ x at hx; omega)
    · exact ⟨h.arena.parse, h.arena.ref_lt,
        fun c hc i hi => Nat.lt_of_lt_of_le (h.arena.lit_lt c hc i hi)
          (show k.lits ≤ 2 * k.exports.size + 2 by omega), h.arena.distinct⟩
    · rw [hwl]; exact h.watch
    · exact failing_congr h.failing rfl rfl rfl
        (fun hf => (Bool.or_eq_false_iff.mp hf).1) id
    · exact fun a ha => Nat.lt_of_lt_of_le (h.assumptions a ha)
        (show k.lits ≤ 2 * k.exports.size + 2 by omega)
    · exact fun i hi => Nat.lt_of_lt_of_le (h.trail_lt i hi)
        (show k.lits ≤ 2 * k.exports.size + 2 by omega)
    · show 2 * k.trail.size + zeros V ≤ S
      have e1 := zeros_resize k.values V (by rw [h.values_size, hR.vsize]; exact hR.size) hR.values
      rw [hR.vsize, h.values_size] at e1
      have := h.trail_bound
      have := hR.size
      omega
  · intro e he'
    show (I.set! eidx _)[e]! = 0
    rw [gs_ne _ _ (by omega)]; exact hz e he'
  · intro hf
    obtain ⟨hf1, hf2⟩ := Bool.or_eq_false_iff.mp hf
    have hq : k.qstamp ≠ 0xFFFFFFFFFFFFFFFF := by simpa using hf2
    have hw := hkw hf1
    have hlits : (2 * k.exports.size + 2) / 2 = k.exports.size + 1 := by omega
    have hvar : ∀ v, k.values[2 * v]! ≠ 0 → v < k.exports.size := fun v hv2 =>
      Classical.byContradiction fun hc => hv2 (h.vals.inactive _ (by omega))
    refine ⟨fun i hi => ?_, hw.trail_nodup, fun v hv1 hv2 => ?_, ?_, ?_, hw.ant⟩
    · obtain ⟨a1, a2⟩ := hw.trail_lit i hi
      refine ⟨Nat.lt_of_lt_of_le a1 (show k.lits ≤ 2 * k.exports.size + 2 by omega), ?_⟩
      show V[_]! ≠ 0
      rw [hR.values]; exact a2
    · change V[2 * v]! ≠ 0 at hv2
      rw [hR.values] at hv2
      have hvn := hvar v hv2
      rcases hw.assigned v (by omega) hv2 with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · refine Or.inr ⟨by show Lv[v]! = 0; rw [hR.levels v hvn]; exact h1, ?_⟩
        unfold RootOK at h2 ⊢
        show Rs[v]! ∈ k.units ∧ IsClK k Rs[v]!.toNat ∧ csize k.klauses Rs[v]!.toNat = 1 ∧
          clit k.klauses Rs[v]!.toNat 0 / 2 = v ∧ V[clit k.klauses Rs[v]!.toNat 0]! = 1
        rw [hR.reasons v hvn, hR.values]
        exact h2
    · show (k.unassigned + 1).toNat = countU V ((2 * k.exports.size + 2) / 2)
      rw [hlits]
      simp only [countU]
      rw [countU_frame k.values V _ (fun v _ => hR.values _), hR.values,
        h.vals.inactive _ (by omega), ← show k.lits / 2 = k.exports.size by omega, ← hw.counter]
      have := countU_le k.values (k.lits / 2)
      rw [← hw.counter] at this
      rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat, ↓reduceIte]
      omega
    · obtain ⟨Q, hQL, hQS⟩ := hw.qok
      rw [show k.lits / 2 = k.exports.size by omega] at hQL
      refine ⟨Q ++ [UInt32.ofNat k.exports.size], ?_, ?_⟩
      · show QListP ((2 * k.exports.size + 2) / 2) _ _ _ _ _
        rw [hlits]
        exact (hQL.congr (N' := N) (P' := P) hR.lnext hR.lprev).snoc hn
          (by rw [hR.nsize]; have := hR.lits; omega) (by rw [hR.psize]; have := hR.lits; omega)
      · show QStampP V (St.set! (UInt32.ofNat k.exports.size).toNat k.qstamp) (k.qstamp + 1)
          (UInt32.ofNat k.exports.size) _
        rw [hv]
        exact hQS.snoc (fun x hx => (hQL.mem x).mp hx) hR.lstamp
          (by rw [hR.stsize]; have := hR.lits; omega) hq (by omega)

private theorem importLiteral_old (k : Kitten) (h : KSb k (wlOf k)) (elit : UInt32)
    (I : Array UInt32) (es ev : Nat)
    (hA : (if (elit / 2).toNat ≥ k.evars then k.enlargeExternal (elit / 2).toNat else k) =
      { k with imports := I, esize := es, evars := ev })
    (hI : ImportsP I k.exports ev) (he : (elit / 2).toNat < ev) (h0 : I[(elit / 2).toNat]! ≠ 0) :
    k.importLiteral elit = (2 * (I[(elit / 2).toNat]! - 1) + (elit &&& 1),
      { k with imports := I, esize := es, evars := ev }) := by
  have hi := hI.imp _ he h0
  have hn := hI.exports_le
  have hev := hI.evars_lt
  have hsub : (I[(elit / 2).toNat]! - 1).toNat = I[(elit / 2).toNat]!.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le]
    · rfl
    · have : I[(elit / 2).toNat]!.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.mp (by rw [e]; rfl))
      rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
  have hL : (2 * (I[(elit / 2).toNat]! - 1) + (elit &&& 1) ||| 1).toNat + 1 =
      2 * (I[(elit / 2).toNat]!.toNat - 1) + 2 := by
    rw [or1_toNat, ilit_toNat _ _ (by omega), hsub]
    have : elit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  unfold importLiteral
  dsimp only
  rw [hA]
  dsimp only
  rw [ite_eq_right (by simpa using h0)]
  dsimp only
  rw [hL, ite_eq_right (by rw [h.lits_eq]; omega)]

/-- `import_literal` keeps the invariant and imports `elit` as a literal of the new state. -/
private theorem importLiteral_spec {k : Kitten} (h : KSb k (wlOf k))
    (hz : ∀ e, k.evars ≤ e → k.imports[e]! = 0) (hs : k.status = 0)
    (hkw : k.outOfResources = false → KW k) (elit : UInt32) (hb : ExtLitOK elit) :
    KSb (k.importLiteral elit).2 (wlOf (k.importLiteral elit).2) ∧
      (∀ e, (k.importLiteral elit).2.evars ≤ e → (k.importLiteral elit).2.imports[e]! = 0) ∧
      ((k.importLiteral elit).2.outOfResources = false → KW (k.importLiteral elit).2) ∧
      (k.importLiteral elit).1.toNat < (k.importLiteral elit).2.lits ∧
      (k.importLiteral elit).2.exports[(k.importLiteral elit).1.toNat / 2]! = elit / 2 ∧
      (∀ i, i < k.exports.size → (k.importLiteral elit).2.exports[i]! = k.exports[i]!) ∧
      k.lits ≤ (k.importLiteral elit).2.lits ∧
      (∀ v : Nat, (k.importLiteral elit).2.marks[v]! = true → k.marks[v]! = true) ∧
      (k.importLiteral elit).2.klause = k.klause ∧ (k.importLiteral elit).2.analyzed = k.analyzed ∧
      (k.importLiteral elit).2.resolved = k.resolved ∧ (k.importLiteral elit).2.status = k.status ∧
      (k.importLiteral elit).2.failing = k.failing ∧
      (k.importLiteral elit).2.assumptions = k.assumptions := by
  have hE : (elit / 2).toNat + 1 < 2 ^ 31 := by
    rw [toNat_div_two]; unfold ExtLitOK at hb; omega
  obtain ⟨I, es, ev, hA, hI, hIs, he, hz'⟩ := importExt k h.imports h.esize hz _ hE
  have hle := h.lits_eq
  by_cases h0 : I[(elit / 2).toNat]! = 0
  · have hn1 := (hI.add he h0).exports_le
    have hev := hI.evars_lt
    simp only [Array.size_push] at hn1
    obtain ⟨M, Ph, V, Fa, Lv, Rs, N, P, St, W, S, hR, e⟩ :=
      importLiteral_new k h elit I es ev hA h0 (by omega)
    obtain ⟨a1, a2, a3⟩ := nvState_inv h hs hkw hI hIs he hz' h0 hR
    rw [e]
    have hb : elit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    have hi := ilit_toNat (UInt32.ofNat k.exports.size) elit
      (by rw [toNat_ofNat_lt (by omega)]; omega)
    rw [toNat_ofNat_lt (by omega)] at hi
    refine ⟨a1, a2, a3, ?_, ?_, fun i hi' => gpush_lt _ _ hi', ?_, hR.marks, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
    · show _ < 2 * k.exports.size + 2
      rw [hi]; omega
    · show (k.exports.push _)[_]! = _
      rw [hi, show (2 * k.exports.size + elit.toNat % 2) / 2 = k.exports.size by omega, gpush_eq,
        UInt32.ofNat_toNat]
    · show k.lits ≤ 2 * k.exports.size + 2
      omega
  · rw [importLiteral_old k h elit I es ev hA hI he h0]
    have hi := hI.imp _ he h0
    have hn := hI.exports_le
    have hev := hI.evars_lt
    have hsub : (I[(elit / 2).toNat]! - 1).toNat = I[(elit / 2).toNat]!.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le]
      · rfl
      · have : I[(elit / 2).toNat]!.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.mp (by rw [e]; rfl))
        rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
    have hb : elit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    have hil := ilit_toNat (I[(elit / 2).toNat]! - 1) elit (by rw [hsub]; omega)
    rw [hsub] at hil
    refine ⟨{ h with imports := hI, esize := hIs }, hz', fun hf => { hkw hf with }, ?_, ?_,
      fun _ _ => rfl, Nat.le_refl _, fun _ hv => hv, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · show _ < k.lits
      rw [hil]; omega
    · show k.exports[_]! = _
      rw [hil, show (2 * (I[(elit / 2).toNat]!.toNat - 1) + elit.toNat % 2) / 2 =
        I[(elit / 2).toNat]!.toNat - 1 by omega]
      exact UInt32.toNat_inj.mp hi.2

/-! ### The import loop of a clause -/

/-- The invariant of the import loop of `kitten_clause_with_id_and_exception` before the
  literal `i`. -/
private structure ImpInv (elits : Array UInt32) (except : UInt32) (i : Nat) (k : Kitten) : Prop where
  ks : KSb k (wlOf k)
  hz : ∀ e, k.evars ≤ e → k.imports[e]! = 0
  status : k.status = 0
  failing : k.failing = INVALID
  kw : k.outOfResources = false → KW k
  analyzed : k.analyzed = #[]
  resolved : k.resolved = #[]
  lit_lt : ∀ j, j < k.klause.size → k.klause[j]!.toNat < k.lits
  distinct : ∀ j1 j2, j1 < k.klause.size → j2 < k.klause.size → j1 ≠ j2 →
    k.klause[j1]!.toNat / 2 ≠ k.klause[j2]!.toNat / 2
  src : ∀ j, j < k.klause.size → ∃ i', i' < i ∧ i' < elits.size ∧ elits[i']! ≠ except ∧
    k.exports[k.klause[j]!.toNat / 2]! = elits[i']! / 2
  marks : ∀ v : Nat, k.marks[v]! = true → ∃ j, j < k.klause.size ∧ k.klause[j]!.toNat / 2 = v

private theorem ImpInv.succ {elits : Array UInt32} {except : UInt32} {i : Nat} {k : Kitten}
    (h : ImpInv elits except i k) : ImpInv elits except (i + 1) k := by
  refine { h with src := fun j hj => ?_ }
  obtain ⟨i', a, b, c, d⟩ := h.src j hj
  exact ⟨i', by omega, b, c, d⟩

private theorem ImpInv.step {elits : Array UInt32} {except : UInt32} {i : Nat} {k : Kitten}
    (hd : DistinctVars elits except) (hb : ExtLitsOK elits except) (h : ImpInv elits except i k)
    (hi : i < elits.size) (hne : elits[i]! ≠ except) :
    ImpInv elits except (i + 1)
      { { (k.importLiteral elits[i]!).2 with
          marks := (k.importLiteral elits[i]!).2.marks.set!
            ((k.importLiteral elits[i]!).1 / 2).toNat true } with
        klause := (k.importLiteral elits[i]!).2.klause.push (k.importLiteral elits[i]!).1 } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, _⟩ :=
    importLiteral_spec h.ks h.hz h.status h.kw elits[i]! (hb i hi hne)
  generalize k.importLiteral elits[i]! = r at *
  obtain ⟨ilit, k1⟩ := r
  dsimp only at *
  have hle := h.ks.lits_eq
  have hold : ∀ j, j < k.klause.size → k1.exports[k.klause[j]!.toNat / 2]! = k.exports[k.klause[j]!.toNat / 2]! :=
    fun j hj => a6 _ (by have := h.lit_lt j hj; omega)
  have hnew : ∀ j, j < k.klause.size → k.klause[j]!.toNat / 2 ≠ ilit.toNat / 2 := by
    intro j hj e
    obtain ⟨i', b1, b2, b3, b4⟩ := h.src j hj
    have h1 := (hold j hj).trans b4
    rw [e, a5] at h1
    exact hd i' b2 i hi (by omega) b3 hne h1.symm
  rw [a9] at *
  refine ⟨?_, a2, a12.trans h.status, a13.trans h.failing, fun hf => { a3 hf with },
    a10.trans h.analyzed, a11.trans h.resolved, ?_, ?_, ?_, ?_⟩
  · exact { a1 with marks_size := by simp only [Array.size_set!]; exact a1.marks_size }
  · intro j hj
    simp only [Array.size_push] at hj
    by_cases hj' : j < k.klause.size
    · show (k.klause.push ilit)[j]!.toNat < k1.lits
      rw [gpush_lt _ _ hj']; have := h.lit_lt j hj'; omega
    · have : j = k.klause.size := by omega
      subst this
      show (k.klause.push ilit)[k.klause.size]!.toNat < k1.lits
      rw [gpush_eq]; exact a4
  · intro j1 j2 hj1 hj2 hj12
    simp only [Array.size_push] at hj1 hj2
    show (k.klause.push ilit)[j1]!.toNat / 2 ≠ (k.klause.push ilit)[j2]!.toNat / 2
    by_cases e1 : j1 < k.klause.size <;> by_cases e2 : j2 < k.klause.size
    · rw [gpush_lt _ _ e1, gpush_lt _ _ e2]; exact h.distinct j1 j2 e1 e2 hj12
    · rw [gpush_lt _ _ e1, show j2 = k.klause.size by omega, gpush_eq]; exact hnew j1 e1
    · rw [gpush_lt _ _ e2, show j1 = k.klause.size by omega, gpush_eq]
      exact fun e => hnew j2 e2 e.symm
    · omega
  · intro j hj
    simp only [Array.size_push] at hj
    show ∃ i', i' < i + 1 ∧ i' < elits.size ∧ elits[i']! ≠ except ∧
      k1.exports[(k.klause.push ilit)[j]!.toNat / 2]! = elits[i']! / 2
    by_cases hj' : j < k.klause.size
    · rw [gpush_lt _ _ hj', hold j hj']
      obtain ⟨i', b1, b2, b3, b4⟩ := h.src j hj'
      exact ⟨i', by omega, b2, b3, b4⟩
    · rw [show j = k.klause.size by omega, gpush_eq]
      exact ⟨i, by omega, hi, hne, a5⟩
  · intro v hv
    change (k1.marks.set! (ilit / 2).toNat true)[v]! = true at hv
    show ∃ j, j < (k.klause.push ilit).size ∧ (k.klause.push ilit)[j]!.toNat / 2 = v
    simp only [Array.size_push]
    rw [gs] at hv
    split at hv
    · rename_i hc
      refine ⟨k.klause.size, by omega, ?_⟩
      rw [gpush_eq, ← toNat_div_two]; exact hc.1
    · obtain ⟨j, hj, e⟩ := h.marks v (a8 v hv)
      exact ⟨j, by omega, by rw [gpush_lt _ _ hj]; exact e⟩

private theorem importClause_inv {elits : Array UInt32} {except : UInt32}
    (hd : DistinctVars elits except) (hb : ExtLitsOK elits except) :
    ∀ (i : Nat) (k : Kitten), ImpInv elits except i k →
      ∃ m, ImpInv elits except m (k.importClause elits except i) := by
  intro i
  induction hn : elits.size - i generalizing i with
  | zero =>
    intro k h
    rw [importClause, ite_eq_right (by omega)]
    exact ⟨i, h⟩
  | succ m ih =>
    intro k h
    have hi : i < elits.size := by omega
    rw [importClause, ite_eq_left hi]
    dsimp only
    by_cases he : (elits[i]! == except) = true
    · rw [ite_eq_left he]
      exact ih (i + 1) (by omega) k h.succ
    · rw [ite_eq_right he]
      have hne : elits[i]! ≠ except := by simpa using he
      exact ih (i + 1) (by omega) _ (h.step hd hb hi hne)

/-! ### The unmarking loop -/

private theorem unmarkKlause_spec : ∀ (i : Nat) (k : Kitten),
    (∀ v : Nat, k.marks[v]! = true → ∃ j, i ≤ j ∧ j < k.klause.size ∧ k.klause[j]!.toNat / 2 = v) →
    ∃ M : Array Bool, k.unmarkKlause i = { k with marks := M } ∧ M.size = k.marks.size ∧
      ∀ v : Nat, M[v]! = false := by
  intro i k
  induction hn : k.klause.size - i generalizing i k with
  | zero =>
    intro h
    rw [unmarkKlause, ite_eq_right (by omega)]
    refine ⟨k.marks, rfl, rfl, fun v => ?_⟩
    cases hv : k.marks[v]!
    · rfl
    · obtain ⟨j, h1, h2, _⟩ := h v hv; omega
  | succ m ih =>
    intro h
    rw [unmarkKlause, ite_eq_left (by omega)]
    obtain ⟨M, e, hs, hM⟩ := ih (i + 1)
      { k with marks := k.marks.set! (k.klause[i]! / 2).toNat false } (by simp only; omega)
      (by
        intro v hv
        change (k.marks.set! (k.klause[i]! / 2).toNat false)[v]! = true at hv
        rw [gs] at hv
        split at hv
        · exact absurd hv (by decide)
        · rename_i hc
          obtain ⟨j, h1, h2, h3⟩ := h v hv
          refine ⟨j, ?_, h2, h3⟩
          rcases Nat.lt_or_ge v k.marks.size with hlt | hge
          · have : j ≠ i := fun e => by
              have e2 : (k.klause[i]! / 2).toNat = v := by rw [toNat_div_two, ← h3, e]
              exact hc ⟨e2, by rw [e2]; exact hlt⟩
            omega
          · rw [getElem!_neg _ _ (by omega)] at hv; exact absurd hv (by decide))
    rw [e]
    exact ⟨M, rfl, by rw [hs]; simp only [Array.size_set!], hM⟩

/-! ### Original clauses -/

/-- The arena after `new_original_klause` with the identifier `id` and the literals `K`. -/
private def oArena (A : Array UInt32) (id : UInt32) (K : Array UInt32) : Array UInt32 :=
  app3 A id (UInt32.ofNat K.size) 0 K

section OArena
variable (ant : Bool) (A : Array UInt32) (id : UInt32) (K : Array UInt32)

private theorem oArena_size : (oArena A id K).size = A.size + 3 + K.size := app3_size _ _ _ _ _

private theorem oArena_lt {i : Nat} (h : i < A.size) : (oArena A id K)[i]! = A[i]! :=
  app3_lt _ _ _ _ _ h

private theorem oArena_size_word : (oArena A id K)[A.size + 1]! = UInt32.ofNat K.size :=
  app3_y _ _ _ _ _

private theorem oArena_flags : (oArena A id K)[A.size + 2]! = 0 := app3_z _ _ _ _ _

private theorem oArena_K {i : Nat} (h : i < K.size) : (oArena A id K)[A.size + 3 + i]! = K[i]! :=
  app3_K _ _ _ _ _ h

private theorem nextK_oArena (hK : K.size < 2 ^ 32) :
    nextK ant (oArena A id K) A.size = (oArena A id K).size := by
  unfold nextK
  rw [oArena_size_word, oArena_flags, oArena_size]
  have h1 : (UInt32.ofNat K.size).toNat = K.size := toNat_ofNat_lt hK
  simp only [h1]
  simp

private theorem parse_oArena (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32) :
    Parse ant (oArena A id K) 0 (starts ant A 0 ++ [A.size]) :=
  hp.extend (by rw [oArena_size]; omega) (fun _ hi => oArena_lt A id K hi)
    (nextK_oArena ant A id K hK)

private theorem starts_oArena (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32) :
    starts ant (oArena A id K) 0 = starts ant A 0 ++ [A.size] :=
  (parse_oArena ant A id K hp hK).eq_starts.symm

private theorem isCl_oArena (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32) (c : Nat) :
    IsCl ant (oArena A id K) c ↔ IsCl ant A c ∨ c = A.size := by
  unfold IsCl; rw [starts_oArena ant A id K hp hK]; simp

private theorem csize_oArena_new (hK : K.size < 2 ^ 32) : csize (oArena A id K) A.size = K.size := by
  unfold csize; rw [oArena_size_word]; exact toNat_ofNat_lt hK

private theorem clit_oArena_new {i : Nat} (hi : i < K.size) :
    clit (oArena A id K) A.size i = K[i]!.toNat := by
  unfold clit; rw [oArena_K A id K hi]

private theorem Ext.oNew (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32) :
    Ext ant A (oArena A id K) := fun c hc => by
  have := IsCl.bounds hp hc
  refine ⟨(isCl_oArena ant A id K hp hK c).mpr (Or.inl hc), ?_, fun i hi => ?_⟩
  · unfold csize; rw [oArena_lt A id K (by omega)]
  · unfold clit; unfold csize at hi this; rw [oArena_lt A id K (by omega)]

private theorem AntOK.oNew (hp : Parse ant A 0 (starts ant A 0)) (hA : AntOK ant A)
    (hK : K.size < 2 ^ 32) : AntOK ant (oArena A id K) := by
  intro ha c hc hfl j hj
  have hcl := isCl_oArena ant A id K hp hK
  rcases (hcl c).mp hc with hc | rfl
  · have hb := IsCl.bounds hp hc
    have hn := nextK_ge ant A c
    rw [oArena_lt A id K (by omega)] at hfl
    rw [oArena_lt A id K (by omega)] at hj
    have hnx : nextK ant A c = c + 3 + csize A c + A[c]!.toNat := by
      unfold nextK csize; subst ha; simp only [Bool.true_and, hfl, ↓reduceIte]
    have hpos : c + 3 + csize A c + j < A.size := by omega
    have e1 : csize (oArena A id K) c = csize A c := by
      unfold csize; rw [oArena_lt A id K (by omega)]
    rw [e1, oArena_lt A id K hpos]
    obtain ⟨h1, h2⟩ := hA ha c hc hfl j hj
    exact ⟨(hcl _).mpr (Or.inl h1), h2⟩
  · rw [oArena_flags] at hfl
    exact absurd hfl (by decide)

end OArena

/-- The state of `new_original_klause` before `connect_new_klause`. -/
private def oState (k : Kitten) (id : UInt32) : Kitten :=
  { k with kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 },
           klauses := oArena k.klauses id k.klause }

private theorem newOriginalKlause_eq (k : Kitten) (id : UInt32) (hlt : k.klauses.size < MAX_REF)
    (hKs : k.klause.size < 2 ^ 32) :
    k.newOriginalKlause id =
      { k with kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 },
               klauses := oArena k.klauses id k.klause,
               inconsistent := if k.klause.size = 0 ∧ k.inconsistent = INVALID then
                 UInt32.ofNat k.klauses.size else k.inconsistent,
               units := if k.klause.size = 1 then k.units.push (UInt32.ofNat k.klauses.size)
                 else k.units,
               watches := cW k.watches (oArena k.klauses id k.klause) k.klause.size
                 (UInt32.ofNat k.klauses.size),
               endOriginalRef := (oArena k.klauses id k.klause).size } := by
  have e0 : UInt32.ofNat k.klause.size = 0 ↔ k.klause.size = 0 :=
    ofNat_eq_iff (m := 0) hKs (by decide)
  have e1 : UInt32.ofNat k.klause.size = 1 ↔ k.klause.size = 1 :=
    ofNat_eq_iff (m := 1) hKs (by decide)
  have hk : (oState k id).ksize (UInt32.ofNat k.klauses.size).toNat = UInt32.ofNat k.klause.size := by
    rw [toNat_ofNat_lt (by unfold MAX_REF at hlt; omega)]
    unfold ksize oState; exact oArena_size_word _ _ _
  have e : k.newOriginalKlause id =
      { (oState k id).connectNewKlause (UInt32.ofNat k.klauses.size) with
        endOriginalRef := ((oState k id).connectNewKlause (UInt32.ofNat k.klauses.size)).klauses.size } := by
    unfold newOriginalKlause newReference
    rw [ite_eq_right (by omega)]
    rfl
  rw [e, connectNewKlause_eta, connectNewKlause_inconsistent, connectNewKlause_units,
    connectNewKlause_watches, hk]
  simp only [e0, e1]
  rfl

private theorem wlOf_newOriginal (k : Kitten) (id : UInt32) (hlt : k.klauses.size < MAX_REF)
    (hKs : k.klause.size < 2 ^ 32)
    (hK : ∀ i, i < k.klause.size → k.klause[i]!.toNat < k.watches.size) :
    wlOf (k.newOriginalKlause id) =
      addW (wlOf k) (oArena k.klauses id k.klause) k.klause (UInt32.ofNat k.klauses.size) := by
  rw [newOriginalKlause_eq k id hlt hKs]
  have href : (UInt32.ofNat k.klauses.size).toNat = k.klauses.size :=
    toNat_ofNat_lt (by unfold MAX_REF at hlt; omega)
  funext l
  unfold wlOf addW
  dsimp only
  unfold cW
  by_cases h2 : 2 ≤ k.klause.size
  · rw [ite_eq_left h2]
    rw [ite_eq_right (by omega), href,
      oArena_K _ _ _ (show 0 < k.klause.size by omega),
      oArena_K _ _ _ (show 1 < k.klause.size by omega)]
    have h0 := hK 0 (by omega)
    have h1 := hK 1 (by omega)
    rw [gmodify, gmodify, gmodify]
    simp only [Array.size_modify]
    by_cases e0 : k.klause[0]!.toNat = l <;> by_cases e1 : k.klause[1]!.toNat = l
    · subst e0
      simp [e1, h0]
    · subst e0
      simp [e1, Ne.symm e1, h0]
    · subst e1
      simp [e0, Ne.symm e0, h1]
    · simp [e0, e1, Ne.symm e0, Ne.symm e1]
  · rw [ite_eq_right h2, ite_eq_left (by omega)]

/-- `new_original_klause` keeps the structural invariant (for literals of distinct variables
  below `lits`); the watch lists get the watches of the new clause. -/
private theorem KSb.newOriginal {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) (id : UInt32)
    (hlt : k.klauses.size < MAX_REF)
    (hK : ∀ i, i < k.klause.size → k.klause[i]!.toNat < k.lits)
    (hKd : ∀ i j, i < k.klause.size → j < k.klause.size → i ≠ j →
      k.klause[i]!.toNat / 2 ≠ k.klause[j]!.toNat / 2)
    (hKs : k.klause.size < 2 ^ 32) (hf : k.failing = INVALID) :
    KSb (k.newOriginalKlause id)
      (addW wl (oArena k.klauses id k.klause) k.klause (UInt32.ofNat k.klauses.size)) := by
  have hp := h.arena.parse
  have href : (UInt32.ofNat k.klauses.size).toNat = k.klauses.size :=
    toNat_ofNat_lt (by unfold MAX_REF at hlt; omega)
  have hext := Ext.oNew k.antecedents k.klauses id k.klause hp hKs
  have hcl := isCl_oArena k.antecedents k.klauses id k.klause hp hKs
  have hcs := csize_oArena_new k.klauses id k.klause hKs
  have hold : ∀ c, IsCl k.antecedents k.klauses c → c < k.klauses.size := fun c hc =>
    (IsCl.bounds hp hc).1
  have hKw : ∀ i, i < k.klause.size →
      (oArena k.klauses id k.klause)[k.klauses.size + 3 + i]! = k.klause[i]! :=
    fun i hi => oArena_K _ _ _ hi
  have hsw := oArena_size_word k.klauses id k.klause
  have hfl := oArena_flags k.klauses id k.klause
  have hlt' : ∀ i, i < k.klauses.size → (oArena k.klauses id k.klause)[i]! = k.klauses[i]! :=
    fun i hi => oArena_lt _ _ _ hi
  rw [newOriginalKlause_eq k id hlt hKs]
  generalize hA' : oArena k.klauses id k.klause = A' at *
  have hnew : IsCl k.antecedents A' k.klauses.size := (hcl _).mpr (Or.inr rfl)
  refine
    { size_even := h.size_even, lits_le := h.lits_le, lits_eq := h.lits_eq,
      values_size := h.values_size, failed_size := h.failed_size,
      watches_size := (cW_size _ _ _ _).trans h.watches_size,
      marks_size := h.marks_size, phases_size := h.phases_size, levels_size := h.levels_size,
      reasons_size := h.reasons_size, lnext_size := h.lnext_size, lprev_size := h.lprev_size,
      lstamp_size := h.lstamp_size, imports := h.imports, esize := h.esize, vals := h.vals,
      phases := h.phases, arena := ?_, watch := ?_, units := ?_, learned := ?_,
      endOrig := Or.inr rfl, inc := ?_, failing := Or.inl hf, assumptions := h.assumptions,
      assumptions_size := h.assumptions_size, status := h.status, status_flag := h.status_flag,
      propagated := h.propagated, trail_lt := h.trail_lt, trail_bound := h.trail_bound }
  · -- arena
    show ArenaP k.antecedents A' k.lits
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hA', starts_oArena _ _ _ _ hp hKs]
      exact parse_oArena _ _ _ _ hp hKs
    · intro c hc
      rcases (hcl c).mp hc with hc | rfl
      · exact h.arena.ref_lt c hc
      · exact hlt
    · intro c hc i hi
      rcases (hcl c).mp hc with hc | rfl
      · obtain ⟨_, e2, e3⟩ := hext c hc
        rw [e3 i (e2 ▸ hi)]; exact h.arena.lit_lt c hc i (e2 ▸ hi)
      · rw [hcs] at hi; rw [← hA', clit_oArena_new _ _ _ hi]; exact hK i hi
    · intro c hc i j hi hj hij
      rcases (hcl c).mp hc with hc | rfl
      · obtain ⟨_, e2, e3⟩ := hext c hc
        rw [e3 i (e2 ▸ hi), e3 j (e2 ▸ hj)]
        exact h.arena.distinct c hc i j (e2 ▸ hi) (e2 ▸ hj) hij
      · rw [hcs] at hi hj
        rw [← hA', clit_oArena_new _ _ _ hi, clit_oArena_new _ _ _ hj]
        exact hKd i j hi hj hij
  · -- watches
    show WatchP k.antecedents A' (addW wl A' k.klause (UInt32.ofNat k.klauses.size))
    have hw0 : ∀ i j, i < k.klause.size → j < k.klause.size → i ≠ j → i < 2 → j < 2 →
        WatchOK k.antecedents A' k.klause[i]!.toNat
          (katchOf A' k.klause[i]! (UInt32.ofNat k.klauses.size).toNat
            (UInt32.ofNat k.klauses.size)) := by
      intro i j hi hj hij hi2 hj2
      have h2 : 2 ≤ k.klause.size := by omega
      have hb : (katchOf A' k.klause[i]! (UInt32.ofNat k.klauses.size).toNat
          (UInt32.ofNat k.klauses.size)).blit.toNat = k.klause[j]!.toNat := by
        unfold katchOf; dsimp only
        rw [href, hKw 0 (by omega), hKw 1 (by omega), UInt32.toNat_xor, UInt32.toNat_xor]
        rcases (by omega : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact nxor_cancel_left _ _
        · exact nxor_cancel_right _ _
      refine ⟨by unfold katchOf; dsimp only; rw [href]; exact hnew, ?_, ?_, ?_, ?_, ?_⟩
      · unfold katchOf; dsimp only; rw [href, hcs]; exact h2
      · unfold katchOf; dsimp only; rw [href, ← hA', clit_oArena_new _ _ _ (by omega),
          clit_oArena_new _ _ _ (by omega)]
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [hb]
        refine ⟨j, ?_, ?_⟩
        · unfold katchOf; dsimp only; rw [href, hcs]; exact hj
        · unfold katchOf; dsimp only; rw [href, ← hA', clit_oArena_new _ _ _ hj]
      · rw [hb]; intro e; exact hKd j i hj hi (Ne.symm hij) (by rw [e])
      · unfold katchOf; dsimp only; rw [href, hcs, hsw]
        constructor
        · intro e; have := (ofNat_eq_iff hKs (by decide : 2 < 2 ^ 32)).mp (by simpa using e); exact this
        · intro e; simp [e]
    have hrefne : ∀ l, ∀ w ∈ wl l, w.ref ≠ UInt32.ofNat k.klauses.size := by
      intro l w hw e
      have := hold _ (h.watch.ok l w hw).cl
      rw [e, href] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · intro l w hw
      unfold addW at hw
      split at hw
      · rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact (h.watch.ok l w hw).ext hext
          · split at hw
            · rename_i hl; simp at hw; subst hw; subst hl
              exact hw0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
            · simp at hw
        · split at hw
          · rename_i hl; simp at hw; subst hw; subst hl
            exact hw0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
          · simp at hw
      · exact (h.watch.ok l w hw).ext hext
    · intro l
      unfold addW
      split
      · rename_i h2
        have hne : ¬ (l = k.klause[0]!.toNat ∧ l = k.klause[1]!.toNat) := by
          intro ⟨e1, e2⟩; exact hKd 0 1 (by omega) (by omega) (by omega) (by rw [← e1, ← e2])
        simp only [List.map_append]
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨h.watch.nodup l, ?_, ?_⟩, ?_, ?_⟩
        · split <;> simp
        · intro a ha b hb
          split at hb
          · simp [katchOf] at hb; subst hb
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
            exact hrefne l w hw
          · simp at hb
        · split <;> simp
        · intro a ha b hb
          split at hb
          · simp [katchOf] at hb; subst hb
            rcases List.mem_append.mp ha with ha | ha
            · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
              exact hrefne l w hw
            · split at ha
              · rename_i e1 e2; exact absurd ⟨e2, e1⟩ hne
              · simp at ha
          · simp at hb
      · exact h.watch.nodup l
    · intro c hc h2
      have hsub : ∀ l, ∀ w ∈ wl l, w ∈ addW wl A' k.klause (UInt32.ofNat k.klauses.size) l := by
        intro l w hw; unfold addW; split
        · exact List.mem_append_left _ (List.mem_append_left _ hw)
        · exact hw
      rcases (hcl c).mp hc with hc | rfl
      · obtain ⟨_, e2, e3⟩ := hext c hc
        obtain ⟨⟨w0, m0, r0⟩, ⟨w1, m1, r1⟩⟩ := h.watch.complete c hc (e2 ▸ h2)
        rw [e3 0 (by rw [← e2]; omega), e3 1 (by rw [← e2]; omega)]
        exact ⟨⟨w0, hsub _ w0 m0, r0⟩, ⟨w1, hsub _ w1 m1, r1⟩⟩
      · rw [hcs] at h2
        rw [← hA', clit_oArena_new _ _ _ (by omega), clit_oArena_new _ _ _ (by omega), hA']
        refine ⟨⟨katchOf A' k.klause[0]! (UInt32.ofNat k.klauses.size).toNat
            (UInt32.ofNat k.klauses.size), ?_, href⟩,
          ⟨katchOf A' k.klause[1]! (UInt32.ofNat k.klauses.size).toNat
            (UInt32.ofNat k.klauses.size), ?_, href⟩⟩
        · unfold addW; rw [ite_eq_left h2]
          exact List.mem_append_left _ (List.mem_append_right _ (by rw [ite_eq_left rfl]; simp [katchOf]))
        · unfold addW; rw [ite_eq_left h2]
          exact List.mem_append_right _ (by rw [ite_eq_left rfl]; simp [katchOf])
  · -- units
    show UnitsP k.antecedents A' (if k.klause.size = 1 then k.units.push (UInt32.ofNat k.klauses.size)
      else k.units).toList
    constructor
    · intro u hu
      have hu' : u ∈ k.units.toList ∨ (k.klause.size = 1 ∧ u = UInt32.ofNat k.klauses.size) := by
        split at hu
        · simp at hu; rcases hu with hu | hu
          · exact Or.inl (by simpa using hu)
          · exact Or.inr ⟨by assumption, hu⟩
        · exact Or.inl hu
      rcases hu' with hu | ⟨h1, rfl⟩
      · obtain ⟨m1, m2⟩ := h.units.mem u hu
        obtain ⟨e1, e2, _⟩ := hext _ m1
        exact ⟨e1, e2.trans m2⟩
      · rw [href]; exact ⟨hnew, hcs.trans h1⟩
    · intro c hc hs
      rcases (hcl c).mp hc with hc | rfl
      · obtain ⟨_, e2, _⟩ := hext c hc
        obtain ⟨u, hu, hu2⟩ := h.units.complete c hc (e2 ▸ hs)
        refine ⟨u, ?_, hu2⟩
        split
        · simp; exact Or.inl (by simpa using hu)
        · exact hu
      · rw [hcs] at hs
        refine ⟨UInt32.ofNat k.klauses.size, ?_, href⟩
        rw [ite_eq_left hs]; simp
  · -- learned
    intro hl c hc
    show (A'[c + 2]! &&& LEARNED_FLAG != 0) = false
    rcases (hcl c).mp hc with hc | rfl
    · have := IsCl.bounds hp hc
      have := nextK_ge k.antecedents k.klauses c
      rw [hlt' _ (by omega)]
      exact h.learned hl c hc
    · rw [hfl]; decide
  · show (if k.klause.size = 0 ∧ k.inconsistent = INVALID then UInt32.ofNat k.klauses.size
        else k.inconsistent) = INVALID ∨ IsCl k.antecedents A'
        (if k.klause.size = 0 ∧ k.inconsistent = INVALID then UInt32.ofNat k.klauses.size
          else k.inconsistent).toNat
    split
    · exact Or.inr (by rw [href]; exact hnew)
    · rcases h.inc with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ((hcl _).mpr (Or.inl h1))

private theorem klause_size_le {k : Kitten} (h : KSb k (wlOf k))
    (hK : ∀ i, i < k.klause.size → k.klause[i]!.toNat < k.lits)
    (hKd : ∀ i j, i < k.klause.size → j < k.klause.size → i ≠ j →
      k.klause[i]!.toNat / 2 ≠ k.klause[j]!.toNat / 2) : k.klause.size < 2 ^ 32 := by
  have hnd := nodup_map_range (n := k.klause.size) (f := fun i => k.klause[i]!.toNat / 2)
    (fun i j hi hj e => Classical.byContradiction fun hij => hKd i j hi hj hij e)
  have hl := nodup_length_le hnd (n := k.lits / 2) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := hK i (List.mem_range.mp hi)
    have := h.lits_eq
    omega)
  have := h.lits_le_pow
  simp only [List.length_map, List.length_range] at hl
  omega

/-- `new_original_klause` keeps the invariant. -/
private theorem newOriginal_inv {k : Kitten} (h : KSb k (wlOf k)) (hs : k.status = 0)
    (hf : k.failing = INVALID) (hkw : k.outOfResources = false → KW k) (id : UInt32)
    (hK : ∀ i, i < k.klause.size → k.klause[i]!.toNat < k.lits)
    (hKd : ∀ i j, i < k.klause.size → j < k.klause.size → i ≠ j →
      k.klause[i]!.toNat / 2 ≠ k.klause[j]!.toNat / 2) :
    KSb (k.newOriginalKlause id) (wlOf (k.newOriginalKlause id)) ∧
      (k.newOriginalKlause id).status = 0 ∧ (k.newOriginalKlause id).failing = INVALID ∧
      ((k.newOriginalKlause id).outOfResources = false → KW (k.newOriginalKlause id)) ∧
      (k.newOriginalKlause id).marks = k.marks ∧ (k.newOriginalKlause id).analyzed = k.analyzed ∧
      (k.newOriginalKlause id).resolved = k.resolved ∧ (k.newOriginalKlause id).evars = k.evars ∧
      (k.newOriginalKlause id).imports = k.imports := by
  have hKs := klause_size_le h hK hKd
  by_cases hge : k.klauses.size ≥ MAX_REF
  · have e : k.newOriginalKlause id = { k with outOfResources := true } := by
      unfold newOriginalKlause; rw [ite_eq_left hge]
    rw [e]
    exact ⟨{ h with status_flag := fun hne => absurd hs hne, failing := Or.inl hf }, hs, hf,
      fun h1 => (nomatch h1), rfl, rfl, rfl, rfl, rfl⟩
  · have hlt : k.klauses.size < MAX_REF := by omega
    have hp := h.arena.parse
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [wlOf_newOriginal k id hlt hKs (fun i hi => by
        have := hK i hi; have := h.lits_le; rw [h.watches_size]; omega)]
      exact h.newOriginal id hlt hK hKd hKs hf
    all_goals rw [newOriginalKlause_eq k id hlt hKs]
    · exact hs
    · exact hf
    · intro hf'
      have hw := hkw hf'
      refine hw.ext rfl rfl rfl rfl rfl rfl hw.qok (fun u hu => ?_) rfl
        (Ext.oNew k.antecedents k.klauses id k.klause hp hKs)
        (AntOK.oNew k.antecedents k.klauses id k.klause hp hw.ant hKs)
      show u ∈ (if k.klause.size = 1 then k.units.push (UInt32.ofNat k.klauses.size) else k.units)
      split
      · exact Array.mem_push_of_mem _ hu
      · exact hu

/-! ### The API: adding a clause and an assumption -/

/-- Adding a clause (`kitten_clause_with_id_and_exception`) keeps the invariant: the literals
  other than `except` are imported and the clause is added as an original clause. The imports
  beyond `evars` are zero (the external arrays are zero-initialized and only written below
  `evars`). -/
theorem KInv.addClause {k : Kitten} (h : KInv k) (hs : k.status = 0)
    (hz : ∀ e, k.evars ≤ e → k.imports[e]! = 0) (id : UInt32)
    (elits : Array UInt32) (except : UInt32) (hd : DistinctVars elits except)
    (hb : ExtLitsOK elits except) :
    KInv { ((k.importClause elits except 0).unmarkKlause 0).newOriginalKlause id with klause := #[] } ∧
      ({ ((k.importClause elits except 0).unmarkKlause 0).newOriginalKlause id with
        klause := #[] } : Kitten).status = 0 ∧
      (∀ e, ({ ((k.importClause elits except 0).unmarkKlause 0).newOriginalKlause id with
        klause := #[] } : Kitten).evars ≤ e →
        ({ ((k.importClause elits except 0).unmarkKlause 0).newOriginalKlause id with
          klause := #[] } : Kitten).imports[e]! = 0) := by
  obtain ⟨hK, hfail, hkw⟩ := h
  have h0 : ImpInv elits except 0 k := by
    refine ⟨hK.toKSb, hz, hs, hfail hs, hkw, hK.analyzed, hK.resolved, ?_, ?_, ?_, ?_⟩
    · intro j hj; rw [hK.klause] at hj; simp at hj
    · intro j1 _ hj1; rw [hK.klause] at hj1; simp at hj1
    · intro j hj; rw [hK.klause] at hj; simp at hj
    · intro v hv; rw [hK.marks v] at hv; exact absurd hv (by decide)
  obtain ⟨m, hI⟩ := importClause_inv hd hb 0 k h0
  generalize k.importClause elits except 0 = k1 at hI ⊢
  obtain ⟨M, e, hMs, hM⟩ := unmarkKlause_spec 0 k1 (fun v hv => by
    obtain ⟨j, hj, e⟩ := hI.marks v hv
    exact ⟨j, Nat.zero_le _, hj, e⟩)
  rw [e]
  have hks2 : KSb ({ k1 with marks := M } : Kitten) (wlOf ({ k1 with marks := M } : Kitten)) :=
    { hI.ks with marks_size := by rw [hMs]; exact hI.ks.marks_size }
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := newOriginal_inv hks2 hI.status hI.failing
    (fun hf => { hI.kw hf with }) id
    hI.lit_lt hI.distinct
  generalize ({ k1 with marks := M } : Kitten).newOriginalKlause id = k3 at *
  refine ⟨⟨?_, fun _ => b3, fun hf => { b4 hf with }⟩, b2, ?_⟩
  · refine
      { toKSb := { b1 with }
        marks := fun v => ?_
        analyzed := b6.trans hI.analyzed
        resolved := b7.trans hI.resolved
        klause := rfl }
    show k3.marks[v]! = false
    rw [b5]; exact hM v
  · intro e he; show k3.imports[e]! = 0; rw [b9]; exact hI.hz e (by rw [← b8]; exact he)

/-- Adding an assumption (`kitten_assume`, after its `INVALID_API_USAGE` checks) keeps the
  invariant. -/
theorem KInv.assumeTail {k : Kitten} (h : KInv k) (hs : k.status = 0)
    (hz : ∀ e, k.evars ≤ e → k.imports[e]! = 0) (elit : UInt32)
    (ha : k.assumptions.size + 1 < 2 ^ 31) (hb : ExtLitOK elit) :
    KInv { (k.importLiteral elit).2 with
      assumptions := (k.importLiteral elit).2.assumptions.push (k.importLiteral elit).1 } ∧
      ({ (k.importLiteral elit).2 with
        assumptions := (k.importLiteral elit).2.assumptions.push (k.importLiteral elit).1 } :
        Kitten).status = 0 ∧
      (∀ e, ({ (k.importLiteral elit).2 with
        assumptions := (k.importLiteral elit).2.assumptions.push (k.importLiteral elit).1 } :
        Kitten).evars ≤ e →
        ({ (k.importLiteral elit).2 with
          assumptions := (k.importLiteral elit).2.assumptions.push (k.importLiteral elit).1 } :
          Kitten).imports[e]! = 0) := by
  obtain ⟨hK, hfail, hkw⟩ := h
  obtain ⟨a1, a2, a3, a4, _, _, _, a8, a9, a10, a11, a12, a13, a14⟩ :=
    importLiteral_spec hK.toKSb hz hs hkw elit hb
  generalize k.importLiteral elit = r at *
  obtain ⟨ilit, k1⟩ := r
  dsimp only at *
  have hf1 : k1.failing = INVALID := a13.trans (hfail hs)
  refine ⟨⟨?_, fun _ => hf1, fun hf => { a3 hf with }⟩, a12.trans hs, a2⟩
  refine
    { toKSb := { a1 with assumptions := ?_, assumptions_size := ?_, failing := Or.inl hf1 }
      marks := ?_
      analyzed := a10.trans hK.analyzed
      resolved := a11.trans hK.resolved
      klause := a9.trans hK.klause }
  · intro a hmem
    rcases Array.mem_push.mp hmem with hmem | rfl
    · exact a1.assumptions a hmem
    · exact a4
  · simp only [Array.size_push, a14]; exact ha
  · intro v
    show k1.marks[v]! = false
    cases hv : k1.marks[v]!
    · rfl
    · have := a8 v hv; rw [hK.marks v] at this; exact absurd this (by decide)

end Kitten
end LeanKissat
