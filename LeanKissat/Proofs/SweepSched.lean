import LeanKissat.Search.Sweep
import LeanKissat.Proofs.Decide
import LeanKissat.Proofs.Walk
import LeanKissat.Proofs.RedFlush
import LeanKissat.Proofs.ElimVarSpec
import LeanKissat.Proofs.RadixNodup

/-!
# The sweeper along `kissat_sweep`

The sweeper part of the invariant of the main loop of `kissat_sweep` (`SwJ`): the schedule is a
doubly linked list, the representatives are consistent, and between two rounds the environment,
the backbone and the partition are empty and the kitten is cleared with the ticks limit of the
sweeper. A round makes `sweepMeasure` decrease: it dequeues a variable, and each equivalence makes
a representative variable a non-representative one and schedules at most one variable.

For the soundness proof, the representatives only get lost along a round (`RootMono`), and the
literals of the partition are representatives (`PartRoots`).
-/

namespace LeanKissat
namespace Solver

open Sweep

/-! ### The schedule as a list -/

/-- The successor of `x` in the list `L` (`INVALID_IDX` after the last element and for
  non-members). -/
def succIn : List UInt32 → UInt32 → UInt32
  | a :: b :: l, x => if a = x then b else succIn (b :: l) x
  | _, _ => INVALID_IDX

theorem succIn_cons_ne {a x : UInt32} (l : List UInt32) (h : a ≠ x) : succIn (a :: l) x = succIn l x := by
  cases l with
  | nil => rfl
  | cons b l => simp [succIn, h]

theorem succIn_cons_self (a : UInt32) (l : List UInt32) : succIn (a :: l) a = l.headD INVALID_IDX := by
  cases l with
  | nil => rfl
  | cons b l => simp [succIn]

theorem succIn_not_mem {x : UInt32} : ∀ {l : List UInt32}, x ∉ l → succIn l x = INVALID_IDX
  | [], _ => rfl
  | a :: l, h => by
    rw [succIn_cons_ne l (fun e => h (by subst e; exact List.mem_cons_self ..))]
    exact succIn_not_mem (fun hm => h (List.mem_cons_of_mem _ hm))

theorem succIn_append_right {x : UInt32} (B : List UInt32) : ∀ {A : List UInt32}, x ∉ A →
    succIn (A ++ B) x = succIn B x
  | [], _ => rfl
  | a :: A, h => by
    rw [List.cons_append, succIn_cons_ne _ (fun e => h (by subst e; exact List.mem_cons_self ..))]
    exact succIn_append_right B (fun hm => h (List.mem_cons_of_mem _ hm))

theorem succIn_append_left {x : UInt32} (B : List UInt32) (hB : x ∉ B) : ∀ {A : List UInt32},
    A.getLast? ≠ some x → succIn (A ++ B) x = succIn A x
  | [], _ => by rw [List.nil_append, succIn_not_mem hB]; rfl
  | [a], h => by
    have ha : a ≠ x := fun e => h (by rw [e]; rfl)
    rw [List.singleton_append, succIn_cons_ne _ ha, succIn_not_mem hB]; rfl
  | a :: b :: A, h => by
    rw [List.cons_append, List.cons_append]
    show (if a = x then b else succIn (b :: (A ++ B)) x) = (if a = x then b else succIn (b :: A) x)
    rw [← List.cons_append, succIn_append_left B hB (A := b :: A) (by rwa [List.getLast?_cons_cons] at h)]

theorem succIn_mid {x : UInt32} (A B : List UInt32) (hA : x ∉ A) : succIn (A ++ x :: B) x = B.headD INVALID_IDX := by
  rw [succIn_append_right _ hA, succIn_cons_self]

/-- The schedule of the sweeper is the doubly linked list `L` of distinct variables below `V`
  (from `first` along `next`, from `last` along `prev`); the other variables are unlinked. -/
structure SchedL (V : Nat) (sw : Sweeper) (L : List UInt32) : Prop where
  nodup : L.Nodup
  lt : ∀ x ∈ L, x.toNat < V
  vb : V < 2 ^ 31
  psz : sw.prev.size = V
  nsz : sw.next.size = V
  first : sw.first = L.headD INVALID_IDX
  last : sw.last = L.reverse.headD INVALID_IDX
  next : ∀ x : UInt32, x.toNat < V → sw.next[x.toNat]! = succIn L x
  prev : ∀ x : UInt32, x.toNat < V → sw.prev[x.toNat]! = succIn L.reverse x

theorem invalid_idx_toNat : INVALID_IDX.toNat = 2 ^ 32 - 1 := rfl

theorem ne_invalid_of_lt {x : UInt32} {V : Nat} (h : x.toNat < V) (hv : V < 2 ^ 31) : x ≠ INVALID_IDX := by
  intro e; rw [e, invalid_idx_toNat] at h; omega

theorem SchedL.ne {V : Nat} {sw : Sweeper} {L : List UInt32} (h : SchedL V sw L) {x : UInt32} (hx : x ∈ L) :
    x ≠ INVALID_IDX := ne_invalid_of_lt (h.lt x hx) h.vb

/-- Writing at a variable below the size. -/
theorem sched_gset (a : Array UInt32) (i x : UInt32) (v : UInt32) (hi : i.toNat < a.size) :
    (a.set! i.toNat v)[x.toNat]! = if i = x then v else a[x.toNat]! := by
  rw [get!_set!]
  by_cases e : i = x
  · subst e; simp [hi]
  · have : ¬ (i.toNat = x.toNat ∧ i.toNat < a.size) := fun h => e (UInt32.toNat_inj.mp h.1)
    rw [ite_eq_right this, ite_eq_right e]

theorem nextScheduled_eq (sw : Sweeper) :
    ∃ p n f l, (nextScheduled sw).2 = { sw with prev := p, next := n, first := f, last := l } := by
  unfold nextScheduled
  dsimp only
  split
  · exact ⟨_, _, _, _, rfl⟩
  · split
    · exact ⟨_, _, _, _, rfl⟩
    · exact ⟨_, _, _, _, rfl⟩

theorem reverse_snoc_headD (A : List UInt32) (x : UInt32) : (A ++ [x]).reverse.headD INVALID_IDX = x := by
  simp

/-- `next_scheduled` dequeues the last scheduled variable. -/
theorem nextScheduled_sched {V : Nat} {sw : Sweeper} {L : List UInt32} (h : SchedL V sw L)
    (hn : (nextScheduled sw).1 ≠ INVALID_IDX) :
    ∃ A, L = A ++ [(nextScheduled sw).1] ∧ SchedL V (nextScheduled sw).2 A := by
  rcases eq_nil_or_snoc L with rfl | ⟨A, r, rfl⟩
  · exfalso; apply hn; unfold nextScheduled; rw [h.last]; rfl
  have hl : sw.last = r := by rw [h.last, reverse_snoc_headD]
  have hr : r ≠ INVALID_IDX := h.ne (by simp)
  have hrV : r.toNat < V := h.lt r (by simp)
  have hnd := h.nodup
  have hrA : r ∉ A := by
    intro hm; rw [List.nodup_append] at hnd; exact hnd.2.2 r hm r (by simp) rfl
  have hpv : sw.prev[r.toNat]! = A.reverse.headD INVALID_IDX := by
    rw [h.prev r hrV, List.reverse_append]; exact succIn_cons_self _ _
  have hAlt : ∀ x ∈ A, x.toNat < V := fun x hx => h.lt x (by simp [hx])
  rcases eq_nil_or_snoc A with rfl | ⟨A0, p, rfl⟩
  · have e : nextScheduled sw =
        (r, { sw with prev := sw.prev.set! r.toNat INVALID_IDX, first := INVALID_IDX, last := INVALID_IDX }) := by
      unfold nextScheduled; simp [hl, hr, hpv]
    rw [e]
    refine ⟨[], rfl, List.nodup_nil, fun x hx => absurd hx List.not_mem_nil, h.vb, by simp [h.psz], h.nsz, rfl, rfl,
      fun x hx => ?_, fun x hx => ?_⟩
    · show sw.next[x.toNat]! = _; rw [h.next x hx]; rfl
    · show (sw.prev.set! r.toNat INVALID_IDX)[x.toNat]! = _
      rw [sched_gset _ _ _ _ (by rw [h.psz]; exact hrV)]
      split
      · rfl
      · rw [h.prev x hx]; rfl
  · have hpne : p ≠ INVALID_IDX := h.ne (by simp)
    have hpV : p.toNat < V := hAlt p (by simp)
    have hpv' : sw.prev[r.toNat]! = p := by rw [hpv, reverse_snoc_headD]
    have e : nextScheduled sw =
        (r, { sw with prev := sw.prev.set! r.toNat INVALID_IDX, next := sw.next.set! p.toNat INVALID_IDX, last := p }) := by
      unfold nextScheduled; simp [hl, hr, hpv', hpne]
    rw [e]
    have hpr : p ≠ r := fun e' => hrA (by rw [← e']; simp)
    have hpA0 : p ∉ A0 := by
      have := List.nodup_append.mp (List.nodup_append.mp hnd).1
      intro hm; exact this.2.2 p hm p (by simp) rfl
    refine ⟨A0 ++ [p], rfl, (List.nodup_append.mp hnd).1, hAlt, h.vb, by simp [h.psz], by simp [h.nsz], ?_,
      by simp, fun x hx => ?_, fun x hx => ?_⟩
    · show sw.first = _; rw [h.first]
      cases A0 <;> rfl
    · show (sw.next.set! p.toNat INVALID_IDX)[x.toNat]! = _
      rw [sched_gset _ _ _ _ (by rw [h.nsz]; exact hpV)]
      split
      · rename_i hx'; subst hx'; rw [succIn_mid _ _ hpA0]; rfl
      · rename_i hx'
        rw [h.next x hx]
        by_cases hxr : x = r
        · subst hxr
          rw [succIn_append_right _ hrA, succIn_not_mem hrA]; rfl
        · rw [succIn_append_left _ (by simpa using hxr) (by simpa using hx')]
    · show (sw.prev.set! r.toNat INVALID_IDX)[x.toNat]! = _
      rw [sched_gset _ _ _ _ (by rw [h.psz]; exact hrV)]
      split
      · rename_i hx'; subst hx'; rw [succIn_not_mem (by simp at hrA ⊢; exact ⟨hrA.2, hrA.1⟩)]
      · rename_i hx'
        rw [h.prev x hx, List.reverse_append, List.reverse_singleton, List.singleton_append,
          succIn_cons_ne _ hx']

theorem scheduleInner_eq (s : Solver) (sw : Sweeper) (idx : UInt32) :
    ∃ p n f l, scheduleInner s sw idx = { sw with prev := p, next := n, first := f, last := l } := by
  unfold scheduleInner
  dsimp only
  split
  · exact ⟨_, _, _, _, rfl⟩
  split
  · split <;> split <;> exact ⟨_, _, _, _, rfl⟩
  split
  · split <;> exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩

theorem nodup_mid {A B : List UInt32} {x : UInt32} (h : (A ++ x :: B).Nodup) : x ∉ A ∧ x ∉ B := by
  rw [List.nodup_append] at h
  refine ⟨fun hm => h.2.2 x hm x (by simp) rfl, fun hm => ?_⟩
  exact (List.nodup_cons.mp h.2.1).1 hm

theorem headD_mem {L : List UInt32} (h : L ≠ []) : L.headD INVALID_IDX ∈ L := by
  cases L with
  | nil => exact absurd rfl h
  | cons a L => simp

theorem reverse_headD_mem {L : List UInt32} (h : L ≠ []) : L.reverse.headD INVALID_IDX ∈ L := by
  have := headD_mem (L := L.reverse) (by simpa using h); simpa using this

theorem getLast?_headD {A : List UInt32} {x : UInt32} (h : A.getLast? = some x) :
    A.reverse.headD INVALID_IDX = x := by
  rw [List.headD_eq_head?_getD, List.head?_reverse, h]; rfl

theorem headD_append_cons (X R : List UInt32) (b : UInt32) :
    (X ++ b :: R).headD INVALID_IDX = (X ++ [b]).headD INVALID_IDX := by
  cases X <;> rfl

theorem mem_of_succIn {L : List UInt32} {x : UInt32} (h : succIn L x ≠ INVALID_IDX) : x ∈ L :=
  Classical.byContradiction fun hm => h (succIn_not_mem hm)

/-- `schedule_inner` of a variable at the end of the schedule. -/
theorem scheduleInner_sched {V : Nat} {sw : Sweeper} {L : List UInt32} (h : SchedL V sw L) (s : Solver)
    (idx : UInt32) (hi : idx.toNat < V) :
    ∃ L', SchedL V (scheduleInner s sw idx) L' ∧ L'.length ≤ L.length + 1 := by
  by_cases ha : s.isActive idx = false
  · refine ⟨L, ?_, Nat.le_succ _⟩
    rw [scheduleInner, ite_eq_left (by simp [ha])]; exact h
  have hidx : idx ≠ INVALID_IDX := ne_invalid_of_lt hi h.vb
  have hnx := h.next idx hi
  have hpx := h.prev idx hi
  by_cases hm : idx ∈ L
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem hm
    obtain ⟨hiA, hiB⟩ := nodup_mid h.nodup
    rw [succIn_mid _ _ hiA] at hnx
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      succIn_mid _ _ (by simpa using hiB)] at hpx
    rcases B with _ | ⟨b, B'⟩
    · -- the last variable stays
      refine ⟨A ++ [idx], ?_, Nat.le_succ _⟩
      have hl : sw.last = idx := by rw [h.last]; simp
      rw [scheduleInner, ite_eq_right (by simpa using ha), ite_eq_right (by simp [hnx]), ite_eq_right (by simp [hl])]
      exact h
    -- a variable inside the schedule moves to its end
    have hb : b ≠ INVALID_IDX := h.ne (by simp)
    have hbV : b.toNat < V := h.lt b (by simp)
    have hnd := h.nodup
    have hAlt : ∀ x ∈ A, x.toNat < V := fun x hx => h.lt x (by simp [hx])
    have hBlt : ∀ x ∈ b :: B', x.toNat < V := fun x hx => h.lt x (by simp [hx])
    have hAB : ∀ x ∈ A, x ∉ b :: B' := by
      intro x hx hx'
      rw [List.nodup_append] at hnd
      exact hnd.2.2 x hx x (List.mem_cons_of_mem _ hx') rfl
    generalize hp : A.reverse.headD INVALID_IDX = p at hpx
    obtain ⟨B0, l, hB⟩ : ∃ B0 l, b :: B' = B0 ++ [l] := by
      rcases eq_nil_or_snoc (b :: B') with e | e
      · exact absurd e (by simp)
      · exact e
    have hl : sw.last = l := by rw [h.last]; simp [hB]
    have hlB : l ∈ b :: B' := by rw [hB]; simp
    have hl0 : l ≠ INVALID_IDX := h.ne (by simp [hlB])
    have hlV : l.toNat < V := hBlt l hlB
    have hli : l ≠ idx := fun e => hiB (e ▸ hlB)
    have e : scheduleInner s sw idx = { sw with
        prev := (sw.prev.set! b.toNat p).set! idx.toNat l,
        next := ((if p = INVALID_IDX then sw.next else sw.next.set! p.toNat b).set! l.toNat idx).set! idx.toNat INVALID_IDX,
        first := if p = INVALID_IDX then b else sw.first, last := idx } := by
      rw [scheduleInner, ite_eq_right (by simpa using ha)]
      simp only [hnx, List.headD_cons, hpx, hl, bne_iff_ne, ne_eq, hb, not_false_eq_true, ite_true, beq_iff_eq, hl0,
        ite_false]
      by_cases hp0 : p = INVALID_IDX <;> simp [hp0, hl0]
    rw [e]
    have hp0 : p = INVALID_IDX ↔ A = [] := by
      constructor
      · intro hp'
        rcases eq_nil_or_snoc A with e' | ⟨A0, q, e'⟩
        · exact e'
        · subst e'; rw [reverse_snoc_headD] at hp; exact absurd (hp.trans hp') (h.ne (by simp))
      · intro e'; subst e'; rw [← hp]; rfl
    have hperm : (A ++ ((b :: B') ++ [idx])).Perm (A ++ idx :: b :: B') :=
      List.Perm.append_left A (List.perm_append_singleton idx (b :: B'))
    have hnd' : (A ++ ((b :: B') ++ [idx])).Nodup := hperm.nodup_iff.mpr hnd
    have hp1 : p ≠ INVALID_IDX → ∃ A0, A = A0 ++ [p] := by
      intro hp'
      rcases eq_nil_or_snoc A with e' | ⟨A0, q, e'⟩
      · exact absurd (hp0.mpr e') hp'
      · subst e'; rw [reverse_snoc_headD] at hp; exact ⟨A0, by rw [hp]⟩
    have hnot : ∀ x, x ∉ A → x ≠ idx → x ∉ b :: B' → x ∉ A ++ idx :: b :: B' := by
      intro x h1 h2 h3 hm'
      simp only [List.mem_append, List.mem_cons] at hm' h3
      rcases hm' with hm' | hm' | hm' | hm'
      · exact h1 hm'
      · exact h2 hm'
      · exact h3 (Or.inl hm')
      · exact h3 (Or.inr hm')
    have hNsz : (if p = INVALID_IDX then sw.next else sw.next.set! p.toNat b).size = V := by
      split <;> simp [h.nsz]
    refine ⟨A ++ ((b :: B') ++ [idx]), ⟨hnd', fun x hx => h.lt x (hperm.mem_iff.mp hx), h.vb, by simp [h.psz],
      by simp only [Array.size_set!, hNsz], ?_, by simp, fun x hx => ?_, fun x hx => ?_⟩, by simp⟩
    · -- first
      show (if p = INVALID_IDX then b else sw.first) = _
      split
      · rename_i hp'; rw [hp0.mp hp']; rfl
      · rename_i hp'
        obtain ⟨A0, rfl⟩ := hp1 hp'
        rw [h.first]; cases A0 <;> rfl
    · -- next
      show ((((if p = INVALID_IDX then sw.next else sw.next.set! p.toNat b).set! l.toNat idx).set!
        idx.toNat INVALID_IDX))[x.toNat]! = _
      rw [sched_gset _ _ _ _ (by simp only [Array.size_set!, hNsz]; exact hi), sched_gset _ _ _ _ (by rw [hNsz]; exact hlV)]
      by_cases hxi : idx = x
      · subst hxi; rw [ite_eq_left rfl, ← List.append_assoc, succIn_mid _ _ (by simp [hiA, hiB])]; rfl
      rw [ite_eq_right hxi]
      by_cases hxl : l = x
      · subst hxl
        rw [ite_eq_left rfl, hB, ← List.append_assoc, ← List.append_assoc, List.append_assoc (A ++ B0),
          List.singleton_append, succIn_mid]
        · rfl
        · intro hm'
          have hnd2 := hnd'; rw [hB, ← List.append_assoc, ← List.append_assoc, List.append_assoc (A ++ B0)] at hnd2
          exact (nodup_mid hnd2).1 hm'
      rw [ite_eq_right hxl]
      have hx0 : (if p = INVALID_IDX then sw.next else sw.next.set! p.toNat b)[x.toNat]! =
          if p = INVALID_IDX then sw.next[x.toNat]! else if p = x then b else sw.next[x.toNat]! := by
        split
        · rfl
        · rename_i hp'
          obtain ⟨A0, rfl⟩ := hp1 hp'
          exact sched_gset _ _ _ _ (by rw [h.nsz]; exact hAlt p (by simp))
      rw [hx0]
      by_cases hxp : p ≠ INVALID_IDX ∧ p = x
      · obtain ⟨hp', rfl⟩ := hxp
        rw [ite_eq_right hp', ite_eq_left rfl]
        obtain ⟨A0, rfl⟩ := hp1 hp'
        rw [List.append_assoc, List.singleton_append, succIn_mid]
        · rfl
        · exact (nodup_mid (by rw [List.append_assoc, List.singleton_append] at hnd'; exact hnd')).1
      have hxp' : p ≠ x := fun e' => hxp ⟨fun e2 => ne_invalid_of_lt hx h.vb (e'.symm.trans e2), e'⟩
      have hsx : sw.next[x.toNat]! = succIn (A ++ idx :: b :: B') x := h.next x hx
      have hrhs : (if p = INVALID_IDX then sw.next[x.toNat]! else if p = x then b else sw.next[x.toNat]!) =
          sw.next[x.toNat]! := by
        repeat' split
        all_goals first | rfl | exact absurd ‹p = x› hxp'
      rw [hrhs, hsx]
      by_cases hxA : x ∈ A
      · have hgl : A.getLast? ≠ some x := fun e' => hxp' ((getLast?_headD e').symm.trans hp |>.symm)
        have hxb' := hAB x hxA
        simp only [List.mem_cons, not_or] at hxb'
        rw [succIn_append_left _ (by simp [Ne.symm hxi, hxb']) hgl,
          succIn_append_left _ (by simp [Ne.symm hxi, hxb']) hgl]
      by_cases hxB : x ∈ b :: B'
      · rw [succIn_append_right _ hxA, succIn_append_right _ hxA, succIn_cons_ne _ hxi,
          succIn_append_left _ (by simpa using Ne.symm hxi)]
        rw [hB, List.getLast?_concat]; simpa using hxl
      · rw [succIn_not_mem (hnot x hxA (Ne.symm hxi) hxB), succIn_not_mem (fun hm' => hnot x hxA (Ne.symm hxi) hxB
          (hperm.mem_iff.mp hm'))]
    · -- prev
      show ((sw.prev.set! b.toNat p).set! idx.toNat l)[x.toNat]! = _
      rw [sched_gset _ _ _ _ (by simp [h.psz]; exact hi), sched_gset _ _ _ _ (by rw [h.psz]; exact hbV)]
      have hrev : (A ++ ((b :: B') ++ [idx])).reverse = idx :: (B'.reverse ++ b :: A.reverse) := by simp
      have hrev0 : (A ++ idx :: b :: B').reverse = B'.reverse ++ b :: idx :: A.reverse := by simp
      rw [hrev]
      have hbB' : b ∉ B'.reverse := by simpa using (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1 |>.2 |>
        List.nodup_cons.mp).1
      by_cases hxi : idx = x
      · subst hxi; rw [ite_eq_left rfl, succIn_cons_self, headD_append_cons]
        have : (B'.reverse ++ [b]) = (b :: B').reverse := by simp
        rw [this, hB, reverse_snoc_headD]
      rw [ite_eq_right hxi, succIn_cons_ne _ hxi]
      by_cases hxb : b = x
      · subst hxb; rw [ite_eq_left rfl, succIn_mid _ _ hbB', hp]
      rw [ite_eq_right hxb, h.prev x hx, hrev0]
      by_cases hxB : x ∈ B'.reverse
      · have hR : x ∉ idx :: A.reverse := by
          simp only [List.mem_cons, List.mem_reverse, not_or]
          exact ⟨Ne.symm hxi, fun hA => hAB x hA (List.mem_cons_of_mem _ (by simpa using hxB))⟩
        have hR' : x ∉ A.reverse := fun hm' => hR (List.mem_cons_of_mem _ hm')
        have hgl : (B'.reverse ++ [b]).getLast? ≠ some x := by
          rw [List.getLast?_concat]; simpa using hxb
        rw [show B'.reverse ++ b :: idx :: A.reverse = (B'.reverse ++ [b]) ++ idx :: A.reverse by simp,
          show B'.reverse ++ b :: A.reverse = (B'.reverse ++ [b]) ++ A.reverse by simp,
          succIn_append_left _ hR hgl, succIn_append_left _ hR' hgl]
      · have hx1 : x ∉ B'.reverse ++ [b] := by simpa [Ne.symm hxb] using hxB
        rw [show B'.reverse ++ b :: idx :: A.reverse = (B'.reverse ++ [b]) ++ idx :: A.reverse by simp,
          show B'.reverse ++ b :: A.reverse = (B'.reverse ++ [b]) ++ A.reverse by simp,
          succIn_append_right _ hx1, succIn_append_right _ hx1, succIn_cons_ne _ hxi]
  · -- a fresh variable
    rw [succIn_not_mem hm] at hnx
    refine ⟨L ++ [idx], ?_, by simp⟩
    have hnd' : (L ++ [idx]).Nodup := List.nodup_append.mpr ⟨h.nodup, by simp,
      fun a ha' c hc e' => by simp at hc; subst hc; subst e'; exact hm ha'⟩
    have hlt' : ∀ x ∈ L ++ [idx], x.toNat < V := fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.lt x hx
      · exact hi
    rcases eq_nil_or_snoc L with rfl | ⟨L0, l, rfl⟩
    · have hl : sw.last = INVALID_IDX := by rw [h.last]; rfl
      have e : scheduleInner s sw idx =
          { sw with first := idx, prev := sw.prev.set! idx.toNat INVALID_IDX, last := idx } := by
        rw [scheduleInner, ite_eq_right (by simpa using ha)]
        simp [hnx, hl, Ne.symm hidx]
      rw [e]
      refine ⟨hnd', hlt', h.vb, by simp [h.psz], h.nsz, rfl, rfl, fun x hx => ?_, fun x hx => ?_⟩
      · show sw.next[x.toNat]! = _; rw [h.next x hx]; rfl
      · show (sw.prev.set! idx.toNat INVALID_IDX)[x.toNat]! = _
        rw [sched_gset _ _ _ _ (by rw [h.psz]; exact hi)]
        split
        · rfl
        · rw [h.prev x hx]; rfl
    · have hl : sw.last = l := by rw [h.last, reverse_snoc_headD]
      have hl0 : l ≠ INVALID_IDX := h.ne (by simp)
      have hlV : l.toNat < V := h.lt l (by simp)
      have hli : l ≠ idx := fun e' => hm (by rw [← e']; simp)
      have e : scheduleInner s sw idx =
          { sw with next := sw.next.set! l.toNat idx, prev := sw.prev.set! idx.toNat l, last := idx } := by
        rw [scheduleInner, ite_eq_right (by simpa using ha)]
        simp [hnx, hl, hli, hl0]
      rw [e]
      have hlL0 : l ∉ L0 := (nodup_mid (B := []) (by simpa using h.nodup)).1
      refine ⟨hnd', hlt', h.vb, by simp [h.psz], by simp [h.nsz], ?_, by simp, fun x hx => ?_, fun x hx => ?_⟩
      · show sw.first = _; rw [h.first]; cases L0 <;> rfl
      · show (sw.next.set! l.toNat idx)[x.toNat]! = _
        rw [sched_gset _ _ _ _ (by rw [h.nsz]; exact hlV)]
        split
        · rename_i hx'; subst hx'
          rw [List.append_assoc, List.singleton_append, succIn_mid _ _ hlL0]; rfl
        · rename_i hx'
          rw [h.next x hx]
          by_cases hxi : x = idx
          · subst hxi; rw [succIn_not_mem hm, succIn_mid _ _ hm]; rfl
          · rw [succIn_append_left (A := L0 ++ [l]) _ (by simpa using hxi) (by simpa using hx')]
      · show (sw.prev.set! idx.toNat l)[x.toNat]! = _
        rw [sched_gset _ _ _ _ (by rw [h.psz]; exact hi), List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        split
        · rename_i hx'; subst hx'; rw [succIn_cons_self]; simp
        · rename_i hx'; rw [succIn_cons_ne _ hx', h.prev x hx]

theorem scheduleOuter_eq (sw : Sweeper) (idx : UInt32) :
    ∃ p n f l, scheduleOuter sw idx = { sw with prev := p, next := n, first := f, last := l } := by
  unfold scheduleOuter
  dsimp only
  split <;> exact ⟨_, _, _, _, rfl⟩

/-- `schedule_outer` of an unscheduled variable at the start of the schedule. -/
theorem scheduleOuter_sched {V : Nat} {sw : Sweeper} {L : List UInt32} (h : SchedL V sw L) (idx : UInt32)
    (hi : idx.toNat < V) (hm : idx ∉ L) : SchedL V (scheduleOuter sw idx) (idx :: L) := by
  have hidx : idx ≠ INVALID_IDX := ne_invalid_of_lt hi h.vb
  have hnd' : (idx :: L).Nodup := List.nodup_cons.mpr ⟨hm, h.nodup⟩
  have hlt' : ∀ x ∈ idx :: L, x.toNat < V := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hi
    · exact h.lt x hx
  rcases L with _ | ⟨f, L0⟩
  · have hf : sw.first = INVALID_IDX := by rw [h.first]; rfl
    have e : scheduleOuter sw idx = { sw with last := idx, next := sw.next.set! idx.toNat INVALID_IDX, first := idx } := by
      unfold scheduleOuter; simp [hf]
    rw [e]
    refine ⟨hnd', hlt', h.vb, h.psz, by simp [h.nsz], rfl, rfl, fun x hx => ?_, fun x hx => ?_⟩
    · show (sw.next.set! idx.toNat INVALID_IDX)[x.toNat]! = _
      rw [sched_gset _ _ _ _ (by rw [h.nsz]; exact hi)]
      split
      · rfl
      · rw [h.next x hx]; rfl
    · show sw.prev[x.toNat]! = _; rw [h.prev x hx]; rfl
  · have hf : sw.first = f := by rw [h.first]; rfl
    have hf0 : f ≠ INVALID_IDX := h.ne (by simp)
    have hfV : f.toNat < V := h.lt f (by simp)
    have hfi : f ≠ idx := fun e' => hm (by rw [← e']; simp)
    have e : scheduleOuter sw idx = { sw with prev := sw.prev.set! f.toNat idx, next := sw.next.set! idx.toNat f, first := idx } := by
      unfold scheduleOuter; simp [hf, hf0]
    rw [e]
    have hfL0 : f ∉ L0 := (List.nodup_cons.mp h.nodup).1
    refine ⟨hnd', hlt', h.vb, by simp [h.psz], by simp [h.nsz], rfl, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · show sw.last = _; rw [h.last]; simp
    · show (sw.next.set! idx.toNat f)[x.toNat]! = _
      rw [sched_gset _ _ _ _ (by rw [h.nsz]; exact hi)]
      split
      · rename_i hx'; subst hx'; rw [succIn_cons_self]; rfl
      · rename_i hx'; rw [succIn_cons_ne _ hx', h.next x hx]
    · show (sw.prev.set! f.toNat idx)[x.toNat]! = _
      rw [sched_gset _ _ _ _ (by rw [h.psz]; exact hfV), List.reverse_cons, h.prev x hx]
      split
      · rename_i hx'; subst hx'
        rw [List.reverse_cons, List.append_assoc, List.singleton_append, succIn_mid _ _ (by simpa using hfL0)]; rfl
      · rename_i hx'
        by_cases hxi : x = idx
        · subst hxi
          have hm' : x ∉ (f :: L0).reverse := by rw [List.mem_reverse]; exact hm
          rw [succIn_not_mem hm', succIn_mid _ _ hm']; rfl
        · rw [succIn_append_left _ (by simpa using hxi)]
          rw [List.reverse_cons, List.getLast?_concat]; simpa using hx'

/-- A variable below `V` is scheduled exactly if it is in the list. -/
theorem SchedL.mem_iff {V : Nat} {sw : Sweeper} {L : List UInt32} (h : SchedL V sw L) {x : UInt32}
    (hx : x.toNat < V) : scheduledVariable sw x = true ↔ x ∈ L := by
  have hx0 : x ≠ INVALID_IDX := ne_invalid_of_lt hx h.vb
  unfold scheduledVariable
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · rintro (hp | hf)
    · rw [h.prev x hx] at hp; exact List.mem_reverse.mp (mem_of_succIn hp)
    · rw [h.first] at hf
      cases L with
      | nil => exact absurd hf.symm hx0
      | cons a L => rw [← hf]; simp
  · intro hm
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hm
    rcases eq_nil_or_snoc A with rfl | ⟨A0, p, rfl⟩
    · right; rw [h.first]; rfl
    · left
      rw [h.prev x hx]
      have hn := nodup_mid h.nodup
      rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
        succIn_mid _ _ (by simpa using hn.2), reverse_snoc_headD]
      exact h.ne (by simp)

/-- The schedule ends (`all_scheduled` terminates). -/
theorem SchedL.chain {V : Nat} {sw : Sweeper} {L : List UInt32} (h : SchedL V sw L) : SchedChain sw sw.first := by
  have key : ∀ (B A : List UInt32), L = A ++ B →
      Nat.repeat (fun y => sw.next[y.toNat]!) B.length (B.headD INVALID_IDX) = INVALID_IDX := by
    intro B
    induction B with
    | nil => intro _ _; rfl
    | cons b B ih =>
      intro A hL
      have hbA : b ∉ A := (nodup_mid (hL ▸ h.nodup)).1
      rw [List.length_cons, repeat_succ_start, List.headD_cons]
      have : sw.next[b.toNat]! = B.headD INVALID_IDX := by
        rw [h.next b (h.lt b (by rw [hL]; simp)), hL, succIn_mid _ _ hbA]
      rw [this]
      exact ih (A ++ [b]) (by rw [hL]; simp)
  exact ⟨L.length, by rw [h.first]; exact key L [] rfl⟩

/-- The variables of `L` below `n` counted along `0, ..., n - 1`. -/
theorem count_mem : ∀ (n : Nat), n ≤ 2 ^ 32 → ∀ (L : List UInt32), L.Nodup → (∀ x ∈ L, x.toNat < n) →
    ((List.range n).filter (fun i => Decidable.decide (UInt32.ofNat i ∈ L))).length = L.length := by
  intro n
  induction n with
  | zero =>
    intro _ L _ hL
    cases L with
    | nil => rfl
    | cons a L => exact absurd (hL a (by simp)) (by omega)
  | succ n ih =>
    intro hn L hnd hL
    rw [List.range_succ, List.filter_append]
    have hne : ∀ i, i < n → (UInt32.ofNat i ∈ L ↔ UInt32.ofNat i ∈ L.erase (UInt32.ofNat n)) := by
      intro i hi
      have hne : UInt32.ofNat i ≠ UInt32.ofNat n := by
        intro e
        have := congrArg UInt32.toNat e
        simp only [UInt32.toNat_ofNat'] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      exact (hnd.mem_erase_iff.trans (by simp [hne])).symm
    have e1 : (List.range n).filter (fun i => Decidable.decide (UInt32.ofNat i ∈ L)) =
        (List.range n).filter (fun i => Decidable.decide (UInt32.ofNat i ∈ L.erase (UInt32.ofNat n))) :=
      List.filter_congr (fun i hi => by simp [hne i (List.mem_range.mp hi)])
    have hL' : ∀ x ∈ L.erase (UInt32.ofNat n), x.toNat < n := by
      intro x hx
      have h1 := hL x (List.mem_of_mem_erase hx)
      have h2 : x ≠ UInt32.ofNat n := (hnd.mem_erase_iff.mp hx).1
      have : x.toNat ≠ n := by
        intro e; apply h2; apply UInt32.toNat_inj.mp; rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e1, List.length_append, ih (by omega) _ (hnd.erase _) hL']
    by_cases hm : UInt32.ofNat n ∈ L
    · rw [List.length_erase_of_mem hm]
      have : 0 < L.length := List.length_pos_of_mem hm
      simp [hm]; omega
    · rw [List.erase_of_not_mem hm]; simp [hm]

theorem SchedL.count {V : Nat} {sw : Sweeper} {L : List UInt32} (h : SchedL V sw L) :
    schedCount sw V = L.length := by
  unfold schedCount
  rw [← count_mem V (by have := h.vb; omega) L h.nodup h.lt]
  congr 1
  apply List.filter_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  have ht : (UInt32.ofNat i).toNat < V := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by have := h.vb; omega)]; exact hi'
  have := h.mem_iff ht
  by_cases hm : UInt32.ofNat i ∈ L
  · simp [hm, this.mpr hm]
  · have : scheduledVariable sw (UInt32.ofNat i) = false := by
      cases e : scheduledVariable sw (UInt32.ofNat i)
      · rfl
      · exact absurd (this.mp e) hm
    simp [hm, this]

/-! ### The representatives -/

/-- The representatives `r'` only lost representatives of `r`. -/
def RootMono (r r' : Array UInt32) : Prop :=
  r'.size = r.size ∧ ∀ x : UInt32, r'[x.toNat]! = x → r[x.toNat]! = x

/-- The literals of the partition are representatives. -/
def PartRoots (sw : Sweeper) : Prop :=
  ∀ x ∈ sw.partition.toList, x ≠ INVALID_LIT → sw.reprs.1[x.toNat]! = x

theorem RootMono.refl (r : Array UInt32) : RootMono r r := ⟨rfl, fun _ h => h⟩

theorem RootMono.trans {a b c : Array UInt32} (h1 : RootMono a b) (h2 : RootMono b c) : RootMono a c :=
  ⟨h2.1.trans h1.1, fun x h => h1.2 x (h2.2 x h)⟩

/-- `r'` has the size and the representatives of `r`. -/
def RootEq (r r' : Array UInt32) : Prop :=
  r'.size = r.size ∧ ∀ x : UInt32, r'[x.toNat]! = x ↔ r[x.toNat]! = x

theorem RootEq.refl (r : Array UInt32) : RootEq r r := ⟨rfl, fun _ => Iff.rfl⟩

theorem RootEq.trans {a b c : Array UInt32} (h1 : RootEq a b) (h2 : RootEq b c) : RootEq a c :=
  ⟨h2.1.trans h1.1, fun x => (h2.2 x).trans (h1.2 x)⟩

theorem RootEq.mono {a b : Array UInt32} (h : RootEq a b) : RootMono a b := ⟨h.1, fun x hx => (h.2 x).mp hx⟩

theorem u32_xor1_ne (a : UInt32) : a ^^^ 1 ≠ a := by
  intro e; have := congrArg UInt32.toNat e; rw [Kitten.toNat_xor_one] at this
  exact Kitten.xor_one_ne _ this

theorem u32_xor1_inj {a b : UInt32} (h : a ^^^ 1 = b ^^^ 1) : a = b := by
  apply UInt32.toNat_inj.mp
  have := congrArg (fun x : UInt32 => x.toNat ^^^ 1) h
  simp only [Kitten.toNat_xor_one, Kitten.xor_one_xor] at this; exact this

theorem u32_xor1_xor1 (a : UInt32) : a ^^^ 1 ^^^ 1 = a := by
  apply UInt32.toNat_inj.mp; rw [Kitten.toNat_xor_one, Kitten.toNat_xor_one, Kitten.xor_one_xor]

/-- Setting the entries of a literal and its negation. -/
theorem get_set2 (r : Array UInt32) (he : r.size % 2 = 0) (b v x : UInt32) :
    ((r.set! b.toNat v).set! (b ^^^ 1).toNat (v ^^^ 1))[x.toNat]! =
      if b.toNat < r.size ∧ x = b then v else if b.toNat < r.size ∧ x = b ^^^ 1 then v ^^^ 1 else r[x.toNat]! := by
  have hlt : b.toNat < r.size ↔ (b ^^^ 1).toNat < r.size := by
    rw [Kitten.toNat_xor_one]
    constructor
    · intro h; exact Kitten.xor_one_lt he h
    · intro h; have := Kitten.xor_one_lt he h; rwa [Kitten.xor_one_xor] at this
  rw [get!_set!, get!_set!]
  simp only [Array.size_set!]
  by_cases e1 : x = b
  · subst e1
    have c : ¬ ((x ^^^ 1).toNat = x.toNat) := fun e => u32_xor1_ne x (UInt32.toNat_inj.mp e)
    have c' : ¬ x = x ^^^ 1 := fun e => u32_xor1_ne x e.symm
    simp only [c, c', false_and, ite_false, true_and, and_true, and_false]
  · by_cases e2 : x = b ^^^ 1
    · subst e2
      have c : ¬ (b.toNat = (b ^^^ 1).toNat) := fun e => u32_xor1_ne b (UInt32.toNat_inj.mp e).symm
      simp only [c, false_and, ite_false, true_and, and_true, e1, and_false, ← hlt]
    · have c1 : ¬ ((b ^^^ 1).toNat = x.toNat) := fun e => e2 (UInt32.toNat_inj.mp e).symm
      have c2 : ¬ (b.toNat = x.toNat) := fun e => e1 (UInt32.toNat_inj.mp e).symm
      simp only [c1, c2, e1, e2, false_and, and_false, ite_false]

theorem get_set2' (r : Array UInt32) (he : r.size % 2 = 0) (b v x : UInt32) :
    ((r.set! (b ^^^ 1).toNat (v ^^^ 1)).set! b.toNat v)[x.toNat]! =
      if b.toNat < r.size ∧ x = b then v else if b.toNat < r.size ∧ x = b ^^^ 1 then v ^^^ 1 else r[x.toNat]! := by
  rw [← get_set2 r he]
  congr 1
  exact Array.setIfInBounds_comm _ _ (by
    show (b ^^^ 1).toNat ≠ b.toNat
    rw [Kitten.toNat_xor_one]; exact Kitten.xor_one_ne _)

/-- Pointing a literal (and its negation) to another literal loses representatives only. -/
theorem rootMono_set2 (r : Array UInt32) (he : r.size % 2 = 0) (b v : UInt32) (hv : v ≠ b) :
    RootMono r ((r.set! b.toNat v).set! (b ^^^ 1).toNat (v ^^^ 1)) := by
  refine ⟨by simp only [Array.size_set!], fun x hx => ?_⟩
  rw [get_set2 r he] at hx
  split at hx
  · rename_i h; exact absurd (hx.trans h.2) hv
  split at hx
  · rename_i h; exact absurd (u32_xor1_inj (hx.trans h.2)) hv
  exact hx

/-- `sweep_repr` keeps the representatives. -/
theorem reprCompress_roots : ∀ (r : Array UInt32) (res prev : UInt32) (h : ReprOK r) (hc : Sweep.Reach r prev res),
    RootEq r (reprCompress r res prev h hc).1 := by
  intro r res prev h hc
  fun_induction reprCompress r res prev h hc with
  | case1 => exact RootEq.refl _
  | case2 r prev h hc next hn hp hnx hres r1 e1 h1 h2 ih =>
    have hroot : r[res.toNat]! = res := reach_root hc
    have hrp : res ≠ prev := fun e => hp (by subst e; exact hroot)
    have hsz : r1.size = r.size := by rw [e1]; simp only [Array.size_set!]
    have key : RootEq r r1 := by
      refine ⟨hsz, fun x => ?_⟩
      rw [e1, get_set2 r h.1]
      constructor
      · intro hx
        split at hx
        · rename_i h'; exact absurd (hx.trans h'.2) hrp
        split at hx
        · rename_i h'; exact absurd (u32_xor1_inj (hx.trans h'.2)) hrp
        exact hx
      · intro hx
        split
        · rename_i h'; exact absurd (h'.2 ▸ hx) hp
        split
        · rename_i h'
          exfalso
          have hneg := h.2.2 prev.toNat h'.1
          rw [← Kitten.toNat_xor_one, ← h'.2, hx] at hneg
          apply hp
          rw [h'.2] at hneg
          exact u32_xor1_inj hneg.symm
        exact hx
    exact key.trans ih

theorem sweepRepr_roots (r : Reprs) (lit : UInt32) : RootEq r.1 (sweepRepr r lit).2.1 := by
  unfold sweepRepr
  dsimp only
  split
  · exact RootEq.refl _
  · exact reprCompress_roots _ _ _ _ _

/-- The result of `sweep_repr` is a representative. -/
theorem sweepRepr_root (r : Reprs) (lit : UInt32) : r.1[(sweepRepr r lit).1.toNat]! = (sweepRepr r lit).1 := by
  unfold sweepRepr
  dsimp only
  split <;> exact reach_root (reprRoot r.1 r.2 lit).2

/-! ### Counting the representatives -/

theorem rcount_filter_le {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
    (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have ih := rcount_filter_le l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at hx ⊢ <;> omega

theorem rcount_filter_lt {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
    ∀ y ∈ l, q y = true → p y = false → (l.filter p).length < (l.filter q).length
  | [], _, y, hy, _, _ => absurd hy List.not_mem_nil
  | x :: l, h, y, hy, hqy, hpy => by
    have hle := rcount_filter_le l (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hy with rfl | hy'
    · simp [hpy, hqy]; omega
    · have ih := rcount_filter_lt l (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy' hqy hpy
      have hx := h x (List.mem_cons_self ..)
      cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at hx ⊢ <;> omega

theorem ofNat_2i {i n : Nat} (hi : i < n) (hn : n ≤ 2 ^ 31) : (UInt32.ofNat (2 * i)).toNat = 2 * i := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem rootCount_le {sw sw' : Sweeper} (h : RootMono sw.reprs.1 sw'.reprs.1) (n : Nat) (hn : n ≤ 2 ^ 31) :
    rootCount sw' n ≤ rootCount sw n := by
  unfold rootCount
  apply rcount_filter_le
  intro i hi hp
  have e := ofNat_2i (List.mem_range.mp hi) hn
  simp only [beq_iff_eq] at hp ⊢
  have := h.2 (UInt32.ofNat (2 * i)); rw [e] at this; exact this hp

theorem rootCount_lt {sw sw' : Sweeper} (h : RootMono sw.reprs.1 sw'.reprs.1) (n : Nat) (hn : n ≤ 2 ^ 31)
    (v : Nat) (hv : v < n) (h1 : sw.reprs.1[2 * v]! = UInt32.ofNat (2 * v))
    (h2 : sw'.reprs.1[2 * v]! ≠ UInt32.ofNat (2 * v)) : rootCount sw' n < rootCount sw n := by
  unfold rootCount
  refine rcount_filter_lt _ (fun i hi hp => ?_) v (List.mem_range.mpr hv) (by simpa using h1) (by simpa using h2)
  have e := ofNat_2i (List.mem_range.mp hi) hn
  simp only [beq_iff_eq] at hp ⊢
  have := h.2 (UInt32.ofNat (2 * i)); rw [e] at this; exact this hp

/-- The sweeper fields of the certificate `VarPre` of `sweep_variable`. -/
structure VarPreSw (V : Nat) (sw : Sweeper) (k : SKit) : Prop where
  k0 : k.1.status = 0
  vars0 : sw.vars = #[]
  depth0 : ∀ i : Nat, sw.depths[i]! = 0
  bb : BbLt sw.backbone
  part0 : sw.partition = #[]
  lim : sw.limTicks ≤ k.1.limitTicks
  term : k.1.kissat.terminated = false
  dsz : V ≤ sw.depths.size
  dlim : sw.limDepth.toNat < 2 ^ 31

/-- The invariant of the sweeper (and the kitten limits) at the head of the main loop of
  `kissat_sweep`, for `V` variables. -/
structure SwJ (V : Nat) (sw : Sweeper) (k : SKit) : Prop where
  vlt : V < 2 ^ 30
  sched : ∃ L, SchedL V sw L
  reprsSize : sw.reprs.1.size = 2 * V
  refs0 : sw.refs = #[]
  bb0 : sw.backbone = #[]
  base : VarPreSw V sw k

theorem SwJ.chain {V : Nat} {sw : Sweeper} {k : SKit} (h : SwJ V sw k) : SchedChain sw sw.first := by
  obtain ⟨L, hL⟩ := h.sched
  exact hL.chain

/-- `next_scheduled` changes the schedule only. -/
theorem nextScheduled_fields (sw : Sweeper) :
    (nextScheduled sw).2.reprs = sw.reprs ∧ (nextScheduled sw).2.refs = sw.refs ∧
      (nextScheduled sw).2.core0 = sw.core0 ∧ (nextScheduled sw).2.core1 = sw.core1 := by
  obtain ⟨p, n, f, l, e⟩ := nextScheduled_eq sw
  rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem SwJ.pre {V : Nat} {sw : Sweeper} {k : SKit} (h : SwJ V sw k) (hn : (nextScheduled sw).1 ≠ INVALID_IDX) :
    VarPreSw V (nextScheduled sw).2 k ∧ (nextScheduled sw).1.toNat < V := by
  obtain ⟨L, hL⟩ := h.sched
  obtain ⟨A, eA, -⟩ := nextScheduled_sched hL hn
  obtain ⟨p, n, f, l, e⟩ := nextScheduled_eq sw
  have hb := h.base
  refine ⟨?_, hL.lt _ (by rw [eA]; simp)⟩
  rw [e]
  exact ⟨hb.k0, hb.vars0, hb.depth0, hb.bb, hb.part0, hb.lim, hb.term, hb.dsz, hb.dlim⟩

/-! ### The steps of a round on the sweeper -/

/-- The partition literals of `sw'` were partition literals of `sw`. -/
def PartSub (sw sw' : Sweeper) : Prop :=
  ∀ x ∈ sw'.partition.toList, x ≠ INVALID_LIT → x ∈ sw.partition.toList

/-- The backbone candidates of `sw'` were backbone candidates of `sw`. -/
def BbSub (sw sw' : Sweeper) : Prop := ∀ x ∈ sw'.backbone.toList, x ∈ sw.backbone.toList

/-- The measure of the main loop for `V` variables, with the schedule `L`. -/
def measL (V : Nat) (sw : Sweeper) (L : List UInt32) : Nat := 2 * rootCount sw V + L.length

/-- A step of a round after the environment: the representatives only get lost, the measure does
  not grow, the partition and the backbone candidates only shrink, and the depths, the variables
  of the environment and the depth limit stay. -/
structure SwStep (sw sw' : Sweeper) : Prop where
  roots : RootMono sw.reprs.1 sw'.reprs.1
  meas : ∀ V L, SchedL V sw L → sw.reprs.1.size = 2 * V → 0 < V →
    ∃ L', SchedL V sw' L' ∧ measL V sw' L' ≤ measL V sw L
  depths : sw'.depths = sw.depths
  vars : sw'.vars = sw.vars
  ldep : sw'.limDepth = sw.limDepth
  psub : PartSub sw sw'
  bsub : BbSub sw sw'
  refs : sw'.refs = sw.refs

theorem SwStep.refl (sw : Sweeper) : SwStep sw sw :=
  ⟨RootMono.refl _, fun _ L h _ _ => ⟨L, h, Nat.le_refl _⟩, rfl, rfl, rfl, fun _ h _ => h, fun _ h => h, rfl⟩

theorem SwStep.trans {a b c : Sweeper} (h1 : SwStep a b) (h2 : SwStep b c) : SwStep a c := by
  refine ⟨h1.roots.trans h2.roots, fun V L h hs hv => ?_, h2.depths.trans h1.depths, h2.vars.trans h1.vars,
    h2.ldep.trans h1.ldep, fun x hx hi => h1.psub x (h2.psub x hx hi) hi, fun x hx => h1.bsub x (h2.bsub x hx),
    h2.refs.trans h1.refs⟩
  obtain ⟨L1, a1, a2⟩ := h1.meas V L h hs hv
  obtain ⟨L2, b1, b2⟩ := h2.meas V L1 a1 (by rw [h1.roots.1]; exact hs) hv
  exact ⟨L2, b1, Nat.le_trans b2 a2⟩

theorem SchedL.congr {V : Nat} {sw sw' : Sweeper} {L : List UInt32} (h : SchedL V sw L)
    (e1 : sw'.next = sw.next) (e2 : sw'.prev = sw.prev) (e3 : sw'.first = sw.first) (e4 : sw'.last = sw.last) :
    SchedL V sw' L :=
  ⟨h.nodup, h.lt, h.vb, by rw [e2]; exact h.psz, by rw [e1]; exact h.nsz, by rw [e3]; exact h.first,
    by rw [e4]; exact h.last, fun x hx => by rw [e1]; exact h.next x hx, fun x hx => by rw [e2]; exact h.prev x hx⟩

/-- A step that keeps the schedule. -/
theorem SwStep.of_sched {sw sw' : Sweeper} (hr : RootMono sw.reprs.1 sw'.reprs.1)
    (e1 : sw'.next = sw.next) (e2 : sw'.prev = sw.prev) (e3 : sw'.first = sw.first) (e4 : sw'.last = sw.last)
    (e5 : sw'.depths = sw.depths) (e6 : sw'.vars = sw.vars) (e7 : sw'.limDepth = sw.limDepth)
    (hp : PartSub sw sw') (hb : BbSub sw sw') (e8 : sw'.refs = sw.refs) : SwStep sw sw' := by
  refine ⟨hr, fun V L h _ _ => ⟨L, h.congr e1 e2 e3 e4, ?_⟩, e5, e6, e7, hp, hb, e8⟩
  unfold measL
  have := rootCount_le hr V (by have := h.vb; omega)
  omega

/-- A step that changes neither the representatives, the schedule, nor the partition. -/
theorem SwStep.of_eq {sw sw' : Sweeper} (e0 : sw'.reprs = sw.reprs)
    (e1 : sw'.next = sw.next) (e2 : sw'.prev = sw.prev) (e3 : sw'.first = sw.first) (e4 : sw'.last = sw.last)
    (e5 : sw'.depths = sw.depths) (e6 : sw'.vars = sw.vars) (e7 : sw'.limDepth = sw.limDepth)
    (e8 : sw'.partition = sw.partition) (hb : BbSub sw sw') (e9 : sw'.refs = sw.refs) : SwStep sw sw' :=
  SwStep.of_sched (by rw [e0]; exact RootMono.refl _) e1 e2 e3 e4 e5 e6 e7
    (fun x hx _ => by rw [← e8]; exact hx) hb e9

theorem PartRoots.of_eq {sw sw' : Sweeper} (h : PartRoots sw) (e0 : sw'.reprs = sw.reprs)
    (e8 : sw'.partition = sw.partition) : PartRoots sw' := by
  intro x hx hi; rw [e0]; rw [e8] at hx; exact h x hx hi

/-- The facts of a step of a round after the environment, from `PartRoots sw`. -/
def CStep (s : Solver) (sw : Sweeper) (s' : Solver) (sw' : Sweeper) : Prop :=
  SwStep sw sw' ∧ PartRoots sw' ∧ s'.vars = s.vars

theorem CStep.refl (s : Solver) (sw : Sweeper) (h : PartRoots sw) : CStep s sw s sw :=
  ⟨SwStep.refl sw, h, rfl⟩

theorem CStep.trans {s1 s2 s3 : Solver} {a b c : Sweeper} (h1 : CStep s1 a s2 b) (h2 : CStep s2 b s3 c) :
    CStep s1 a s3 c :=
  ⟨h1.1.trans h2.1, h2.2.1, h2.2.2.trans h1.2.2⟩

/-! ### The number of variables of the solver along a round -/

theorem assignUnit_vars (s : Solver) (l : Lit) : (s.assignUnit l).vars = s.vars := sd_assign_vars ..

theorem incClause_vars (t : Solver) (a b c : Bool) : (t.incClause a b c).vars = t.vars := rfl

theorem newBinaryClause_vars (s : Solver) (a b : Lit) : (s.newBinaryClause a b).vars = s.vars := by
  unfold newBinaryClause newBinaryClauseAux
  rw [incClause_vars, markAddedLiteral_vars, markAddedLiteral_vars]
  split <;> rfl

theorem addCoreLoop_vars (core : Array Lit) (p q : Nat) (s : Solver) :
    (addCoreLoop core p q s).2.2.vars = s.vars := by
  fun_induction addCoreLoop core p q s
  all_goals first | rfl | assumption | (rename_i ih; exact ih.trans (assignUnit_vars _ _))

theorem addCore_vars (s : Solver) (sw : Sweeper) (i : Nat) : (addCore s sw i).1.vars = s.vars := by
  unfold addCore; dsimp only
  split
  · rfl
  · split <;> exact addCoreLoop_vars ..

theorem saveAddClearCore_vars (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) :
    (saveAddClearCore s sw k hs).1.vars = s.vars := by
  unfold saveAddClearCore
  generalize saveCore s sw k hs 0 = c
  obtain ⟨sw1, k1⟩ := c
  dsimp only
  exact addCore_vars ..

theorem markAddedLiterals_vars (s : Solver) (lits : Array Lit) : (s.markAddedLiterals lits).vars = s.vars := by
  unfold markAddedLiterals
  rw [← Array.foldl_toList]
  generalize lits.toList = L
  induction L generalizing s with
  | nil => rfl
  | cons x L ih => simp only [List.foldl_cons]; rw [ih]; rfl

theorem substShrink_vars (s : Solver) (c : Ref) (clause : Array Lit) : (substShrink s c clause).vars = s.vars := by
  unfold substShrink promoteClause; dsimp only
  repeat' split
  all_goals rfl

theorem substWatch_vars (s : Solver) (lit repr : Lit) (head : UInt32) (delayed : Array UInt32) :
    (substWatch s lit repr head delayed).1.vars = s.vars := by
  unfold substWatch; dsimp only
  split
  · repeat' split
    all_goals first | rfl | exact assignUnit_vars ..
  · split
    · rfl
    split
    · exact sd_markClauseAsGarbage_vars ..
    · split
      · rfl
      split
      · exact assignUnit_vars ..
      split
      · split
        · exact markAddedLiterals_vars ..
        · rfl
      · rw [substShrink_vars]
        split
        · exact markAddedLiterals_vars ..
        · rfl

theorem substLoop_vars (lit repr : Lit) (ws : WVec) (p : Nat) (out delayed : Array UInt32) (s : Solver) :
    (substLoop lit repr ws p out delayed s).1.vars = s.vars := by
  fun_induction substLoop lit repr ws p out delayed s
  all_goals first
    | rfl
    | (rename_i hx ih; rw [ih]; have := congrArg (fun r => r.1.vars) hx
       simp only [substWatch_vars] at this; exact this.symm)
    | (rename_i hx; have := congrArg (fun r => r.1.vars) hx
       simp only [substWatch_vars] at this; exact this.symm)

theorem substituteConnectedClauses_vars (s : Solver) (lit repr : Lit) :
    (substituteConnectedClauses s lit repr).vars = s.vars := by
  unfold substituteConnectedClauses
  split
  · rfl
  split
  · rfl
  split
  · rfl
  have h1 := substLoop_vars lit repr (s.watchesOf lit) 0 #[] #[] s
  dsimp only
  rw [← Array.foldl_toList]
  have key : ∀ (L : List UInt32) (t : Solver),
      (L.foldl (fun s w => s.modifyWatches repr (·.push w)) t).vars = t.vars := by
    intro L; induction L with
    | nil => intro t; rfl
    | cons x L ih => intro t; simp only [List.foldl_cons]; rw [ih]; rfl
  rw [key]; exact h1

theorem clearSwept_vars (refs : Array Ref) (i : Nat) (s : Solver) : (clearSwept refs i s).vars = s.vars := by
  fun_induction clearSwept refs i s <;> simp_all

/-! ### Refining -/

/-- The literals of `out` are representatives of `r` and literals of `old`. -/
def OutOK (old : Array Lit) (r : Array UInt32) (out : Array Lit) : Prop :=
  ∀ x ∈ out.toList, x ≠ INVALID_LIT → r[x.toNat]! = x ∧ x ∈ old.toList

theorem OutOK.roots {old : Array Lit} {r r' : Array UInt32} {out : Array Lit} (h : OutOK old r out)
    (e : RootEq r r') : OutOK old r' out :=
  fun x hx hi => ⟨(e.2 x).mpr (h x hx hi).1, (h x hx hi).2⟩

theorem get!_mem {α : Type} [Inhabited α] {a : Array α} {i : Nat} (h : i < a.size) : a[i]! ∈ a.toList := by
  rw [getElem!_pos a i h]; exact Array.getElem_mem_toList h

theorem refineClassLits_inv (s : Solver) (k : SKit) (hs : k.1.status = 10) (old : Array Lit) (pos : Bool)
    (e : Nat) (he : e ≤ old.size) : ∀ (q : Nat) (r : Reprs) (out : Array Lit) (cnt : Nat), OutOK old r.1 out →
      RootEq r.1 (refineClassLits s k hs old pos e q r out cnt).1.1 ∧
        OutOK old (refineClassLits s k hs old pos e q r out cnt).1.1 (refineClassLits s k hs old pos e q r out cnt).2.1 := by
  intro q r out cnt
  fun_induction refineClassLits s k hs old pos e q r out cnt with
  | case1 q r out cnt _ other rr _ ih =>
    intro h
    have e1 := sweepRepr_roots r other
    obtain ⟨a, b⟩ := ih (h.roots e1); exact ⟨e1.trans a, b⟩
  | case2 q r out cnt _ other rr _ _ ih =>
    intro h
    have e1 := sweepRepr_roots r other
    obtain ⟨a, b⟩ := ih (h.roots e1); exact ⟨e1.trans a, b⟩
  | case3 q r out cnt hq other rr hne _ _ _ ih =>
    intro h
    have e1 := sweepRepr_roots r other
    have hro : rr.1 = other := by simpa using hne
    have hroot : r.1[other.toNat]! = other := by
      have := sweepRepr_root r other; rw [hro] at this; exact this
    have hmem : other ∈ old.toList := get!_mem (by omega)
    have h' : OutOK old rr.2.1 (out.push other) := by
      intro x hx hi
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact (h.roots e1) x hx hi
      · exact ⟨(e1.2 _).mpr hroot, hmem⟩
    obtain ⟨a, b⟩ := ih h'; exact ⟨e1.trans a, b⟩
  | case4 q r out cnt _ other rr _ _ _ _ ih =>
    intro h
    have e1 := sweepRepr_roots r other
    obtain ⟨a, b⟩ := ih (h.roots e1); exact ⟨e1.trans a, b⟩
  | case5 => intro h; exact ⟨RootEq.refl _, h⟩

theorem closeClass_mem {out : Array Lit} {cnt : Nat} {x : Lit} (h : x ∈ (closeClass out cnt).toList) :
    x ∈ out.toList ∨ x = INVALID_LIT := by
  unfold closeClass at h
  split at h
  · exact Or.inl h
  split at h
  · rw [Array.toList_pop] at h; exact Or.inl (List.dropLast_subset _ h)
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h; exact h

theorem OutOK.close {old : Array Lit} {r : Array UInt32} {out : Array Lit} (h : OutOK old r out) (cnt : Nat) :
    OutOK old r (closeClass out cnt) := by
  intro x hx hi
  rcases closeClass_mem hx with hx | hx
  · exact h x hx hi
  · exact absurd hx hi

theorem classEnd_le (part : Array Lit) (q : Nat) (h : q ≤ part.size) : classEnd part q ≤ part.size := by
  induction hn : part.size - q generalizing q with
  | zero => rw [classEnd, ite_eq_right (by omega)]; exact h
  | succ n ih =>
    rw [classEnd, ite_eq_left (by omega)]
    split
    · exact ih (q + 1) (by omega) (by omega)
    · omega

theorem refinePartitionLoop_inv (s : Solver) (k : SKit) (hs : k.1.status = 10) (old : Array Lit) :
    ∀ (n p : Nat), old.size - p = n → ∀ (r : Reprs) (out : Array Lit), OutOK old r.1 out →
      RootEq r.1 (refinePartitionLoop s k hs old p r out).1.1 ∧
        OutOK old (refinePartitionLoop s k hs old p r out).1.1 (refinePartitionLoop s k hs old p r out).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro p hn r out h
  by_cases hp : p < old.size
  · rw [refinePartitionLoop, ite_eq_left hp]
    dsimp only
    have he := classEnd_le old p (by omega)
    have hge := classEnd_ge old p
    obtain ⟨a1, a2⟩ := refineClassLits_inv s k hs old true (classEnd old p) he p r out 0 h
    generalize refineClassLits s k hs old true (classEnd old p) p r out 0 = R1 at a1 a2
    obtain ⟨r1, out1, cnt1⟩ := R1
    dsimp only at a1 a2 ⊢
    obtain ⟨b1, b2⟩ := refineClassLits_inv s k hs old false (classEnd old p) he p r1 (closeClass out1 cnt1) 0
      (a2.close cnt1)
    generalize refineClassLits s k hs old false (classEnd old p) p r1 (closeClass out1 cnt1) 0 = R2 at b1 b2
    obtain ⟨r2, out2, cnt2⟩ := R2
    dsimp only at b1 b2 ⊢
    obtain ⟨c1, c2⟩ := ih (old.size - (classEnd old p + 1)) (by omega) (classEnd old p + 1) rfl r2
      (closeClass out2 cnt2) (b2.close cnt2)
    exact ⟨a1.trans (b1.trans c1), c2⟩
  · rw [refinePartitionLoop, ite_eq_right hp]
    exact ⟨RootEq.refl _, h⟩

theorem sweepRefineBackbone_eq (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) :
    ∃ b : Array Lit, sweepRefineBackbone s sw k hs = { sw with backbone := b } ∧
      ∀ x ∈ b.toList, x ∈ sw.backbone.toList := by
  unfold sweepRefineBackbone
  exact ⟨_, rfl, fun x hx => by rw [Array.toList_filter] at hx; exact (List.mem_filter.mp hx).1⟩

/-- `sweep_refine`: the representatives only compress paths, the partition keeps representatives
  of the old partition. -/
theorem sweepRefine_step (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) :
    SwStep sw (sweepRefine s sw k hs) ∧ (PartRoots sw → PartRoots (sweepRefine s sw k hs)) := by
  obtain ⟨b, eb, hb⟩ : ∃ b : Array Lit, (if sw.backbone.isEmpty then sw else sweepRefineBackbone s sw k hs) =
      { sw with backbone := b } ∧ ∀ x ∈ b.toList, x ∈ sw.backbone.toList := by
    split
    · exact ⟨sw.backbone, rfl, fun x hx => hx⟩
    · exact sweepRefineBackbone_eq s sw k hs
  unfold sweepRefine
  dsimp only
  rw [eb]
  split
  · exact ⟨SwStep.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl hb rfl, fun hp => PartRoots.of_eq hp rfl rfl⟩
  · unfold sweepRefinePartition
    have hi := refinePartitionLoop_inv s k hs sw.partition _ 0 rfl sw.reprs #[] (fun x hx => by simp at hx)
    generalize refinePartitionLoop s k hs sw.partition 0 sw.reprs #[] = R at hi ⊢
    obtain ⟨r, out⟩ := R
    dsimp only at hi ⊢
    exact ⟨SwStep.of_sched hi.1.mono rfl rfl rfl rfl rfl rfl rfl (fun x hx hx' => (hi.2 x hx hx').2) hb rfl,
      fun _ x hx hx' => (hi.2 x hx hx').1⟩

/-! ### Flipping -/

/-- The literals of `a` other than `INVALID_LIT` are literals of `b`. -/
def LSub (a b : Array Lit) : Prop := ∀ x ∈ a.toList, x ≠ INVALID_LIT → x ∈ b.toList

theorem mem_set!_lit {a : Array Lit} {i : Nat} {v x : Lit} (h : x ∈ (a.set! i v).toList) :
    x ∈ a.toList ∨ x = v := by
  rw [toList_set!] at h; exact List.mem_or_eq_of_mem_set h

theorem mem_shrink_lit {a : Array Lit} {n : Nat} {x : Lit} (h : x ∈ (a.shrink n).toList) : x ∈ a.toList := by
  rw [Array.toList_shrink] at h; exact List.mem_of_mem_take h

theorem flipBackboneRound_sub (bb0 : Array Lit) : ∀ (n : Nat) (bb : Array Lit) (p q flipped : Nat) (k : SKit)
    (hs : k.1.status = 10), bb.size - p = n → (∀ x ∈ bb.toList, x ∈ bb0.toList) →
    ∀ x ∈ (flipBackboneRound bb p q flipped k hs).1.toList, x ∈ bb0.toList := by
  intro n
  induction n with
  | zero =>
    intro bb p q flipped k hs hn h
    rw [flipBackboneRound, ite_eq_right (by omega)]
    exact h
  | succ n ih =>
    intro bb p q flipped k hs hn h
    rw [flipBackboneRound, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih bb (p + 1) q _ _ _ (by omega) h
    · apply ih _ (p + 1) (q + 1) _ _ _ (by rw [Array.size_set!]; omega)
      intro x hx
      rcases mem_set!_lit hx with hx | hx
      · exact h x hx
      · rw [hx]; exact h _ (get!_mem (by omega))

theorem flipBackboneRounds_sub (s : Solver) (maxRounds : Nat) : ∀ (n round : Nat) (sw : Sweeper)
    (k : SKit) (hs : k.1.status = 10), maxRounds - round = n →
    ∃ b : Array Lit, (flipBackboneRounds s maxRounds round sw k hs).1 = { sw with backbone := b } ∧
      ∀ x ∈ b.toList, x ∈ sw.backbone.toList := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro round sw k hs hn
  rw [flipBackboneRounds]
  have h1 := flipBackboneRound_sub sw.backbone _ sw.backbone 0 0 0 k hs rfl (fun x hx => hx)
  generalize flipBackboneRound sw.backbone 0 0 0 k hs = R at h1 ⊢
  obtain ⟨bb, q, flipped, k'⟩ := R
  dsimp only at h1 ⊢
  have h2 : ∀ x ∈ (bb.shrink q).toList, x ∈ sw.backbone.toList := fun x hx => h1 x (mem_shrink_lit hx)
  split
  · exact ⟨_, rfl, h2⟩
  split
  · exact ⟨_, rfl, h2⟩
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨b, e1, e2⟩ := ih (maxRounds - (round + 1)) (by omega) (round + 1)
      { sw with backbone := bb.shrink q } k'.1 k'.2 rfl
    exact ⟨b, e1, fun x hx => h2 x (e2 x hx)⟩
  · exact ⟨_, rfl, h2⟩

theorem flipBackboneLiterals_eq (s : Solver) (sw : Sweeper) (k : SKit) :
    ∃ b : Array Lit, (flipBackboneLiterals s sw k).1 = { sw with backbone := b } ∧
      ∀ x ∈ b.toList, x ∈ sw.backbone.toList := by
  unfold flipBackboneLiterals
  dsimp only
  split
  · exact ⟨sw.backbone, rfl, fun x hx => hx⟩
  split
  · exact flipBackboneRounds_sub s _ _ 0 sw k _ rfl
  · exact ⟨sw.backbone, rfl, fun x hx => hx⟩

theorem flipBackboneLiterals_step (s : Solver) (sw : Sweeper) (k : SKit) :
    SwStep sw (flipBackboneLiterals s sw k).1 ∧ (PartRoots sw → PartRoots (flipBackboneLiterals s sw k).1) := by
  obtain ⟨b, e, hb⟩ := flipBackboneLiterals_eq s sw k
  rw [e]
  exact ⟨SwStep.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl hb rfl, fun hp => PartRoots.of_eq hp rfl rfl⟩

theorem flipClass_sub (part0 : Array Lit) (e : Nat) : ∀ (n : Nat) (part : Array Lit) (p q size flipped : Nat)
    (k : SKit) (hs : k.1.status = 10), e - p = n → e ≤ part.size → LSub part part0 →
    LSub (flipClass part e p q size flipped k hs).1 part0 := by
  intro n
  induction n with
  | zero =>
    intro part p q size flipped k hs hn he h
    rw [flipClass, ite_eq_right (by omega)]; exact h
  | succ n ih =>
    intro part p q size flipped k hs hn he h
    rw [flipClass, ite_eq_left (by omega)]
    dsimp only
    split
    · split
      · exact h
      · exact ih part (p + 1) q _ _ _ _ (by omega) he h
    · apply ih _ (p + 1) (q + 1) _ _ _ _ (by omega) (by rw [Array.size_set!]; exact he)
      intro x hx hi
      rcases mem_set!_lit hx with hx | hx
      · exact h x hx hi
      · rw [hx] at hi ⊢; exact h _ (get!_mem (by omega)) hi

theorem flipPartitionRound_sub (part0 : Array Lit) : ∀ (n : Nat) (part : Array Lit) (src dst flipped : Nat)
    (k : SKit) (hs : k.1.status = 10), part.size - src = n → LSub part part0 →
    LSub (flipPartitionRound part src dst flipped k hs).1 part0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro part src dst flipped k hs hn h
  by_cases hsrc : src < part.size
  · rw [flipPartitionRound, ite_eq_left hsrc]
    dsimp only
    have he := classEnd_le part src (by omega)
    have hge := classEnd_ge part src
    have h1 := flipClass_sub part0 (classEnd part src) _ part src dst (classEnd part src - src) flipped k hs
      rfl he h
    have hsz := flipClass_size (classEnd part src) part src dst (classEnd part src - src) flipped k hs
    split
    · apply ih _ (by rw [Array.size_set!, hsz]; omega) _ _ _ _ _ _ rfl
      intro x hx hi
      rcases mem_set!_lit hx with hx | hx
      · exact h1 x hx hi
      · exact absurd hx hi
    · exact ih _ (by rw [hsz]; omega) _ _ _ _ _ _ rfl h1
  · rw [flipPartitionRound, ite_eq_right hsrc]
    exact h

theorem flipPartitionRounds_sub (s : Solver) (maxRounds : Nat) : ∀ (n round : Nat) (sw : Sweeper)
    (k : SKit) (hs : k.1.status = 10), maxRounds - round = n →
    ∃ P, (flipPartitionRounds s maxRounds round sw k hs).1 = { sw with partition := P } ∧ LSub P sw.partition := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro round sw k hs hn
  rw [flipPartitionRounds]
  have h1 := flipPartitionRound_sub sw.partition _ sw.partition 0 0 0 k hs rfl (fun x hx _ => hx)
  generalize flipPartitionRound sw.partition 0 0 0 k hs = R at h1 ⊢
  obtain ⟨part, dst, flipped, k'⟩ := R
  dsimp only at h1 ⊢
  have h2 : LSub (part.shrink dst) sw.partition := fun x hx hi => h1 x (mem_shrink_lit hx) hi
  split
  · exact ⟨_, rfl, h2⟩
  split
  · exact ⟨_, rfl, h2⟩
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨P, e1, e2⟩ := ih (maxRounds - (round + 1)) (by omega) (round + 1)
      { sw with partition := part.shrink dst } k'.1 k'.2 rfl
    exact ⟨P, e1, fun x hx hi => h2 x (e2 x hx hi) hi⟩
  · exact ⟨_, rfl, h2⟩

theorem flipPartitionLiterals_eq (s : Solver) (sw : Sweeper) (k : SKit) :
    ∃ P, (flipPartitionLiterals s sw k).1 = { sw with partition := P } ∧ LSub P sw.partition := by
  unfold flipPartitionLiterals
  dsimp only
  split
  · exact ⟨sw.partition, rfl, fun x hx _ => hx⟩
  split
  · exact flipPartitionRounds_sub s _ _ 0 sw k _ rfl
  · exact ⟨sw.partition, rfl, fun x hx _ => hx⟩

/-- A step that only shrinks the partition. -/
theorem part_step {sw : Sweeper} {P : Array Lit} (h : LSub P sw.partition) :
    SwStep sw { sw with partition := P } ∧ (PartRoots sw → PartRoots { sw with partition := P }) :=
  ⟨SwStep.of_sched (RootMono.refl _) rfl rfl rfl rfl rfl rfl rfl h (fun _ hx => hx) rfl,
    fun hp x hx hi => hp x (h x hx hi) hi⟩

theorem flipPartitionLiterals_step (s : Solver) (sw : Sweeper) (k : SKit) :
    SwStep sw (flipPartitionLiterals s sw k).1 ∧ (PartRoots sw → PartRoots (flipPartitionLiterals s sw k).1) := by
  obtain ⟨P, e, hP⟩ := flipPartitionLiterals_eq s sw k
  rw [e]; exact part_step hP

/-! ### The cores -/

/-- A step of a round that keeps `PartRoots`, without needing it. -/
def BStep (s : Solver) (sw : Sweeper) (s' : Solver) (sw' : Sweeper) : Prop :=
  SwStep sw sw' ∧ (PartRoots sw → PartRoots sw') ∧ s'.vars = s.vars

theorem BStep.refl (s : Solver) (sw : Sweeper) : BStep s sw s sw := ⟨SwStep.refl sw, id, rfl⟩

theorem BStep.trans {s1 s2 s3 : Solver} {a b c : Sweeper} (h1 : BStep s1 a s2 b) (h2 : BStep s2 b s3 c) :
    BStep s1 a s3 c :=
  ⟨h1.1.trans h2.1, fun hp => h2.2.1 (h1.2.1 hp), h2.2.2.trans h1.2.2⟩

theorem BStep.cstep {s s' : Solver} {sw sw' : Sweeper} (h : BStep s sw s' sw') (hp : PartRoots sw) :
    CStep s sw s' sw' := ⟨h.1, h.2.1 hp, h.2.2⟩

/-- `sw'` differs from `sw` in the cores only. -/
def CoreEq (sw sw' : Sweeper) : Prop := ∃ c0 c1 : Array Lit, sw' = { sw with core0 := c0, core1 := c1 }

theorem CoreEq.refl (sw : Sweeper) : CoreEq sw sw := ⟨sw.core0, sw.core1, rfl⟩

theorem CoreEq.trans {a b c : Sweeper} (h1 : CoreEq a b) (h2 : CoreEq b c) : CoreEq a c := by
  obtain ⟨c0, c1, rfl⟩ := h1
  obtain ⟨d0, d1, rfl⟩ := h2
  exact ⟨d0, d1, rfl⟩

theorem CoreEq.step {sw sw' : Sweeper} (h : CoreEq sw sw') :
    SwStep sw sw' ∧ (PartRoots sw → PartRoots sw') := by
  obtain ⟨c0, c1, rfl⟩ := h
  exact ⟨SwStep.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ hx => hx) rfl, fun hp => PartRoots.of_eq hp rfl rfl⟩

theorem CoreEq.reprs {sw sw' : Sweeper} (h : CoreEq sw sw') : sw'.reprs = sw.reprs := by
  obtain ⟨c0, c1, rfl⟩ := h; rfl

theorem CoreEq.bstep {s s' : Solver} {sw sw' : Sweeper} (h : CoreEq sw sw') (hv : s'.vars = s.vars) :
    BStep s sw s' sw' :=
  ⟨h.step.1, h.step.2, hv⟩

theorem setCore_eq (sw : Sweeper) (i : Nat) (c : Array Lit) : CoreEq sw (sw.setCore i c) := by
  unfold Sweeper.setCore; split
  · exact ⟨c, sw.core1, rfl⟩
  · exact ⟨sw.core0, c, rfl⟩

theorem saveCore_eq (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) (i : Nat) :
    CoreEq sw (saveCore s sw k hs i).1 := by
  unfold saveCore; exact setCore_eq _ _ _

theorem addCore_eq (s : Solver) (sw : Sweeper) (i : Nat) : CoreEq sw (addCore s sw i).2 := by
  unfold addCore; dsimp only
  split
  · exact CoreEq.refl _
  · split <;> exact setCore_eq _ _ _

theorem clearCore_eq (s : Solver) (sw : Sweeper) (i : Nat) : CoreEq sw (clearCore s sw i) := by
  unfold clearCore; split
  · exact CoreEq.refl _
  · exact setCore_eq _ _ _

theorem saveAddClearCore_eq (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) :
    CoreEq sw (saveAddClearCore s sw k hs).2.1 ∧ (saveAddClearCore s sw k hs).1.vars = s.vars := by
  have c1 := saveCore_eq s sw k hs 0
  unfold saveAddClearCore
  generalize saveCore s sw k hs 0 = c at c1
  obtain ⟨sw1, k1⟩ := c
  dsimp only at c1 ⊢
  have a1 := addCore_eq s sw1 0
  have a2 := addCore_vars s sw1 0
  generalize addCore s sw1 0 = r at a1 a2
  obtain ⟨s2, sw2⟩ := r
  dsimp only at a1 a2 ⊢
  exact ⟨c1.trans (a1.trans (clearCore_eq _ _ _)), a2⟩

theorem saveAddClearCore_reprs (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) :
    (saveAddClearCore s sw k hs).2.1.reprs = sw.reprs :=
  (saveAddClearCore_eq s sw k hs).1.reprs

/-- `sweep_empty_clause`, `save_add_clear_core`. -/
theorem saveAddClearCore_step (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) :
    BStep s sw (saveAddClearCore s sw k hs).1 (saveAddClearCore s sw k hs).2.1 :=
  (saveAddClearCore_eq s sw k hs).1.bstep (saveAddClearCore_eq s sw k hs).2

/-! ### The backbone loop -/

theorem sweepSolve_vars (s : Solver) (k : {k : Kitten // Kitten.SKn 2 k ∧ k.status = 0}) :
    (sweepSolve s k).s.vars = s.vars := rfl

theorem sweepRefine_bstep (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) :
    BStep s sw s (sweepRefine s sw k hs) :=
  ⟨(sweepRefine_step s sw k hs).1, (sweepRefine_step s sw k hs).2, rfl⟩

theorem sweepBackboneSolved_step (sw : Sweeper) (r : SolveR) :
    BStep r.s sw (sweepBackboneSolved sw r).2.1 (sweepBackboneSolved sw r).2.2.1 := by
  unfold sweepBackboneSolved
  split
  · exact sweepRefine_bstep _ _ _ _
  split
  · rename_i hr
    have h := saveAddClearCore_step r.s sw r.k (r.hs.trans hr)
    generalize saveAddClearCore r.s sw r.k (r.hs.trans hr) = R at h ⊢
    obtain ⟨s', sw', k'⟩ := R
    exact h
  · exact BStep.refl _ _

theorem sweepBackboneFlipped_step (s : Solver) (sw : Sweeper) (lit : Lit) (hb : Kitten.ExtLitOK (NOT lit))
    (F : Bool × SKit) :
    BStep s sw (sweepBackboneFlipped s sw lit hb F).2.1 (sweepBackboneFlipped s sw lit hb F).2.2.1 := by
  unfold sweepBackboneFlipped
  dsimp only
  split
  · exact BStep.refl _ _
  · have h := sweepBackboneSolved_step sw (sweepSolve s ⟨(sweepAssume ⟨F.2.1, F.2.2⟩ (Nat.zero_le _) (NOT lit) hb).1,
      (sweepAssume ⟨F.2.1, F.2.2⟩ (Nat.zero_le _) (NOT lit) hb).2.1.mono (by omega),
      (sweepAssume ⟨F.2.1, F.2.2⟩ (Nat.zero_le _) (NOT lit) hb).2.2⟩)
    exact ⟨h.1, h.2.1, h.2.2.trans (sweepSolve_vars _ _)⟩

theorem sweepBackboneCandidate_step (s : Solver) (sw : Sweeper) (k : SKit) (lit : Lit)
    (hb : Kitten.ExtLitOK (NOT lit)) :
    BStep s sw (sweepBackboneCandidate s sw k lit hb).2.1 (sweepBackboneCandidate s sw k lit hb).2.2.1 := by
  unfold sweepBackboneCandidate
  dsimp only
  split
  · exact BStep.refl _ _
  · exact sweepBackboneFlipped_step s sw lit hb _

theorem sweepBackboneLoop_step : ∀ (n : Nat) (s : Solver) (sw : Sweeper) (k : SKit) (hb : BbLt sw.backbone),
    sw.backbone.size = n →
      BStep s sw (sweepBackboneLoop s sw k hb).2.1 (sweepBackboneLoop s sw k hb).2.2.1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s sw k hb hn
  rw [sweepBackboneLoop]
  have hf := flipBackboneLiterals_step s sw k
  have hf2 := flipBackboneLiterals_bb s sw k hb
  have hc1 : BStep s sw s (flipBackboneLiterals s sw k).1 := ⟨hf.1, hf.2, rfl⟩
  split
  · exact BStep.refl _ _
  split
  · exact BStep.refl _ _
  dsimp only
  split
  · exact hc1
  split
  · exact hc1
  rename_i he
  have hne : 0 < (flipBackboneLiterals s sw k).1.backbone.size := by
    cases hz : (flipBackboneLiterals s sw k).1.backbone.size with
    | zero => simp [Array.isEmpty, hz] at he
    | succ n => omega
  have hpop : BStep s (flipBackboneLiterals s sw k).1 s
      { (flipBackboneLiterals s sw k).1 with backbone := (flipBackboneLiterals s sw k).1.backbone.pop } :=
    ⟨SwStep.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun x hx => by rw [Array.toList_pop] at hx; exact List.dropLast_subset _ hx) rfl,
      fun hp => PartRoots.of_eq hp rfl rfl, rfl⟩
  have hsz : ({ (flipBackboneLiterals s sw k).1 with
      backbone := (flipBackboneLiterals s sw k).1.backbone.pop } : Sweeper).backbone.size < n := by
    show (flipBackboneLiterals s sw k).1.backbone.pop.size < n
    rw [Array.size_pop]; omega
  have hc2 := hc1.trans hpop
  split
  · exact hc2.trans (ih _ hsz _ _ _ _ rfl)
  · have hlt : (flipBackboneLiterals s sw k).1.backbone.back!.toNat < 2 ^ 31 :=
      back!_lt hf2.1 (by simpa using he)
    have hcand := sweepBackboneCandidate_step s
      { (flipBackboneLiterals s sw k).1 with backbone := (flipBackboneLiterals s sw k).1.backbone.pop }
      (flipBackboneLiterals s sw k).2 (flipBackboneLiterals s sw k).1.backbone.back! (extLitOK_NOT hlt)
    refine (hc2.trans hcand).trans ?_
    exact ih _ (Nat.lt_of_le_of_lt (sweepBackboneCandidate_bb _ _ _ _ _ (bbLt_pop hf2.1)).2 hsz) _ _ _ _ rfl

/-! ### Equivalences -/

theorem rootCount_congr {sw sw' : Sweeper} (h : sw'.reprs = sw.reprs) (n : Nat) :
    rootCount sw' n = rootCount sw n := by
  unfold rootCount; rw [h]

theorem NOT_eq (x : Lit) : NOT x = x ^^^ 1 := rfl

theorem not_div2 (x : Lit) : NOT x / 2 = x / 2 := by
  apply UInt32.toNat_inj.mp
  rw [sw_div2_toNat, sw_div2_toNat, NOT_eq, Kitten.toNat_xor_one, Kitten.xor_one_div]

theorem map_inj_of_nodup {f : Lit → Lit} : ∀ {L : List Lit}, (L.map f).Nodup →
    ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y
  | [], _, x, hx, _, _, _ => absurd hx List.not_mem_nil
  | a :: L, h, x, hx, y, hy, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨y, hy', e.symm⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨x, hx', e⟩) h.1
    · exact map_inj_of_nodup h.2 x hx' y hy' e

/-- The representative `smaller` of `larger`: `larger` stops being a representative, and the
  schedule gets at most one more variable. -/
theorem sweepEquivalenceRepr_step (s : Solver) (sw : Sweeper) (smaller larger : Lit)
    (hlt : smaller.toNat / 2 < larger.toNat / 2) (hpr : PartRoots sw) (hl : larger ∈ sw.partition.toList)
    (hni : larger ≠ INVALID_LIT)
    (hrm : ∀ y ∈ (sweepRemove sw larger).partition.toList, y ≠ INVALID_LIT →
      y ∈ sw.partition.toList ∧ y ≠ larger ∧ y ≠ NOT larger) :
    CStep s sw (sweepEquivalenceRepr s sw smaller larger hlt).1 (sweepEquivalenceRepr s sw smaller larger hlt).2 := by
  have hroot : sw.reprs.1[larger.toNat]! = larger := hpr larger hl hni
  have hsl : smaller ≠ larger := fun e => by rw [e] at hlt; omega
  have hev : sw.reprs.1.size % 2 = 0 := sw.reprs.2.1
  have eR : (sw.reprs.1.set! larger.toNat smaller).set! (NOT larger).toNat (NOT smaller) =
      (sw.reprs.1.set! larger.toNat smaller).set! (larger ^^^ 1).toNat (smaller ^^^ 1) := rfl
  have hR : RootMono sw.reprs.1 ((sw.reprs.1.set! larger.toNat smaller).set! (NOT larger).toNat (NOT smaller)) := by
    rw [eR]; exact rootMono_set2 _ hev larger smaller hsl
  unfold sweepEquivalenceRepr
  dsimp only
  generalize ht : substituteConnectedClauses (substituteConnectedClauses s larger smaller) (NOT larger)
    (NOT smaller) = t
  have htv : t.vars = s.vars := by rw [← ht, substituteConnectedClauses_vars, substituteConnectedClauses_vars]
  generalize hs1 : ({ sw with reprs := ⟨_, reprOK_link sw.reprs.2 smaller larger hlt⟩ } : Sweeper) = sw1
  have hP : (sweepRemove sw1 larger).partition = (sweepRemove sw larger).partition := by
    rw [← hs1]; exact sweepRemove_part rfl larger
  have e2 : sweepRemove sw1 larger = { sw1 with partition := (sweepRemove sw larger).partition } := by
    rw [← hP]; unfold sweepRemove; rfl
  obtain ⟨p, n, f, l, eS⟩ := scheduleInner_eq t (sweepRemove sw1 larger) (IDX smaller)
  have hr3 : (scheduleInner t (sweepRemove sw1 larger) (IDX smaller)).reprs.1 =
      (sw.reprs.1.set! larger.toNat smaller).set! (NOT larger).toNat (NOT smaller) := by
    rw [eS, e2, ← hs1]
  have hp3 : (scheduleInner t (sweepRemove sw1 larger) (IDX smaller)).partition =
      (sweepRemove sw larger).partition := by rw [eS, e2]
  refine ⟨⟨by rw [hr3]; exact hR, fun V L hL hsz hV0 => ?_, by rw [eS, e2, ← hs1], by rw [eS, e2, ← hs1],
    by rw [eS, e2, ← hs1], fun x hx hi => ?_, fun x hx => ?_, by rw [eS, e2, ← hs1]⟩, fun x hx hi => ?_, htv⟩
  · -- the measure
    have hL2 : SchedL V (sweepRemove sw1 larger) L := hL.congr (by rw [e2, ← hs1]) (by rw [e2, ← hs1])
      (by rw [e2, ← hs1]) (by rw [e2, ← hs1])
    have hlsz : larger.toNat < sw.reprs.1.size := by
      by_cases hc : larger.toNat < sw.reprs.1.size
      · exact hc
      · exfalso
        rw [getElem!_neg sw.reprs.1 larger.toNat hc] at hroot
        have : larger.toNat = 0 := by rw [← hroot]; rfl
        omega
    have hi : (IDX smaller).toNat < V := by rw [sw_IDX_toNat]; omega
    obtain ⟨L', hL', hlen⟩ := scheduleInner_sched hL2 t (IDX smaller) hi
    refine ⟨L', hL', ?_⟩
    have hvV : larger.toNat / 2 < V := by omega
    have hu := ofNat_2i hvV (Nat.le_of_lt hL.vb)
    have hux : UInt32.ofNat (2 * (larger.toNat / 2)) = larger ∨
        UInt32.ofNat (2 * (larger.toNat / 2)) = larger ^^^ 1 := by
      by_cases hp2 : larger.toNat % 2 = 0
      · left; apply UInt32.toNat_inj.mp; rw [hu]; omega
      · right; apply UInt32.toNat_inj.mp; rw [hu, Kitten.toNat_xor_one, Kitten.xor_one]; split <;> omega
    have hne1 : larger ^^^ 1 ≠ larger := u32_xor1_ne larger
    generalize hw : UInt32.ofNat (2 * (larger.toNat / 2)) = w at hu hux
    have h1 : sw.reprs.1[2 * (larger.toNat / 2)]! = w := by
      rw [← hu]
      rcases hux with e | e <;> subst e
      · exact hroot
      · rw [Kitten.toNat_xor_one, sw.reprs.2.2.2 _ hlsz, hroot]
    have h2 : (sweepRemove sw1 larger).reprs.1[2 * (larger.toNat / 2)]! ≠ w := by
      rw [e2, ← hs1]
      show ((sw.reprs.1.set! larger.toNat smaller).set! (larger ^^^ 1).toNat (smaller ^^^ 1))[2 * (larger.toNat / 2)]! ≠ _
      rw [← hu, get_set2 _ hev]
      rcases hux with e | e <;> subst e
      · rw [ite_eq_left ⟨hlsz, rfl⟩]; exact hsl
      · rw [ite_eq_right (fun h => hne1 h.2), ite_eq_left ⟨hlsz, rfl⟩]
        exact fun h => hsl (u32_xor1_inj h)
    rw [← hw] at h1 h2
    have hmono : RootMono sw.reprs.1 (sweepRemove sw1 larger).reprs.1 := by
      rw [e2, ← hs1]; exact hR
    have hlt2 := rootCount_lt hmono V (Nat.le_of_lt hL.vb) _ hvV h1 h2
    have hc3 : rootCount (scheduleInner t (sweepRemove sw1 larger) (IDX smaller)) V =
        rootCount (sweepRemove sw1 larger) V := rootCount_congr (by rw [eS]) V
    unfold measL
    omega
  · rw [hp3] at hx; exact (hrm x hx hi).1
  · rw [eS, e2, ← hs1] at hx; exact hx
  · rw [hp3] at hx
    obtain ⟨-, hx1, hx2⟩ := hrm x hx hi
    rw [hr3, eR, get_set2 _ hev, ite_eq_right (fun h => hx1 h.2), ite_eq_right (fun h => hx2 h.2)]
    exact hpr x (hrm x hx hi).1 hi

theorem sweepEquivalenceCores_eq (s : Solver) (sw : Sweeper) (lit other : Lit) :
    CoreEq sw (sweepEquivalenceCores s sw lit other).2 ∧ (sweepEquivalenceCores s sw lit other).1.vars = s.vars := by
  unfold sweepEquivalenceCores
  dsimp only
  have a1 := addCore_eq (s.incSweepEquivalences) sw 0
  have a2 := addCore_vars (s.incSweepEquivalences) sw 0
  generalize addCore (s.incSweepEquivalences) sw 0 = r0 at a1 a2
  have b1 := clearCore_eq (addBinary r0.1 lit (NOT other)) r0.2 0
  generalize clearCore (addBinary r0.1 lit (NOT other)) r0.2 0 = c0 at b1
  have d1 := addCore_eq (addBinary r0.1 lit (NOT other)) c0 1
  have d2 := addCore_vars (addBinary r0.1 lit (NOT other)) c0 1
  generalize addCore (addBinary r0.1 lit (NOT other)) c0 1 = r1 at d1 d2
  have e1 := clearCore_eq (addBinary r1.1 (NOT lit) other) r1.2 1
  refine ⟨a1.trans (b1.trans (d1.trans e1)), ?_⟩
  show (addBinary r1.1 (NOT lit) other).vars = s.vars
  unfold addBinary at d2 ⊢
  rw [newBinaryClause_vars, d2, newBinaryClause_vars, a2]
  rfl

theorem blocks_snoc_mem {cs0 : List (List Lit)} {M : List Lit} {y : Lit} (h : y ∈ Blocks (cs0 ++ [M]))
    (hy : y ≠ INVALID_LIT) : y ∈ Blocks cs0 ++ M := by
  rw [blocks_append] at h
  simp only [Blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hy

/-- `sweep_remove` of one of the last two literals of the partition: the other literals stay, of
  other variables. -/
theorem remove_ok {sw : Sweeper} {cs0 : List (List Lit)} {pre : List Lit} {lit other : Lit}
    (h : LastOK sw.partition cs0 pre lit other) (hv : lit.toNat / 2 ≠ other.toNat / 2) (x : Lit)
    (hx : x = lit ∨ x = other) :
    x ∈ sw.partition.toList ∧ x ≠ INVALID_LIT ∧
      ∀ y ∈ (sweepRemove sw x).partition.toList, y ≠ INVALID_LIT →
        y ∈ sw.partition.toList ∧ y ≠ x ∧ y ≠ NOT x := by
  have hnm := last_not_mem h.lok
  have hF : ((cs0.flatten ++ (pre ++ [lit, other])).map (· / 2)).Nodup := by
    have := h.lok.2; simpa using this
  have hmemP : ∀ y, y ∈ Blocks cs0 ++ (pre ++ [lit, other]) → y ∈ sw.partition.toList := by
    intro y hy
    rw [(part_shape h.cs).1]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    rcases hy with h1 | h1 | h1 | h1 <;> simp [h1]
  have hmemF : ∀ y, y ∈ Blocks cs0 ++ (pre ++ [lit, other]) → y ≠ INVALID_LIT →
      y ∈ cs0.flatten ++ (pre ++ [lit, other]) := by
    intro y hy hi
    rcases List.mem_append.mp hy with hy | hy
    · rcases mem_blocks hy with e | e
      · exact absurd e hi
      · exact List.mem_append_left _ e
    · exact List.mem_append_right _ hy
  have hxF : x ∈ Blocks cs0 ++ (pre ++ [lit, other]) := by rcases hx with rfl | rfl <;> simp
  have hxi : x ≠ INVALID_LIT := h.lok.ne (by rcases hx with rfl | rfl <;> simp)
  have hgen : ∀ y, y ∈ Blocks cs0 ++ (pre ++ [lit, other]) → y ≠ INVALID_LIT → y ≠ x →
      y ∈ sw.partition.toList ∧ y ≠ x ∧ y ≠ NOT x := by
    intro y hy hi hyx
    refine ⟨hmemP y hy, hyx, fun e => hyx ?_⟩
    exact map_inj_of_nodup hF y (hmemF y hy hi) x (hmemF x hxF hxi) (by rw [e, not_div2])
  have hvo : lit ≠ other := fun e => hv (by rw [e])
  have hsub : ∀ y z, y ∈ Blocks cs0 ++ (pre ++ [z]) → (z = lit ∨ z = other) →
      y ∈ Blocks cs0 ++ (pre ++ [lit, other]) := by
    intro y z hy hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    rcases hz with rfl | rfl <;> rcases hy with h1 | h1 | h1 <;> simp [h1]
  refine ⟨hmemP x hxF, hxi, fun y hy hi => ?_⟩
  rcases hx with rfl | rfl
  · have hrm := sweepRemove_spec sw (A := cs0) (B := []) (P := pre) (Q := [other])
      (h.cs.trans (by simp)) hnm.1 h.pre
      (by intro y hy; simp at hy; rw [hy]; exact h.lok.ne (by simp))
      (h.lok.ne (by simp))
    rw [hrm] at hy
    have hy' : y ∈ Blocks cs0 ++ (pre ++ [other]) := by
      split at hy
      · simp only [List.append_nil] at hy; exact List.mem_append_left _ hy
      · first | exact blocks_snoc_mem hy hi | exact blocks_snoc_mem (by simpa using hy) hi
    have hyl : y ≠ x := by
      intro e
      rw [e] at hy'
      rcases List.mem_append.mp hy' with h1 | h1
      · exact hnm.1 (List.mem_append_left _ h1)
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact hnm.1 (List.mem_append_right _ h2)
        · exact hvo (List.mem_singleton.mp h2)
    exact hgen y (hsub y other hy' (Or.inr rfl)) hi hyl
  · have hrm := sweepRemove_spec sw (A := cs0) (B := []) (P := pre ++ [lit]) (Q := [])
      (h.cs.trans (by simp)) hnm.2
      (by intro y hy; simp at hy; rcases hy with hy | hy
          · exact h.pre y hy
          · rw [hy]; exact h.lok.ne (by simp))
      (fun y hy => absurd hy List.not_mem_nil) (h.lok.ne (by simp))
    rw [hrm] at hy
    have hy' : y ∈ Blocks cs0 ++ (pre ++ [lit]) := by
      split at hy
      · simp only [List.append_nil] at hy; exact List.mem_append_left _ hy
      · first | exact blocks_snoc_mem hy hi | exact blocks_snoc_mem (by simpa using hy) hi
    have hyo : y ≠ x := fun e => hnm.2 (by rw [e] at hy'; exact hy')
    exact hgen y (hsub y lit hy' (Or.inl rfl)) hi hyo

/-- `sweep_equivalence`: the cores, the binary clauses and the representative. -/
theorem sweepEquivalence_step (s : Solver) (sw : Sweeper) (lit other : Lit) (hv : lit.toNat / 2 ≠ other.toNat / 2)
    {cs0 : List (List Lit)} {pre : List Lit} (h : LastOK sw.partition cs0 pre lit other) (hp : PartRoots sw) :
    CStep s sw (sweepEquivalence s sw lit other hv).1 (sweepEquivalence s sw lit other hv).2 := by
  have hc := sweepEquivalenceCores_eq s sw lit other
  unfold sweepEquivalence
  generalize sweepEquivalenceCores s sw lit other = r at hc ⊢
  obtain ⟨hce, hcv⟩ := hc
  have hcs : CStep s sw r.1 r.2 := (hce.bstep hcv).cstep hp
  have hP : r.2.partition = sw.partition := by obtain ⟨c0, c1, e⟩ := hce; rw [e]
  have h' : LastOK r.2.partition cs0 pre lit other := h.congr hP
  split
  · obtain ⟨a1, a2, a3⟩ := remove_ok h' hv other (Or.inr rfl)
    exact hcs.trans (sweepEquivalenceRepr_step r.1 r.2 lit other _ hcs.2.1 a1 a2 a3)
  · obtain ⟨a1, a2, a3⟩ := remove_ok h' hv lit (Or.inl rfl)
    exact hcs.trans (sweepEquivalenceRepr_step r.1 r.2 other lit _ hcs.2.1 a1 a2 a3)

theorem sweepSolve2_vars (s : Solver) (k : SKit) (a b : Lit) (ha : Kitten.ExtLitOK a) (hb : Kitten.ExtLitOK b) :
    (sweepSolve2 s k a b ha hb).s.vars = s.vars := rfl

theorem core0_eq (sw : Sweeper) : CoreEq sw { sw with core0 := #[] } := ⟨#[], sw.core1, rfl⟩

theorem secSolved2_step (sw : Sweeper) (lit other : Lit) (hv : lit.toNat / 2 ≠ other.toNat / 2)
    (r2 : SolveR) {cs0 : List (List Lit)} {pre : List Lit}
    (h : LastOK sw.partition cs0 pre lit other) (hp : PartRoots sw) :
    CStep r2.s sw (secSolved2 sw lit other hv r2).2.1 (secSolved2 sw lit other hv r2).2.2.1 := by
  unfold secSolved2
  split
  · rename_i hq
    have h1 := sweepRefine_bstep r2.s sw r2.k (r2.hs.trans hq)
    exact (h1.trans ((core0_eq _).bstep rfl)).cstep hp
  split
  · exact ((core0_eq sw).bstep rfl).cstep hp
  · rename_i hq0
    have hq20 : r2.res = 20 := Classical.not_not.mp hq0
    have d1 := saveCore_eq r2.s sw r2.k (r2.hs.trans hq20) 1
    have hc : CStep r2.s sw r2.s (saveCore r2.s sw r2.k (r2.hs.trans hq20) 1).1 := (d1.bstep rfl).cstep hp
    have hP : (saveCore r2.s sw r2.k (r2.hs.trans hq20) 1).1.partition = sw.partition := by
      obtain ⟨c0, c1, e⟩ := d1; rw [e]
    exact hc.trans (sweepEquivalence_step r2.s _ lit other hv (h.congr hP) hc.2.1)

theorem secSolved1_step (sw : Sweeper) (lit other : Lit) (hl : Kitten.ExtLitOK lit)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2)
    (r : SolveR) {cs0 : List (List Lit)} {pre : List Lit}
    (h : LastOK sw.partition cs0 pre lit other) (hp : PartRoots sw) :
    CStep r.s sw (secSolved1 sw lit other hl ho' hv r).2.1 (secSolved1 sw lit other hl ho' hv r).2.2.1 := by
  unfold secSolved1
  split
  · rename_i hr
    exact (sweepRefine_bstep r.s sw r.k (r.hs.trans hr)).cstep hp
  split
  · exact CStep.refl _ _ hp
  · rename_i hr0
    have hr20 : r.res = 20 := Classical.not_not.mp hr0
    have d1 := saveCore_eq r.s sw r.k (r.hs.trans hr20) 0
    have hc : CStep r.s sw r.s (saveCore r.s sw r.k (r.hs.trans hr20) 0).1 := (d1.bstep rfl).cstep hp
    have hP : (saveCore r.s sw r.k (r.hs.trans hr20) 0).1.partition = sw.partition := by
      obtain ⟨c0, c1, e⟩ := d1; rw [e]
    have h2 := secSolved2_step (saveCore r.s sw r.k (r.hs.trans hr20) 0).1 lit other hv
      (sweepSolve2 r.s (saveCore r.s sw r.k (r.hs.trans hr20) 0).2 lit (NOT other) hl ho') (h.congr hP) hc.2.1
    exact hc.trans ⟨h2.1, h2.2.1, h2.2.2.trans (sweepSolve2_vars _ _ _ _ _ _)⟩

theorem lsub_refl (a : Array Lit) : LSub a a := fun _ hx _ => hx

theorem lsub_shrink {a P : Array Lit} (h : LSub a P) (n : Nat) : LSub (a.shrink n) P :=
  fun x hx hi => h x (mem_shrink_lit hx) hi

theorem lsub_set {a P : Array Lit} (h : LSub a P) (i : Nat) {v : Lit} (hv : v = INVALID_LIT ∨ v ∈ P.toList) :
    LSub (a.set! i v) P := by
  intro x hx hi
  rcases mem_set!_lit hx with hx | hx
  · exact h x hx hi
  · rw [hx] at hi ⊢; exact hv.resolve_left hi

theorem lsub_ite {c : Prop} [Decidable c] {a b P : Array Lit} (h1 : LSub a P) (h2 : LSub b P) :
    LSub (if c then a else b) P := by
  split
  · exact h1
  · exact h2

theorem part_cstep (s : Solver) {sw : Sweeper} {P : Array Lit} (h : LSub P sw.partition) (hp : PartRoots sw) :
    CStep s sw s { sw with partition := P } :=
  ⟨(part_step h).1, (part_step h).2 hp, rfl⟩

theorem secFlipped_step (s : Solver) (sw : Sweeper) (lit other : Lit)
    (hl : Kitten.ExtLitOK lit) (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2) (F : Nat × SKit)
    {cs0 : List (List Lit)} {pre : List Lit} (h : LastOK sw.partition cs0 pre lit other) (hp : PartRoots sw) :
    CStep s sw (secFlipped s sw lit other hl hl' ho ho' hv F).2.1
      (secFlipped s sw lit other hl hl' ho ho' hv F).2.2.1 := by
  obtain ⟨n, kf⟩ := F
  have ho_mem : other ∈ sw.partition.toList := by rw [(part_shape h.cs).1]; simp
  unfold secFlipped
  dsimp only
  by_cases hn1 : (n == 1) = true
  · rw [ite_eq_left hn1]
    exact part_cstep s (lsub_ite (lsub_shrink (lsub_refl _) _)
      (lsub_shrink (lsub_set (lsub_set (lsub_refl _) _ (Or.inr ho_mem)) _ (Or.inl rfl)) _)) hp
  rw [ite_eq_right hn1]
  by_cases hn2 : (n == 2) = true
  · rw [ite_eq_left hn2]
    exact part_cstep s (lsub_ite (lsub_shrink (lsub_refl _) _)
      (lsub_shrink (lsub_set (lsub_refl _) _ (Or.inl rfl)) _)) hp
  rw [ite_eq_right hn2]
  have h1 := secSolved1_step sw lit other hl ho' hv (sweepSolve2 s kf (NOT lit) other hl' ho) h hp
  exact ⟨h1.1, h1.2.1, h1.2.2.trans (sweepSolve2_vars _ _ _ _ _ _)⟩

/-- The literals of a partition with the invariant, its last two literals `lit` and `other`. -/
theorem lastOK_of {sw : Sweeper} (hpo : PartOK sw.partition) (h3 : sw.partition.size > 2) {lit other : Lit}
    (hlit : lit = sw.partition[sw.partition.size - 3]!) (hother : other = sw.partition[sw.partition.size - 2]!) :
    ∃ cs0 pre, LastOK sw.partition cs0 pre lit other := by
  obtain ⟨cs, hcs, hc2, hlok⟩ := hpo
  have hc2' : ∀ c ∈ cs, 2 ≤ c.length := hc2.resolve_right (by omega)
  obtain ⟨cs0, pre, a, b, rfl⟩ := last_class hcs hc2' (by omega)
  obtain ⟨e, hsz⟩ := part_shape hcs
  obtain ⟨ea, eb⟩ := part_lit e hsz
  have hla : lit = a := hlit.trans ea
  have hob : other = b := hother.trans eb
  subst hla hob
  exact ⟨cs0, pre, hcs, hlok, fun c hc => hc2' c (by simp [hc]), fun x hx => hlok.ne (by simp [hx])⟩

theorem sweepEquivalenceCandidates_step (s : Solver) (sw : Sweeper) (k : SKit) (lit other : Lit)
    (hl : Kitten.ExtLitOK lit) (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2)
    (hpo : PartOK sw.partition) (h3 : sw.partition.size > 2)
    (hlit : lit = sw.partition[sw.partition.size - 3]!) (hother : other = sw.partition[sw.partition.size - 2]!)
    (hp : PartRoots sw) :
    CStep s sw (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.1
      (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.2.1 := by
  obtain ⟨cs0, pre, h⟩ := lastOK_of hpo h3 hlit hother
  unfold sweepEquivalenceCandidates
  exact secFlipped_step s sw lit other hl hl' ho ho' hv _ h hp

/-! ### The partition loop and the candidates -/

/-- The partition loop keeps `PartRoots` and the certificate of the partition. -/
theorem sweepPartitionLoop_step (s : Solver) (sw : Sweeper) (k : SKit) (hp : PartPre sw k) :
    PartRoots sw → CStep s sw (sweepPartitionLoop s sw k hp).1 (sweepPartitionLoop s sw k hp).2.1 ∧
      PartPre (sweepPartitionLoop s sw k hp).2.1 (sweepPartitionLoop s sw k hp).2.2 := by
  fun_induction sweepPartitionLoop s sw k hp with
  | case1 s sw k hp => exact fun hpr => ⟨CStep.refl s sw hpr, hp⟩
  | case2 s sw k hp => exact fun hpr => ⟨CStep.refl s sw hpr, hp⟩
  | case3 s sw k hp he hc f hf =>
    exact fun hpr => ⟨⟨(flipPartitionLiterals_step s sw k).1, (flipPartitionLiterals_step s sw k).2 hpr, rfl⟩, hf.1⟩
  | case4 s sw k hp he hc f hf =>
    exact fun hpr => ⟨⟨(flipPartitionLiterals_step s sw k).1, (flipPartitionLiterals_step s sw k).2 hpr, rfl⟩, hf.1⟩
  | case5 s sw k hp he hc f hf sw1 k1 h1 h2 h3 size lit other hl r hr ih =>
    intro hpr
    have c1 : CStep s sw s sw1 :=
      ⟨(flipPartitionLiterals_step s sw k).1, (flipPartitionLiterals_step s sw k).2 hpr, rfl⟩
    have c2 := sweepEquivalenceCandidates_step s sw1 k1 lit other hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2
      hf.1.part h3 rfl rfl c1.2.1
    exact ⟨(c1.trans c2).trans (ih c2.2.1).1, (ih c2.2.1).2⟩
  | case6 s sw k hp he hc f hf sw1 k1 h1 h2 h3 ih =>
    intro hpr
    have c1 : CStep s sw s sw1 :=
      ⟨(flipPartitionLiterals_step s sw k).1, (flipPartitionLiterals_step s sw k).2 hpr, rfl⟩
    have c2 : CStep s sw1 s { sw1 with partition := #[] } :=
      part_cstep s (fun x hx _ => absurd hx (by simp)) c1.2.1
    exact ⟨(c1.trans c2).trans (ih c2.2.1).1, (ih c2.2.1).2⟩

/-- The facts of a step of a round on the sweeper without the partition and the backbone. -/
structure RStep (sw sw' : Sweeper) : Prop where
  roots : RootMono sw.reprs.1 sw'.reprs.1
  meas : ∀ V L, SchedL V sw L → sw.reprs.1.size = 2 * V → 0 < V →
    ∃ L', SchedL V sw' L' ∧ measL V sw' L' ≤ measL V sw L
  depths : sw'.depths = sw.depths
  vars : sw'.vars = sw.vars
  ldep : sw'.limDepth = sw.limDepth
  refs : sw'.refs = sw.refs

theorem SwStep.toR {sw sw' : Sweeper} (h : SwStep sw sw') : RStep sw sw' :=
  ⟨h.roots, h.meas, h.depths, h.vars, h.ldep, h.refs⟩

theorem RStep.trans {a b c : Sweeper} (h1 : RStep a b) (h2 : RStep b c) : RStep a c := by
  refine ⟨h1.roots.trans h2.roots, fun V L h hs hv => ?_, h2.depths.trans h1.depths, h2.vars.trans h1.vars,
    h2.ldep.trans h1.ldep, h2.refs.trans h1.refs⟩
  obtain ⟨L1, a1, a2⟩ := h1.meas V L h hs hv
  obtain ⟨L2, b1, b2⟩ := h2.meas V L1 a1 (by rw [h1.roots.1]; exact hs) hv
  exact ⟨L2, b1, Nat.le_trans b2 a2⟩

/-- The literals of the candidates of `init_backbone_and_partition`. -/
def InitLit (s : Solver) (sw : Sweeper) (y : Lit) : Prop :=
  ∃ idx ∈ sw.vars.toList, s.isActive idx = true ∧ (y = LIT idx ∨ y = NOT (LIT idx))

theorem initBackboneAndPartition_inv (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) :
    (∃ b p, initBackboneAndPartition s sw k hs = { sw with backbone := b, partition := p }) ∧
    (∀ y ∈ (initBackboneAndPartition s sw k hs).partition.toList, y ≠ INVALID_LIT →
      y ∈ sw.partition.toList ∨ InitLit s sw y) ∧
    (∀ y ∈ (initBackboneAndPartition s sw k hs).backbone.toList, y ∈ sw.backbone.toList ∨ InitLit s sw y) := by
  have key : ∀ (L : List UInt32) (sw' : Sweeper), (∀ x ∈ L, x ∈ sw.vars.toList) →
      (∃ b p, sw' = { sw with backbone := b, partition := p }) →
      (∀ y ∈ sw'.partition.toList, y ≠ INVALID_LIT → y ∈ sw.partition.toList ∨ InitLit s sw y) →
      (∀ y ∈ sw'.backbone.toList, y ∈ sw.backbone.toList ∨ InitLit s sw y) →
      (∃ b p, L.foldl (initCandidate s k hs) sw' = { sw with backbone := b, partition := p }) ∧
      (∀ y ∈ (L.foldl (initCandidate s k hs) sw').partition.toList, y ≠ INVALID_LIT →
        y ∈ sw.partition.toList ∨ InitLit s sw y) ∧
      (∀ y ∈ (L.foldl (initCandidate s k hs) sw').backbone.toList, y ∈ sw.backbone.toList ∨ InitLit s sw y) := by
    intro L
    induction L with
    | nil => intro sw' _ h0 h1 h2; exact ⟨h0, h1, h2⟩
    | cons x L ih =>
      intro sw' hL h0 h1 h2
      simp only [List.foldl_cons]
      have hx := hL x (List.mem_cons_self ..)
      apply ih _ (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      · obtain ⟨b, p, e⟩ := h0
        unfold initCandidate
        split
        · exact ⟨b, p, e⟩
        · subst e; exact ⟨_, _, rfl⟩
      · unfold initCandidate
        split
        · exact h1
        · rename_i hact
          intro y hy hi
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | hy
          · exact h1 y hy hi
          · right; refine ⟨x, hx, by simpa using hact, ?_⟩
            rw [hy]; split
            · exact Or.inr rfl
            · exact Or.inl rfl
      · unfold initCandidate
        split
        · exact h2
        · rename_i hact
          intro y hy
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | hy
          · exact h2 y hy
          · right; refine ⟨x, hx, by simpa using hact, ?_⟩
            rw [hy]; split
            · exact Or.inr rfl
            · exact Or.inl rfl
  unfold initBackboneAndPartition
  dsimp only
  rw [← Array.foldl_toList]
  obtain ⟨⟨b, p, e⟩, h1, h2⟩ := key sw.vars.toList sw (fun x hx => hx) ⟨sw.backbone, sw.partition, rfl⟩
    (fun y hy _ => Or.inl hy) (fun y hy => Or.inl hy)
  refine ⟨⟨b, p.push INVALID_LIT, by rw [e]⟩, fun y hy hi => ?_, h2⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | hy
  · exact h1 y hy hi
  · exact absurd hy hi

theorem initBackboneAndPartition_fields (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) :
    (initBackboneAndPartition s sw k hs).reprs = sw.reprs ∧ (initBackboneAndPartition s sw k hs).refs = sw.refs ∧
      (initBackboneAndPartition s sw k hs).core0 = sw.core0 ∧ (initBackboneAndPartition s sw k hs).core1 = sw.core1 ∧
      (initBackboneAndPartition s sw k hs).vars = sw.vars := by
  obtain ⟨b, p, e⟩ := (initBackboneAndPartition_inv s sw k hs).1
  rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem root_not {r : Array UInt32} (h : ReprOK r) (hz : 0 < r.size) {x : UInt32} (hx : r[x.toNat]! = x) :
    x.toNat < r.size ∧ r[(NOT x).toNat]! = NOT x := by
  have hlt : x.toNat < r.size := by
    by_cases hc : x.toNat < r.size
    · exact hc
    · exfalso
      rw [getElem!_neg r x.toNat hc] at hx
      have : x.toNat = 0 := by rw [← hx]; rfl
      omega
  refine ⟨hlt, ?_⟩
  rw [NOT_eq, Kitten.toNat_xor_one, h.2.2 _ hlt, hx]

theorem idx_lit (x : UInt32) (h : x.toNat < 2 ^ 31) : IDX (LIT x) = x ∧ IDX (NOT (LIT x)) = x := by
  have e := sw_LIT_toNat x h
  have en : (NOT (LIT x)).toNat = 2 * x.toNat + 1 := by
    rw [NOT_eq, Kitten.toNat_xor_one, Kitten.xor_one, e]
    split <;> omega
  refine ⟨UInt32.toNat_inj.mp ?_, UInt32.toNat_inj.mp ?_⟩
  · rw [sw_IDX_toNat, e]; omega
  · rw [sw_IDX_toNat, en]; omega

/-- `init_backbone_and_partition` adds the literals of active variables of the environment. -/
theorem initBackboneAndPartition_mem (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10)
    (hp : sw.partition = #[]) (hv : ∀ x ∈ sw.vars.toList, x.toNat < 2 ^ 31) :
    (∀ x ∈ (initBackboneAndPartition s sw k hs).partition.toList, x ≠ INVALID_LIT →
      s.isActive (IDX x) = true ∧ IDX x ∈ sw.vars.toList) ∧
    (∀ x ∈ (initBackboneAndPartition s sw k hs).backbone.toList,
      x ∈ sw.backbone.toList ∨ (s.isActive (IDX x) = true ∧ IDX x ∈ sw.vars.toList)) ∧
    (initBackboneAndPartition s sw k hs).vars = sw.vars := by
  obtain ⟨-, h1, h2⟩ := initBackboneAndPartition_inv s sw k hs
  have hI : ∀ y, InitLit s sw y → s.isActive (IDX y) = true ∧ IDX y ∈ sw.vars.toList := by
    rintro y ⟨idx, hm, ha, hy⟩
    have e := idx_lit idx (hv idx hm)
    rcases hy with rfl | rfl
    · rw [e.1]; exact ⟨ha, hm⟩
    · rw [e.2]; exact ⟨ha, hm⟩
  refine ⟨fun x hx hi => ?_, fun x hx => ?_, (initBackboneAndPartition_fields s sw k hs).2.2.2.2⟩
  · rcases h1 x hx hi with h | h
    · rw [hp] at h; exact absurd h List.not_mem_nil
    · exact hI x h
  · rcases h2 x hx with h | h
    · exact Or.inl h
    · exact Or.inr (hI x h)

theorem initBackboneAndPartition_roots (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10)
    (hr : ∀ idx ∈ sw.vars.toList, sw.reprs.1[(LIT idx).toNat]! = LIT idx) (hp : sw.partition = #[])
    (hz : 0 < sw.reprs.1.size) :
    (initBackboneAndPartition s sw k hs).reprs = sw.reprs ∧ PartRoots (initBackboneAndPartition s sw k hs) := by
  obtain ⟨-, h1, -⟩ := initBackboneAndPartition_inv s sw k hs
  have e := (initBackboneAndPartition_fields s sw k hs).1
  refine ⟨e, fun x hx hi => ?_⟩
  rw [e]
  rcases h1 x hx hi with h | ⟨idx, hm, -, hy⟩
  · rw [hp] at h; exact absurd h List.not_mem_nil
  · rcases hy with rfl | rfl
    · exact hr idx hm
    · exact (root_not sw.reprs.2 hz (hr idx hm)).2

theorem RStep.of_eq {sw sw' : Sweeper} (h0 : sw'.reprs = sw.reprs)
    (e1 : sw'.next = sw.next) (e2 : sw'.prev = sw.prev) (e3 : sw'.first = sw.first) (e4 : sw'.last = sw.last)
    (e5 : sw'.depths = sw.depths) (e6 : sw'.vars = sw.vars) (e7 : sw'.limDepth = sw.limDepth)
    (e8 : sw'.refs = sw.refs) : RStep sw sw' :=
  ⟨by rw [h0]; exact RootMono.refl _, fun V L h _ _ => ⟨L, h.congr e1 e2 e3 e4, by
    unfold measL; rw [rootCount_congr h0]; exact Nat.le_refl _⟩, e5, e6, e7, e8⟩

theorem initBackboneAndPartition_swR (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) :
    RStep sw (initBackboneAndPartition s sw k hs) := by
  obtain ⟨b, p, e⟩ := (initBackboneAndPartition_inv s sw k hs).1
  rw [e]
  exact RStep.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `sweep_variable` after the environment: the representatives only get lost, the measure does not
  grow, the depths and the variables stay, and kitten keeps its termination flag unset. -/
theorem sweepCandidates_step (s : Solver) (sw : Sweeper) (k : SKit) (hk : k.1.status = 0)
    (hb : BbLt sw.backbone) (hv : ∀ x ∈ sw.vars.toList, x.toNat < 2 ^ 30) (hn : sw.vars.toList.Nodup)
    (hp0 : sw.partition = #[]) (hlim : sw.limTicks ≤ k.1.limitTicks)
    (hterm : k.1.kissat.terminated = false)
    (hr : ∀ idx ∈ sw.vars.toList, sw.reprs.1[(LIT idx).toNat]! = LIT idx) (hz : 0 < sw.reprs.1.size) :
    RStep sw (sweepCandidates s sw k hk hb hv hn hp0 hlim hterm).2.1 ∧
      (sweepCandidates s sw k hk hb hv hn hp0 hlim hterm).1.vars = s.vars ∧
      (sweepCandidates s sw k hk hb hv hn hp0 hlim hterm).2.2.1.kissat.terminated = false := by
  have hr1 := sweepSolve_ltk s ⟨k.1, k.2.mono (Nat.zero_le _), hk⟩
  generalize hR : sweepSolve s ⟨k.1, k.2.mono (Nat.zero_le _), hk⟩ = R at hr1
  have hRv : R.s.vars = s.vars := by rw [← hR]; rfl
  unfold sweepCandidates
  simp only [hR]
  split
  · rename_i h10
    have hi := initBackboneAndPartition_inv R.s sw R.k (R.hs.trans h10)
    have hiR := initBackboneAndPartition_swR R.s sw R.k (R.hs.trans h10)
    have hiP := (initBackboneAndPartition_roots R.s sw R.k (R.hs.trans h10) hr hp0 hz).2
    have hb' := initBackboneAndPartition_bb R.s sw R.k (R.hs.trans h10) hb hv
    have hbl := sweepBackboneLoop_step _ R.s _ R.k hb' rfl
    have hbp : PartPre (initBackboneAndPartition R.s sw R.k (R.hs.trans h10)) R.k := by
      have hi2 := initBackboneAndPartition_part R.s sw R.k (R.hs.trans h10) hp0 hn hv
      exact ⟨hi2.1, by rw [hi2.2, hr1.limit]; exact hlim, by rw [hr1.terminated]; exact hterm⟩
    have hbp2 := sweepBackboneLoop_pre _ R.s _ R.k hb' rfl hbp
    split
    · exact ⟨hiR.trans hbl.1.toR, hbl.2.2.trans hRv, hbp2.term⟩
    · have hpl := sweepPartitionLoop_step (sweepBackboneLoop R.s _ R.k hb').2.1 _ _ hbp2 (hbl.2.1 hiP)
      exact ⟨(hiR.trans hbl.1.toR).trans hpl.1.1.toR, hpl.1.2.2.trans (hbl.2.2.trans hRv), hpl.2.term⟩
  split
  · rename_i _ h20
    have hP : PartPre sw R.k := ⟨by rw [hp0]; exact PartOK.empty, by rw [hr1.limit]; exact hlim,
      by rw [hr1.terminated]; exact hterm⟩
    have h1 := saveAddClearCore_step R.s sw R.k (R.hs.trans h20)
    exact ⟨h1.1.toR, h1.2.2.trans hRv, (saveAddClearCore_pre R.s sw R.k (R.hs.trans h20) hP).term⟩
  · exact ⟨(SwStep.refl sw).toR, hRv, by rw [hr1.terminated]; exact hterm⟩

/-! ### The environment -/

/-- The variables of the environment are representatives. -/
def VarRoots (sw : Sweeper) : Prop := ∀ idx ∈ sw.vars.toList, sw.reprs.1[(LIT idx).toNat]! = LIT idx

/-- The nonzero depths are those of the variables of the environment. -/
def DepVars (sw : Sweeper) : Prop := ∀ i : Nat, sw.depths[i]! ≠ 0 → ∃ x ∈ sw.vars.toList, x.toNat = i

/-- A step of the environment: the representatives only compress paths; the schedule and the
  cores stay; the variables stay representatives and cover the nonzero depths. -/
structure EnvStep (sw sw' : Sweeper) : Prop where
  reprs : RootEq sw.reprs.1 sw'.reprs.1
  next : sw'.next = sw.next
  prev : sw'.prev = sw.prev
  first : sw'.first = sw.first
  last : sw'.last = sw.last
  core0 : sw'.core0 = sw.core0
  core1 : sw'.core1 = sw.core1
  vroots : VarRoots sw → VarRoots sw'
  dvars : DepVars sw → DepVars sw'

theorem EnvStep.refl (sw : Sweeper) : EnvStep sw sw :=
  ⟨RootEq.refl _, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩

theorem EnvStep.trans {a b c : Sweeper} (h1 : EnvStep a b) (h2 : EnvStep b c) : EnvStep a c :=
  ⟨h1.reprs.trans h2.reprs, h2.next.trans h1.next, h2.prev.trans h1.prev, h2.first.trans h1.first,
    h2.last.trans h1.last, h2.core0.trans h1.core0, h2.core1.trans h1.core1,
    fun h => h2.vroots (h1.vroots h), fun h => h2.dvars (h1.dvars h)⟩

/-- A step that changes the representatives by compressing paths, and keeps the variables and
  the depths. -/
theorem EnvStep.of_reprs {sw sw' : Sweeper} (h : RootEq sw.reprs.1 sw'.reprs.1)
    (e1 : sw'.next = sw.next) (e2 : sw'.prev = sw.prev) (e3 : sw'.first = sw.first) (e4 : sw'.last = sw.last)
    (e5 : sw'.core0 = sw.core0) (e6 : sw'.core1 = sw.core1) (e7 : sw'.vars = sw.vars)
    (e8 : sw'.depths = sw.depths) : EnvStep sw sw' :=
  ⟨h, e1, e2, e3, e4, e5, e6, fun hv idx hm => by rw [e7] at hm; exact (h.2 _).mpr (hv idx hm),
    fun hd i hi => by rw [e8] at hi; rw [e7]; exact hd i hi⟩

theorem EnvStep.of_eq {sw sw' : Sweeper} (h : sw'.reprs = sw.reprs)
    (e1 : sw'.next = sw.next) (e2 : sw'.prev = sw.prev) (e3 : sw'.first = sw.first) (e4 : sw'.last = sw.last)
    (e5 : sw'.core0 = sw.core0) (e6 : sw'.core1 = sw.core1) (e7 : sw'.vars = sw.vars)
    (e8 : sw'.depths = sw.depths) : EnvStep sw sw' :=
  EnvStep.of_reprs (by rw [h]; exact RootEq.refl _) e1 e2 e3 e4 e5 e6 e7 e8

/-- The literal of the variable of a representative is a representative. -/
theorem root_lit_idx {r : Array UInt32} (h : ReprOK r) {x : UInt32} (hx : r[x.toNat]! = x) :
    r[(LIT (IDX x)).toNat]! = LIT (IDX x) := by
  have hI : (IDX x).toNat < 2 ^ 31 := by rw [sw_IDX_toNat]; have := x.toNat_lt; omega
  have e := sw_LIT_toNat (IDX x) hI
  rw [sw_IDX_toNat] at e
  by_cases hp : x.toNat % 2 = 0
  · have : LIT (IDX x) = x := UInt32.toNat_inj.mp (by rw [e]; omega)
    rw [this]; exact hx
  · have hlt : x.toNat < r.size := by
      by_cases hc : x.toNat < r.size
      · exact hc
      · exfalso
        rw [getElem!_neg r x.toNat hc] at hx
        have : x.toNat = 0 := by rw [← hx]; rfl
        omega
    have : LIT (IDX x) = x ^^^ 1 := UInt32.toNat_inj.mp (by
      rw [e, Kitten.toNat_xor_one, Kitten.xor_one]; split <;> omega)
    rw [this, Kitten.toNat_xor_one, h.2.2 _ hlt, hx]

theorem addLit_step (sw : Sweeper) (d : UInt32) (l : Lit) : EnvStep sw (addLiteralToEnvironment sw d l) := by
  have hR := sweepRepr_roots sw.reprs l
  have hroot := sweepRepr_root sw.reprs l
  unfold addLiteralToEnvironment
  dsimp only
  split
  · exact EnvStep.of_reprs hR rfl rfl rfl rfl rfl rfl rfl rfl
  split
  · exact EnvStep.of_reprs hR rfl rfl rfl rfl rfl rfl rfl rfl
  rename_i hne h0
  have hrl : (sweepRepr sw.reprs l).1 = l := by simpa using hne
  rw [hrl] at hroot
  refine ⟨hR, rfl, rfl, rfl, rfl, rfl, rfl, fun hv idx hm => ?_, fun hd i hi => ?_⟩
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact (hR.2 _).mpr (hv idx hm)
    · exact root_lit_idx (sweepRepr sw.reprs l).2.2 ((hR.2 l).mpr hroot)
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton]
    rw [get!_set!] at hi
    split at hi
    · rename_i hc; exact ⟨IDX l, Or.inr rfl, hc.1⟩
    · obtain ⟨x, hx, ex⟩ := hd i hi
      exact ⟨x, Or.inl hx, ex⟩

theorem addLits_step (d : UInt32) (clause : Array Lit) (sw : Sweeper) :
    EnvStep sw (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw) := by
  rw [← Array.foldl_toList]
  generalize clause.toList = L
  induction L generalizing sw with
  | nil => exact EnvStep.refl _
  | cons y L ih => simp only [List.foldl_cons]; exact (addLit_step sw d y).trans (ih _)

theorem sweepEnvClause_step {V : Nat} (e : EnvSt V) (depth : UInt32) (hdp : depth.toNat < 2 ^ 31)
    (clause : Array Lit) (hl : ∀ l ∈ clause.toList, l.toNat < 2 * V)
    (hd : Kitten.DistinctVars clause Kitten.INVALID) (hb : Kitten.ExtLitsOK clause Kitten.INVALID) :
    EnvStep e.sw (sweepEnvClause e depth hdp clause hl hd hb).1.sw := by
  have h := addLits_step depth clause e.sw
  unfold sweepEnvClause
  exact h.trans (EnvStep.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem sweepEnvClause_after {V : Nat} {sw : Sweeper} {e0 : EnvSt V} (e : EnvSt V) (depth : UInt32)
    (hdp : depth.toNat < 2 ^ 31) (clause : Array Lit) (hl : ∀ l ∈ clause.toList, l.toNat < 2 * V)
    (hd : Kitten.DistinctVars clause Kitten.INVALID) (hb : Kitten.ExtLitsOK clause Kitten.INVALID)
    (p : EnvLe e0 (sweepEnvClause e depth hdp clause hl hd hb).1) (h : EnvStep sw e.sw) :
    EnvStep sw (⟨(sweepEnvClause e depth hdp clause hl hd hb).1, p⟩ : {e' : EnvSt V // EnvLe e0 e'}).1.sw :=
  h.trans (sweepEnvClause_step e depth hdp clause hl hd hb)

theorem sweepEnvBinary_step {V : Nat} (e : EnvSt V) (depth : UInt32) (hdp : depth.toNat < 2 ^ 31)
    (lit other : Lit) (hl : lit.toNat < 2 * V) (ho : other.toNat < 2 * V) (hv : other / 2 ≠ lit / 2) :
    EnvStep e.sw (sweepEnvBinary e depth hdp lit other hl ho hv).1.sw := by
  have h1 : EnvStep e.sw { e.sw with reprs := (sweepRepr e.sw.reprs lit).2 } :=
    EnvStep.of_reprs (sweepRepr_roots _ _) rfl rfl rfl rfl rfl rfl rfl rfl
  have h2 : EnvStep { e.sw with reprs := (sweepRepr e.sw.reprs lit).2 }
      { e.sw with reprs := (sweepRepr (sweepRepr e.sw.reprs lit).2 other).2 } :=
    EnvStep.of_reprs (sweepRepr_roots _ _) rfl rfl rfl rfl rfl rfl rfl rfl
  unfold sweepEnvBinary
  dsimp only
  split
  · exact h1
  split
  · exact h1.trans h2
  split
  · exact h1.trans h2
  split
  · exact h1.trans h2
  · apply sweepEnvClause_after
    exact h1.trans h2

theorem sweepEnvReference_step {V : Nat} (e : EnvSt V) (depth : UInt32) (hdp : depth.toNat < 2 ^ 31) (ref : Ref)
    (hw : EnvWatched e.s ref) : EnvStep e.sw (sweepEnvReference e depth hdp ref hw).1.sw := by
  unfold sweepEnvReference
  split
  · exact EnvStep.refl _
  split
  · exact EnvStep.refl _
  split
  · exact EnvStep.refl _
  · apply sweepEnvClause_after
    exact EnvStep.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem envWatch_step {V : Nat} (depth : UInt32) (hdp : depth.toNat < 2 ^ 31) (lit : Lit) (hl : lit.toNat < 2 * V)
    (ws : WVec) (i : Nat) (e : EnvSt V) (hws : ws = e.s.watchesOf lit) :
    EnvStep e.sw (envWatchLoop depth hdp lit hl ws i e hws).1.2.sw := by
  fun_induction envWatchLoop depth hdp lit hl ws i e hws with
  | case1 i e hws h w hmem hl' r =>
    show EnvStep e.sw r.1.sw
    simp only [r]
    split
    · exact sweepEnvBinary_step _ _ _ _ _ _ _ _
    · exact sweepEnvReference_step _ _ _ _ _
  | case2 i e hws h w hmem hl' r hc r2 ih2 =>
    have hr : EnvStep e.sw r.1.sw := by
      simp only [r]
      split
      · exact sweepEnvBinary_step _ _ _ _ _ _ _ _
      · exact sweepEnvReference_step _ _ _ _ _
    exact hr.trans ih2
  | case3 => exact EnvStep.refl _

theorem mem_swapIfInBounds' {xs : Array UInt32} {i j : Nat} {x : UInt32}
    (h : x ∈ xs.toList) : x ∈ (xs.swapIfInBounds i j).toList := by
  rw [Array.swapIfInBounds_def]
  split
  · split
    · exact Array.mem_toList_iff.mpr ((Array.swap_perm _ _).mem_iff.mpr (Array.mem_toList_iff.mp h))
    · exact h
  · exact h

theorem envRandomSwap_step {V : Nat} (expand : Nat) (choices : UInt32) (e : EnvSt V) :
    EnvStep e.sw (envRandomSwap expand choices e).1.sw := by
  unfold envRandomSwap
  split
  · dsimp only
    split
    · refine ⟨RootEq.refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun hv idx hm => hv idx (mem_swapIfInBounds hm),
        fun hd i hi => ?_⟩
      obtain ⟨x, hx, ex⟩ := hd i hi
      exact ⟨x, mem_swapIfInBounds' hx, ex⟩
    · exact EnvStep.refl _
  · exact EnvStep.refl _

theorem envVariable_step {V : Nat} (depth : UInt32) (hdp : depth.toNat < 2 ^ 31) (idx : UInt32) (hi : idx.toNat < V)
    (e : EnvSt V) : EnvStep e.sw (envVariable depth hdp idx hi e).1.2.sw := by
  unfold envVariable
  dsimp only
  split
  · exact envWatch_step _ _ _ _ _ _ _ _
  · exact (envWatch_step _ _ _ _ _ _ _ _).trans (envWatch_step _ _ _ _ _ _ _ _)

theorem envLoop_step {V : Nat} (expand next : Nat) (depth : UInt32) (hd : depth.toNat < 2 ^ 31) (e : EnvSt V)
    (h : expand ≤ next ∧ next ≤ e.sw.vars.size) : EnvStep e.sw (envLoop expand next depth hd e h).1.sw := by
  fun_induction envLoop expand next depth hd e h with
  | case1 => exact EnvStep.refl _
  | case2 => exact EnvStep.refl _
  | case3 => exact EnvStep.refl _
  | case4 expand next depth hd e h h1 h2 h3 next' depth' hd' choices r hlt idx hi r2 =>
    exact (envRandomSwap_step _ _ _).trans (envVariable_step _ _ _ _ _)
  | case5 expand next depth hd e h h1 h2 h3 next' depth' hd' choices r hlt idx hi r2 hle h4 r3 ih2 =>
    exact ((envRandomSwap_step _ _ _).trans (envVariable_step depth' hd' idx hi r.1)).trans ih2

/-- The environment loop keeps the cores. -/
theorem envLoop_fields {V : Nat} (expand next : Nat) (depth : UInt32) (hd : depth.toNat < 2 ^ 31) (e : EnvSt V)
    (h : expand ≤ next ∧ next ≤ e.sw.vars.size) :
    (envLoop expand next depth hd e h).1.sw.core0 = e.sw.core0 ∧
      (envLoop expand next depth hd e h).1.sw.core1 = e.sw.core1 :=
  ⟨(envLoop_step expand next depth hd e h).core0, (envLoop_step expand next depth hd e h).core1⟩

/-- `add_literal_to_environment` changes the representatives, the depths and the variables only. -/
theorem addLit_fields (sw : Sweeper) (d : UInt32) (l : Lit) :
    (addLiteralToEnvironment sw d l).core0 = sw.core0 ∧ (addLiteralToEnvironment sw d l).core1 = sw.core1 ∧
      (addLiteralToEnvironment sw d l).backbone = sw.backbone ∧
      (addLiteralToEnvironment sw d l).partition = sw.partition ∧ (addLiteralToEnvironment sw d l).refs = sw.refs := by
  unfold addLiteralToEnvironment
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### The partition and the backbone along a round -/

theorem sweepRefine_sub (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) :
    PartSub sw (sweepRefine s sw k hs) ∧ BbSub sw (sweepRefine s sw k hs) ∧ (sweepRefine s sw k hs).vars = sw.vars :=
  ⟨(sweepRefine_step s sw k hs).1.psub, (sweepRefine_step s sw k hs).1.bsub, (sweepRefine_step s sw k hs).1.vars⟩

theorem flipBackboneLiterals_sub (s : Solver) (sw : Sweeper) (k : SKit) :
    PartSub sw (flipBackboneLiterals s sw k).1 ∧ BbSub sw (flipBackboneLiterals s sw k).1 ∧
      (flipBackboneLiterals s sw k).1.vars = sw.vars :=
  ⟨(flipBackboneLiterals_step s sw k).1.psub, (flipBackboneLiterals_step s sw k).1.bsub,
    (flipBackboneLiterals_step s sw k).1.vars⟩

theorem flipPartitionLiterals_sub (s : Solver) (sw : Sweeper) (k : SKit) :
    PartSub sw (flipPartitionLiterals s sw k).1 ∧ BbSub sw (flipPartitionLiterals s sw k).1 ∧
      (flipPartitionLiterals s sw k).1.vars = sw.vars :=
  ⟨(flipPartitionLiterals_step s sw k).1.psub, (flipPartitionLiterals_step s sw k).1.bsub,
    (flipPartitionLiterals_step s sw k).1.vars⟩

theorem sweepBackboneCandidate_sub (s : Solver) (sw : Sweeper) (k : SKit) (lit : Lit)
    (hb : Kitten.ExtLitOK (NOT lit)) :
    PartSub sw (sweepBackboneCandidate s sw k lit hb).2.2.1 ∧ BbSub sw (sweepBackboneCandidate s sw k lit hb).2.2.1 ∧
      (sweepBackboneCandidate s sw k lit hb).2.2.1.vars = sw.vars :=
  ⟨(sweepBackboneCandidate_step s sw k lit hb).1.psub, (sweepBackboneCandidate_step s sw k lit hb).1.bsub,
    (sweepBackboneCandidate_step s sw k lit hb).1.vars⟩

theorem sweepBackboneLoop_sub (s : Solver) (sw : Sweeper) (k : SKit) (hb : BbLt sw.backbone) :
    PartSub sw (sweepBackboneLoop s sw k hb).2.2.1 ∧ BbSub sw (sweepBackboneLoop s sw k hb).2.2.1 ∧
      (sweepBackboneLoop s sw k hb).2.2.1.vars = sw.vars :=
  ⟨(sweepBackboneLoop_step _ s sw k hb rfl).1.psub, (sweepBackboneLoop_step _ s sw k hb rfl).1.bsub,
    (sweepBackboneLoop_step _ s sw k hb rfl).1.vars⟩

theorem sweepEquivalenceCandidates_sub (s : Solver) (sw : Sweeper) (k : SKit) (lit other : Lit)
    (hl : Kitten.ExtLitOK lit) (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2)
    (hpo : PartOK sw.partition) (h3 : sw.partition.size > 2)
    (hlit : lit = sw.partition[sw.partition.size - 3]!) (hother : other = sw.partition[sw.partition.size - 2]!)
    (hp : PartRoots sw) :
    PartSub sw (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.2.1 ∧
      BbSub sw (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.2.1 ∧
      (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.2.1.vars = sw.vars :=
  have h := sweepEquivalenceCandidates_step s sw k lit other hl hl' ho ho' hv hpo h3 hlit hother hp
  ⟨h.1.psub, h.1.bsub, h.1.vars⟩

theorem saveAddClearCore_sub (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) :
    PartSub sw (saveAddClearCore s sw k hs).2.1 ∧ BbSub sw (saveAddClearCore s sw k hs).2.1 ∧
      (saveAddClearCore s sw k hs).2.1.vars = sw.vars :=
  ⟨(saveAddClearCore_step s sw k hs).1.psub, (saveAddClearCore_step s sw k hs).1.bsub,
    (saveAddClearCore_step s sw k hs).1.vars⟩

/-! ### `clear_sweeper` -/

theorem clearWatches_kissat (lits : Nat) : ∀ (n : Nat) (k : Kitten) (lit : Nat), lits - lit ≤ n →
    (k.clearWatches lit lits).kissat = k.kissat := by
  intro n
  induction n with
  | zero =>
    intro k lit hn
    rw [Kitten.clearWatches, ite_eq_right (by omega)]
  | succ n ih =>
    intro k lit hn
    by_cases hl : lit < lits
    · rw [Kitten.clearWatches, ite_eq_left hl]; exact ih _ _ (by omega)
    · rw [Kitten.clearWatches, ite_eq_right hl]

theorem clearImports_kissat : ∀ (n : Nat) (k : Kitten), k.exports.size ≤ n →
    k.clearImports.kissat = k.kissat := by
  intro n
  induction n with
  | zero =>
    intro k hn
    rw [Kitten.clearImports, dite_eq_right (by omega)]
  | succ n ih =>
    intro k hn
    by_cases h : 0 < k.exports.size
    · rw [Kitten.clearImports, dite_eq_left h]; exact ih _ (by simp; omega)
    · rw [Kitten.clearImports, dite_eq_right h]

/-- `kitten_clear` keeps the embedding (the ticks and the termination flag). -/
theorem kittenClear_kissat (k : Kitten) : k.kittenClear.kissat = k.kissat := by
  have hK : (({ k with
      assumptions := #[], core := #[], klause := #[], klauses := #[], trail := #[], units := #[] } :
        Kitten).clearWatches 0 k.lits).clearImports.kissat = k.kissat := by
    rw [clearImports_kissat _ _ (Nat.le_refl _), clearWatches_kissat k.lits _ _ 0 (Nat.le_refl _)]
  unfold Kitten.kittenClear Kitten.clearKitten Kitten.initializeKitten
  dsimp only
  repeat' (first | exact hK | split)

/-- The ticks limit of kitten after `set_kitten_ticks_limit` is at least the one of the sweeper. -/
theorem setKittenTicksLimit_lim (sw : Sweeper) (k : SKit) : sw.limTicks ≤ (setKittenTicksLimit sw k).1.limitTicks := by
  unfold setKittenTicksLimit Kitten.kittenSetTicksLimit
  dsimp only
  generalize k.1.kissat.kitten_ticks = t
  generalize sw.limTicks = L
  have hL := L.toNat_lt
  have ht := t.toNat_lt
  by_cases h : t < L
  · rw [ite_eq_left h]
    split
    · rw [UInt64.le_iff_toNat_le]; show L.toNat ≤ 2 ^ 64 - 1; omega
    · have h' := UInt64.lt_iff_toNat_lt.mp h
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [ite_eq_right h]
    split
    · rw [UInt64.le_iff_toNat_le]; show L.toNat ≤ 2 ^ 64 - 1; omega
    · rw [UInt64.add_zero]; exact UInt64.not_lt.mp h

theorem kittenSetTicksLimit_kissat (k : Kitten) (d : UInt64) : (k.kittenSetTicksLimit d).kissat = k.kissat := by
  unfold Kitten.kittenSetTicksLimit; rfl

theorem setKittenTicksLimit_facts (sw : Sweeper) (k : SKit) :
    (setKittenTicksLimit sw k).1.kissat = k.1.kissat ∧ (setKittenTicksLimit sw k).1.status = k.1.status ∧
      sw.limTicks ≤ (setKittenTicksLimit sw k).1.limitTicks :=
  ⟨kittenSetTicksLimit_kissat k.1 _, (Kitten.kittenSetTicksLimit_fields k.1 _).2.2.2.2.1, setKittenTicksLimit_lim sw k⟩

/-- Zeroing the depths of the variables `L`. -/
theorem clearDepths (L : List UInt32) : ∀ (d : Array UInt32),
    (L.foldl (fun (d : Array UInt32) idx => d.set! idx.toNat 0) d).size = d.size ∧
    ∀ i, ((L.foldl (fun (d : Array UInt32) idx => d.set! idx.toNat 0) d)[i]! = 0 ∨
        (L.foldl (fun (d : Array UInt32) idx => d.set! idx.toNat 0) d)[i]! = d[i]!) ∧
      ((∃ x ∈ L, x.toNat = i) → (L.foldl (fun (d : Array UInt32) idx => d.set! idx.toNat 0) d)[i]! = 0) := by
  induction L with
  | nil => intro d; exact ⟨rfl, fun i => ⟨Or.inr rfl, fun ⟨x, hx, _⟩ => absurd hx List.not_mem_nil⟩⟩
  | cons y L ih =>
    intro d
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (d.set! y.toNat 0)
    refine ⟨by rw [h1, Array.size_set!], fun i => ⟨?_, ?_⟩⟩
    · rcases (h2 i).1 with h | h
      · exact Or.inl h
      · rw [h, get!_set!]
        split
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rintro ⟨x, hx, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases (h2 x.toNat).1 with h | h
        · exact h
        · rw [h, get!_set!]
          split
          · rfl
          · rename_i hc
            have : ¬ x.toNat < d.size := fun h' => hc ⟨rfl, h'⟩
            rw [getElem!_neg d _ this]; rfl
      · exact (h2 x.toNat).2 ⟨x, hx', rfl⟩

theorem clearSweeper_reprs (s : Solver) (sw : Sweeper) (k : SKit) :
    (clearSweeper s sw k).2.1.reprs = sw.reprs := rfl

/-- `clear_sweeper` gives the invariant of the main loop, and keeps the measure. -/
theorem clear_swJ {V : Nat} (t : Solver) (sw : Sweeper) (k : SKit) (L : List UInt32) (hL : SchedL V sw L)
    (hz : sw.reprs.1.size = 2 * V) (hd : DepVars sw) (hdsz : V ≤ sw.depths.size)
    (hdl : sw.limDepth.toNat < 2 ^ 31) (ht : k.1.kissat.terminated = false) (hV : V < 2 ^ 30) :
    SwJ V (clearSweeper t sw k).2.1 (clearSweeper t sw k).2.2 ∧
      sweepMeasure (clearSweeper t sw k).2.1 = measL V sw L ∧ (clearSweeper t sw k).1.vars = t.vars := by
  have hc := clearDepths sw.vars.toList sw.depths
  rw [Array.foldl_toList] at hc
  have hk2 := (Kitten.SKn.clearTrack k.2.inv).2
  have hK := setKittenTicksLimit_facts (clearSweeper t sw k).2.1
    ⟨k.1.kittenClear.kittenTrackAntecedents (Kitten.kittenClear_track _), (Kitten.SKn.clearTrack k.2.inv).1⟩
  have hS : SchedL V (clearSweeper t sw k).2.1 L := hL.congr rfl rfl rfl rfl
  refine ⟨⟨hV, ⟨L, hS⟩, hz, rfl, rfl, ⟨?_, rfl, fun i => ?_, fun _ h => absurd h List.not_mem_nil, rfl, hK.2.2,
    ?_, ?_, hdl⟩⟩, ?_, clearSwept_vars _ _ _⟩
  · exact hK.2.1.trans hk2
  · show (sw.vars.foldl (fun (d : Array UInt32) idx => d.set! idx.toNat 0) sw.depths)[i]! = 0
    rcases (hc.2 i).1 with h | h
    · exact h
    · by_cases h0 : sw.depths[i]! = 0
      · rw [h, h0]
      · exact (hc.2 i).2 (hd i h0)
  · have e : (clearSweeper t sw k).2.2.1.kissat = k.1.kissat := hK.1.trans (kittenClear_kissat k.1)
    rw [e]; exact ht
  · show V ≤ (sw.vars.foldl (fun (d : Array UInt32) idx => d.set! idx.toNat 0) sw.depths).size
    rw [hc.1]; exact hdsz
  · unfold sweepMeasure measL
    rw [hS.psz, hS.count, rootCount_congr (sw := sw) (sw' := (clearSweeper t sw k).2.1) rfl]

/-! ### A round -/

theorem nextScheduled_bb (sw : Sweeper) : (nextScheduled sw).2.backbone = sw.backbone := by
  obtain ⟨p, n, f, l, e⟩ := nextScheduled_eq sw
  rw [e]

/-- `sweep_variable` after the environment and `clear_sweeper`, for the environment `E` of a
  dequeued sweeper `swN` of `swA`. -/
theorem candClear {V : Nat} (s0 : Solver) (swA swN : Sweeper) (L : List UInt32) (E : EnvSt V)
    (hbb : BbLt E.sw.backbone) (hvv : ∀ x ∈ E.sw.vars.toList, x.toNat < 2 ^ 30) (hp0 : E.sw.partition = #[])
    (hlim : E.sw.limTicks ≤ E.k.1.limitTicks) (hterm : E.k.1.kissat.terminated = false)
    (hes : EnvStep swN E.sw) (hL : SchedL V swN L) (hm : measL V swN L < sweepMeasure swA)
    (hr0 : VarRoots swN) (hd0 : DepVars swN) (hz : swN.reprs.1.size = 2 * V) (hV : 0 < V)
    (hsv : E.s.vars = s0.vars) :
    SwJ V (clearSweeper (sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm).1
          (sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm).2.1
          (sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm).2.2).2.1
        (clearSweeper (sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm).1
          (sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm).2.1
          (sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm).2.2).2.2 ∧
      sweepMeasure (clearSweeper (sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm).1
          (sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm).2.1
          (sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm).2.2).2.1 < sweepMeasure swA ∧
      (clearSweeper (sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm).1
          (sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm).2.1
          (sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm).2.2).1.vars = s0.vars := by
  have hc := sweepCandidates_step E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm (hes.vroots hr0)
    (by rw [hes.reprs.1, hz]; omega)
  generalize sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm = R at hc ⊢
  obtain ⟨L', hL', hm'⟩ := hc.1.meas V L (hL.congr hes.next hes.prev hes.first hes.last)
    (by rw [hes.reprs.1]; exact hz) hV
  have hV30 : V < 2 ^ 30 := by have := E.env.vars; rw [E.vars] at this; exact this
  have hcl := clear_swJ R.1 R.2.1 R.2.2 L' hL' (by rw [hc.1.roots.1, hes.reprs.1]; exact hz)
    (fun i hi => by rw [hc.1.depths] at hi; rw [hc.1.vars]; exact hes.dvars hd0 i hi)
    (by rw [hc.1.depths]; exact E.dsz) (by rw [hc.1.ldep]; exact E.dlim) hc.2.2 hV30
  refine ⟨hcl.1, ?_, hcl.2.2.trans (hc.2.1.trans hsv)⟩
  rw [hcl.2.1]
  have h1 := rootCount_le hes.reprs.mono V (by omega)
  unfold measL at hm hm' ⊢
  omega

theorem setVarFlag_vars (s : Solver) (idx b : UInt32) (on : Bool) : (s.setVarFlag idx b on).vars = s.vars := rfl

/-- `sweep_variable` up to `clear_sweeper` on a dequeued sweeper `sw` of `swA` with the schedule `A`. -/
theorem sweepVariableCore_swJ {V : Nat} (swA : Sweeper) (A : List UInt32) (s : Solver) (sw : Sweeper) (k : SKit)
    (idx : UInt32) (h : VarPre s sw k) (hJ : SwJ V sw k) (hA : SchedL V sw A) (hm : measL V sw A < sweepMeasure swA)
    (hmeas : sweepMeasure sw < sweepMeasure swA) (hV : s.vars.toNat = V) (hV0 : 0 < V) :
    SwJ V (sweepVariableCore s sw k idx h).2.1 (sweepVariableCore s sw k idx h).2.2 ∧
      sweepMeasure (sweepVariableCore s sw k idx h).2.1 < sweepMeasure swA ∧
      (sweepVariableCore s sw k idx h).1.vars = s.vars := by
  subst hV
  unfold sweepVariableCore
  split
  · exact ⟨hJ, hmeas, rfl⟩
  dsimp only
  split
  · exact ⟨hJ, hmeas, rfl⟩
  refine candClear s swA sw A _ _ _ _ _ _ ?_ hA hm ?_ ?_ hJ.reprsSize hV0 ?_
  · apply EnvStep.trans _ (envLoop_step _ _ _ _ _ _)
    exact addLit_step _ _ _
  · intro x hx; rw [hJ.base.vars0] at hx; exact absurd hx List.not_mem_nil
  · intro i hi; exact absurd (hJ.base.depth0 i) hi
  · exact UInt32.toNat_inj.mp (EnvSt.vars _)

theorem SwJ.round' {s : Solver} {sw : Sweeper} {k : SKit} (h : SwJ s.vars.toNat sw k)
    (hn : (nextScheduled sw).1 ≠ INVALID_IDX)
    (hp : VarPre (s.setVarFlag (nextScheduled sw).1 VarFlags.sweep false) (nextScheduled sw).2 k) :
    SwJ s.vars.toNat (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).2.1
        (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).2.2 ∧
      sweepMeasure (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).2.1 < sweepMeasure sw ∧
      (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).1.vars = s.vars := by
  obtain ⟨L, hL⟩ := h.sched
  obtain ⟨A, eA, hA⟩ := nextScheduled_sched hL hn
  have hpre := h.pre hn
  obtain ⟨f1, f2, -, -⟩ := nextScheduled_fields sw
  have hmA : measL s.vars.toNat (nextScheduled sw).2 A < sweepMeasure sw := by
    unfold measL sweepMeasure
    rw [hL.psz, hL.count, rootCount_congr f1, eA, List.length_append]
    simp only [List.length_singleton]
    omega
  have early : SwJ s.vars.toNat (nextScheduled sw).2 k ∧ sweepMeasure (nextScheduled sw).2 < sweepMeasure sw := by
    refine ⟨⟨h.vlt, ⟨A, hA⟩, by rw [f1]; exact h.reprsSize, by rw [f2]; exact h.refs0,
      by rw [nextScheduled_bb]; exact h.bb0, hpre.1⟩, ?_⟩
    have : sweepMeasure (nextScheduled sw).2 = measL s.vars.toNat (nextScheduled sw).2 A := by
      unfold sweepMeasure measL; rw [hA.psz, hA.count]
    rw [this]; exact hmA
  exact sweepVariableCore_swJ sw A _ _ k _ hp early.1 hA hmA early.2 rfl (by have := hpre.2; omega)

/-! ### The start: the frames of `init_sweeper` and of the scheduling -/

/-- The variables, the active flags and the options of a solver. -/
def ActKey (s : Solver) := (s.vars, actF s.flags, s.options)

theorem ActKey.active {s t : Solver} (h : ActKey t = ActKey s) (i : UInt32) : t.isActive i = s.isActive i :=
  congrFun (congrArg (fun p => p.2.1) h) i.toNat

theorem ActKey.vars {s t : Solver} (h : ActKey t = ActKey s) : t.vars = s.vars := congrArg Prod.fst h

theorem ActKey.options {s t : Solver} (h : ActKey t = ActKey s) : t.options = s.options :=
  congrArg (fun p => p.2.2) h

theorem markRemovedLiteral_vo (s : Solver) (l : Lit) :
    ((s.markRemovedLiteral l).vars, (s.markRemovedLiteral l).options) = (s.vars, s.options) := by
  rw [markRemovedLiteral_shape]

theorem deleteBinary_ak (s : Solver) (a b : Lit) : ActKey (s.deleteBinary a b) = ActKey s := by
  have hd : ∀ u : Solver, ((u.decClause false true).vars, (u.decClause false true).options) = (u.vars, u.options) := by
    intro u; unfold decClause; split
    · rfl
    · split <;> rfl
  have h1 := markRemovedLiteral_vo s a
  have h2 := markRemovedLiteral_vo (s.markRemovedLiteral a) b
  have h3 := hd ((s.markRemovedLiteral a).markRemovedLiteral b)
  unfold ActKey; rw [actF_deleteBinary]
  show ((((s.markRemovedLiteral a).markRemovedLiteral b).decClause false true).vars, actF s.flags,
    (((s.markRemovedLiteral a).markRemovedLiteral b).decClause false true).options) = _
  simp only [Prod.mk.injEq] at h1 h2 h3 ⊢
  exact ⟨h3.1.trans (h2.1.trans h1.1), trivial, h3.2.trans (h2.2.trans h1.2)⟩

theorem markClauseAsGarbage_ak (s : Solver) (c : Ref) : ActKey (s.markClauseAsGarbage c) = ActKey s := by
  have e := mcg_fkey s c
  unfold FKey at e
  simp only [Prod.mk.injEq] at e
  unfold ActKey; rw [actF_markClauseAsGarbage, e.2.2.2.2.2.2.2.1, e.2.2.2.1]

theorem connectClause_ak (s : Solver) (ref : Ref) : ActKey (s.connectClause ref) = ActKey s := by
  have H := forIn_range_all (β := Solver) (fun _ t => ActKey t = ActKey s) (s.arena.size ref).toNat
    (fun i u => ForInStep.yield (u.connectLiteral (u.arena.lit ref i) ref)) (fun j t _ ht => ⟨_, rfl, ht⟩) s rfl
  unfold connectClause
  exact H

theorem connectIrrLoop_ak (last : Ref) : ∀ (cs : List Ref) (s : Solver),
    ActKey (connectIrrLoop last cs s) = ActKey s := by
  intro cs
  induction cs with
  | nil => intro t; rfl
  | cons c cs ih =>
    intro t
    unfold connectIrrLoop
    split
    · rfl
    split
    · exact ih t
    split
    · exact ih t
    split
    · exact (ih _).trans (markClauseAsGarbage_ak t c)
    · exact (ih _).trans (connectClause_ak t c)

theorem flvLoop_ak (lit : Lit) (ws : WVec) : ∀ (p : Nat) (out : Array UInt32) (s : Solver) (marks : ByteArray),
    ActKey (flvLoop lit ws p out s marks).2.1 = ActKey s := by
  intro p out s marks
  fun_induction flvLoop lit ws p out s marks
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (by split <;> first | rfl | exact deleteBinary_ak _ _ _))

theorem flushLargeWatchList_ak (lit : Lit) (ws : WVec) (s : Solver) (marks : ByteArray) :
    ActKey (flushLargeWatchList lit ws s marks).2.1 = ActKey s := by
  have h := flvLoop_ak lit ws 0 #[] s marks
  unfold flushLargeWatchList
  generalize flvLoop lit ws 0 #[] s marks = R at h ⊢
  obtain ⟨out, u, m⟩ := R
  exact h

theorem flushLargeWatches_ak (s : Solver) : ActKey s.flushLargeWatches = ActKey s := by
  unfold flushLargeWatches
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : Array WVec × ByteArray × Solver => ActKey st.2.2 = ActKey s)
    (P := fun r : Solver => ActKey r = ActKey s) ?_ (fun st h => h)
  apply forIn_range_inv (fun st : Array WVec × ByteArray × Solver => ActKey st.2.2 = ActKey s) _ _ ?_ _ rfl
  intro l st hst
  exact (flushLargeWatchList_ak _ _ _ _).trans hst

theorem sweepStart_ak (s : Solver) : ActKey s.sweepStart = ActKey s := by
  unfold sweepStart connectIrredundantLargeClauses
  rw [connectIrrLoop_ak]
  exact flushLargeWatches_ak s

theorem setVarFlag_sweep_ak (t : Solver) (i : UInt32) : ActKey (t.setVarFlag i VarFlags.sweep false) = ActKey t := by
  have h := actF_set_and t.flags i.toNat VarFlags.sweep (by decide)
  show (t.vars, actF (t.flags.set! i.toNat (t.flags.get! i.toNat &&& ~~~VarFlags.sweep)), t.options) =
    (t.vars, actF t.flags, t.options)
  rw [h]

/-- The sweeper differs in the schedule only. -/
def SchedEq (sw sw' : Sweeper) : Prop :=
  ∃ p n f l, sw' = { sw with prev := p, next := n, first := f, last := l }

theorem SchedEq.refl (sw : Sweeper) : SchedEq sw sw := ⟨sw.prev, sw.next, sw.first, sw.last, rfl⟩

theorem SchedEq.trans {a b c : Sweeper} (h1 : SchedEq a b) (h2 : SchedEq b c) : SchedEq a c := by
  obtain ⟨p, n, f, l, rfl⟩ := h1
  obtain ⟨p', n', f', l', rfl⟩ := h2
  exact ⟨p', n', f', l', rfl⟩

theorem rescheduleLoop_sched {V : Nat} (t0 : Solver) (hact : ∀ i, t0.isActive i = true → i.toNat < V)
    (rem : Array UInt32) (i : Nat) (t : Solver) (sw : Sweeper) :
    ∀ L, ActKey t = ActKey t0 → SchedL V sw L → ActKey (rescheduleLoop rem i t sw).1 = ActKey t0 ∧
      SchedEq sw (rescheduleLoop rem i t sw).2 ∧ ∃ L', SchedL V (rescheduleLoop rem i t sw).2 L' := by
  fun_induction rescheduleLoop rem i t sw with
  | case1 i t sw h idx ha ih => exact ih
  | case2 i t sw h idx ha hs ih => exact ih
  | case3 i t sw h idx ha hs hn ih =>
    intro L hk hL
    exact ih L ((setVarFlag_sweep_ak t idx).trans hk) hL
  | case4 i t sw h idx ha hs n hn ih =>
    intro L hk hL
    have hi : idx.toNat < V := hact idx (by rw [← ActKey.active hk idx]; simpa using ha)
    obtain ⟨L', hL', -⟩ := scheduleInner_sched hL t idx hi
    obtain ⟨a, b, c⟩ := ih L' hk hL'
    obtain ⟨p, n, f, l, e⟩ := scheduleInner_eq t sw idx
    exact ⟨a, SchedEq.trans ⟨p, n, f, l, e⟩ b, c⟩
  | case5 i t sw h => exact fun L hk hL => ⟨hk, SchedEq.refl _, L, hL⟩

/-! ### The main loop -/

/-- A round keeps the invariant of the sweeper and makes the measure decrease. -/
theorem SwJ.round {V : Nat} {s : Solver} {sw : Sweeper} {k : SKit} (h : SwJ V sw k)
    (hn : (nextScheduled sw).1 ≠ INVALID_IDX) (hV : s.vars.toNat = V)
    (hp : VarPre (s.setVarFlag (nextScheduled sw).1 VarFlags.sweep false) (nextScheduled sw).2 k) :
    SwJ V (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).2.1
        (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).2.2 ∧
      sweepMeasure (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).2.1 < sweepMeasure sw ∧
      (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).1.vars = s.vars := by
  subst hV
  exact SwJ.round' h hn hp

/-! ### The representatives along a round (for the soundness proof) -/

/-- The environment loop only compresses paths of representatives, and the variables of the
  environment are representatives. -/
theorem envLoop_roots {V : Nat} (expand next : Nat) (depth : UInt32) (hd : depth.toNat < 2 ^ 31) (e : EnvSt V)
    (h : expand ≤ next ∧ next ≤ e.sw.vars.size)
    (hr : ∀ idx ∈ e.sw.vars.toList, e.sw.reprs.1[(LIT idx).toNat]! = LIT idx) :
    RootMono e.sw.reprs.1 (envLoop expand next depth hd e h).1.sw.reprs.1 ∧
      ∀ idx ∈ (envLoop expand next depth hd e h).1.sw.vars.toList,
        (envLoop expand next depth hd e h).1.sw.reprs.1[(LIT idx).toNat]! = LIT idx :=
  ⟨(envLoop_step expand next depth hd e h).reprs.mono, (envLoop_step expand next depth hd e h).vroots hr⟩

theorem addLiteralToEnvironment_roots (sw : Sweeper) (d : UInt32) (l : Lit) :
    RootMono sw.reprs.1 (addLiteralToEnvironment sw d l).reprs.1 :=
  (addLit_step sw d l).reprs.mono

theorem sweepBackboneLoop_roots (s : Solver) (sw : Sweeper) (k : SKit) (hb : BbLt sw.backbone)
    (hp : PartRoots sw) :
    RootMono sw.reprs.1 (sweepBackboneLoop s sw k hb).2.2.1.reprs.1 ∧
      PartRoots (sweepBackboneLoop s sw k hb).2.2.1 :=
  ⟨(sweepBackboneLoop_step _ s sw k hb rfl).1.roots, (sweepBackboneLoop_step _ s sw k hb rfl).2.1 hp⟩

theorem flipPartitionLiterals_roots (s : Solver) (sw : Sweeper) (k : SKit) (hp : PartRoots sw) :
    RootMono sw.reprs.1 (flipPartitionLiterals s sw k).1.reprs.1 ∧
      PartRoots (flipPartitionLiterals s sw k).1 :=
  ⟨(flipPartitionLiterals_step s sw k).1.roots, (flipPartitionLiterals_step s sw k).2 hp⟩

/-- Refining keeps only representatives in the partition (`sweep_repr` compresses paths). -/
theorem sweepRefine_roots (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) (hp : PartRoots sw) :
    RootMono sw.reprs.1 (sweepRefine s sw k hs).reprs.1 ∧ PartRoots (sweepRefine s sw k hs) :=
  ⟨(sweepRefine_step s sw k hs).1.roots, (sweepRefine_step s sw k hs).2 hp⟩

theorem sweepEquivalenceCandidates_roots (s : Solver) (sw : Sweeper) (k : SKit) (lit other : Lit)
    (hl : Kitten.ExtLitOK lit) (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2)
    (hpo : PartOK sw.partition) (h3 : sw.partition.size > 2)
    (hlit : lit = sw.partition[sw.partition.size - 3]!) (hother : other = sw.partition[sw.partition.size - 2]!)
    (hp : PartRoots sw) :
    RootMono sw.reprs.1 (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.2.1.reprs.1 ∧
      PartRoots (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.2.1 :=
  have h := sweepEquivalenceCandidates_step s sw k lit other hl hl' ho ho' hv hpo h3 hlit hother hp
  ⟨h.1.roots, h.2.1⟩

/-- The fresh candidates are active unscheduled variables, once each; flags change on `sweep` only. -/
theorem scheduleFreshLoop_inv {V : Nat} (t0 : Solver) (hV : t0.vars.toNat = V) (inc : Bool)
    (sw : Sweeper) (idx : Nat) (t : Solver) (fresh : Array SweepCandidate) :
    ActKey t = ActKey t0 →
      (∀ c ∈ fresh.toList, c.idx.toNat < idx ∧ c.idx.toNat < V ∧ scheduledVariable sw c.idx = false) →
      (fresh.toList.map (·.idx)).Nodup →
      ActKey (scheduleFreshLoop inc sw idx t fresh).1 = ActKey t0 ∧
      (∀ c ∈ (scheduleFreshLoop inc sw idx t fresh).2.toList, c.idx.toNat < V ∧ scheduledVariable sw c.idx = false) ∧
      ((scheduleFreshLoop inc sw idx t fresh).2.toList.map (·.idx)).Nodup := by
  fun_induction scheduleFreshLoop inc sw idx t fresh with
  | case1 idx t fresh h i f hf ih =>
    exact fun hk hc hn => ih hk (fun c hm => ⟨by have := (hc c hm).1; omega, (hc c hm).2⟩) hn
  | case2 idx t fresh h i f hf1 hf2 ih =>
    exact fun hk hc hn => ih hk (fun c hm => ⟨by have := (hc c hm).1; omega, (hc c hm).2⟩) hn
  | case3 idx t fresh h i f hf1 hf2 hs ih =>
    exact fun hk hc hn => ih hk (fun c hm => ⟨by have := (hc c hm).1; omega, (hc c hm).2⟩) hn
  | case4 idx t fresh h i f hf1 hf2 hs hn' ih =>
    exact fun hk hc hn => ih ((setVarFlag_sweep_ak t i).trans hk)
      (fun c hm => ⟨by have := (hc c hm).1; omega, (hc c hm).2⟩) hn
  | case5 idx t fresh h i f hf1 hf2 hs occ hn' ih =>
    intro hk hc hn
    have hvt : t.vars.toNat = V := by rw [ActKey.vars hk]; exact hV
    have hi : i.toNat = idx := by
      show (UInt32.ofNat idx).toNat = idx
      have := t.vars.toNat_lt
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine ih hk (fun c hm => ?_) ?_
    · rw [Array.toList_push, List.mem_append] at hm
      rcases hm with hm | hm
      · exact ⟨by have := (hc c hm).1; omega, (hc c hm).2⟩
      · rw [List.mem_singleton] at hm
        subst hm
        exact ⟨show i.toNat < idx + 1 by omega, show i.toNat < V by omega, Bool.eq_false_iff.mpr hs⟩
    · rw [Array.toList_push, List.map_append, List.nodup_append]
      refine ⟨hn, by simp, ?_⟩
      intro a ha b hb e
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp ha
      subst hb
      have := (hc c hcm).1
      rw [show c.idx = i from e, hi] at this
      omega
  | case6 idx t fresh h =>
    exact fun hk hc hn => ⟨hk, fun c hm => (hc c hm).2, hn⟩

/-- `schedule_outer` of distinct unscheduled variables keeps a schedule. -/
theorem foldOuter_sched {V : Nat} : ∀ (C : List SweepCandidate) (sw : Sweeper) (L : List UInt32), SchedL V sw L →
    (C.map (·.idx)).Nodup → (∀ c ∈ C, c.idx.toNat < V ∧ c.idx ∉ L) →
    ∃ L', SchedL V (C.foldl (fun sw c => scheduleOuter sw c.idx) sw) L'
  | [], _, L, hL, _, _ => ⟨L, hL⟩
  | c :: C, sw, L, hL, hn, hc => by
    rw [List.map_cons, List.nodup_cons] at hn
    have h1 := hc c (List.mem_cons_self ..)
    have hC : ∀ d ∈ C, d.idx.toNat < V ∧ d.idx ∉ c.idx :: L := by
      intro d hd
      refine ⟨(hc d (List.mem_cons_of_mem _ hd)).1, fun hm => ?_⟩
      rcases List.mem_cons.mp hm with e | e
      · exact hn.1 (List.mem_map.mpr ⟨d, hd, e⟩)
      · exact (hc d (List.mem_cons_of_mem _ hd)).2 e
    simp only [List.foldl_cons]
    exact foldOuter_sched C (scheduleOuter sw c.idx) (c.idx :: L) (scheduleOuter_sched hL c.idx h1.1 h1.2) hn.2 hC

/-- `schedule_outer` changes the schedule only. -/
theorem foldOuter_eq : ∀ (C : List SweepCandidate) (sw : Sweeper),
    SchedEq sw (C.foldl (fun sw c => scheduleOuter sw c.idx) sw)
  | [], sw => SchedEq.refl sw
  | c :: C, sw => by
    simp only [List.foldl_cons]
    obtain ⟨p, n, f, l, e⟩ := scheduleOuter_eq sw c.idx
    exact SchedEq.trans ⟨p, n, f, l, e⟩ (foldOuter_eq C _)

/-- `schedule_sweeping` before `mark_incomplete` keeps a schedule and changes the schedule only. -/
theorem scheduleAll_sched {V : Nat} (t : Solver) (sw : Sweeper) (L : List UInt32) (hV : t.vars.toNat = V)
    (hact : ∀ i, t.isActive i = true → i.toNat < V) (hL : SchedL V sw L) :
    ActKey (scheduleAll t sw).1 = ActKey t ∧ SchedEq sw (scheduleAll t sw).2 ∧
      ∃ L', SchedL V (scheduleAll t sw).2 L' := by
  obtain ⟨k1, e1, L1, hL1⟩ := rescheduleLoop_sched t hact t.sweepSchedule 0 t sw L rfl hL
  unfold scheduleAll reschedulePreviouslyRemaining scheduleAllOtherNotScheduledYet
  dsimp only
  generalize rescheduleLoop t.sweepSchedule 0 t sw = r at k1 e1 hL1
  have k1' : ActKey ({ r.1 with sweepSchedule := #[] } : Solver) = ActKey t := k1
  generalize ({ r.1 with sweepSchedule := #[] } : Solver) = t1 at k1'
  have hF := scheduleFreshLoop_inv t hV r.1.sweepIncomplete r.2 0 t1 #[] k1' (by simp) (by simp)
  generalize scheduleFreshLoop r.1.sweepIncomplete r.2 0 t1 #[] = q at hF
  obtain ⟨hq1, hq2, hq3⟩ := hF
  have hperm := Radix.radixSortArray32_perm (fun c : SweepCandidate => c.rank) q.2
  refine ⟨hq1, e1.trans ?_, ?_⟩
  · rw [← Array.foldl_toList]; exact foldOuter_eq _ _
  · rw [← Array.foldl_toList]
    refine foldOuter_sched _ _ L1 hL1 ((hperm.map _).nodup_iff.mpr hq3) ?_
    intro c hc
    have hc' := hq2 c (hperm.mem_iff.mp hc)
    refine ⟨hc'.1, fun hm => ?_⟩
    rw [← hL1.mem_iff hc'.1, hc'.2] at hm
    exact Bool.false_ne_true hm

/-- The schedule of a fresh sweeper is empty. -/
theorem freshSched (t : Solver) (V : Nat) (hV : V < 2 ^ 31) : SchedL V (sweeperLimits t (freshSweeper V)) [] := by
  refine ⟨List.nodup_nil, fun x hx => absurd hx List.not_mem_nil, hV, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · show (Array.replicate V INVALID_IDX).size = V
    simp
  · show (Array.replicate V INVALID_IDX).size = V
    simp
  · intro x hx
    show (Array.replicate V INVALID_IDX)[x.toNat]! = INVALID_IDX
    simp [hx]
  · intro x hx
    show (Array.replicate V INVALID_IDX)[x.toNat]! = INVALID_IDX
    simp [hx]

/-- `reschedule_previously_remaining` changes the schedule only. -/
theorem rescheduleLoop_eq (rem : Array UInt32) (i : Nat) (t : Solver) (sw : Sweeper) :
    SchedEq sw (rescheduleLoop rem i t sw).2 := by
  fun_induction rescheduleLoop rem i t sw with
  | case1 i t sw h idx ha ih => exact ih
  | case2 i t sw h idx ha hs ih => exact ih
  | case3 i t sw h idx ha hs hn ih => exact ih
  | case4 i t sw h idx ha hs n hn ih =>
    obtain ⟨p, n, f, l, e⟩ := scheduleInner_eq t sw idx
    exact SchedEq.trans ⟨p, n, f, l, e⟩ ih
  | case5 i t sw h => exact SchedEq.refl _

/-- `schedule_sweeping` changes the schedule of the sweeper only. -/
theorem scheduleAll_eq (t : Solver) (sw : Sweeper) : SchedEq sw (scheduleAll t sw).2 := by
  have r1 := rescheduleLoop_eq t.sweepSchedule 0 t sw
  unfold scheduleAll reschedulePreviouslyRemaining scheduleAllOtherNotScheduledYet
  dsimp only
  rw [← Array.foldl_toList]
  exact r1.trans (foldOuter_eq _ _)

theorem incSweep_ak (s : Solver) : ActKey s.incSweep = ActKey s := rfl

/-- The solver of `init_sweeper` after `INC (sweep)` keeps the variables, flags and options. -/
theorem initSweeper_ak (s : Solver) : ActKey (initSweeper s.incSweep).1 = ActKey s :=
  (sweepStart_ak _).trans (incSweep_ak s)

theorem initSweeper_sw (s : Solver) :
    (initSweeper s.incSweep).2.1 = sweeperLimits (initSweeper s.incSweep).1 (freshSweeper s.vars.toNat) := by
  have hv : (initSweeper s.incSweep).1.vars = s.vars := ActKey.vars (initSweeper_ak s)
  show sweeperLimits _ (freshSweeper (initSweeper s.incSweep).1.vars.toNat) = _
  rw [hv]; rfl

/-- `INC (sweep)`, `init_sweeper` and `schedule_sweeping` up to `mark_incomplete` give a schedule. -/
theorem sweepSched_sched (s : Solver) (hv : s.vars.toNat < 2 ^ 30)
    (hact : ∀ i, s.isActive i = true → i.toNat < s.vars.toNat) :
    ActKey (sweepSched s).1 = ActKey s ∧ ∃ L, SchedL s.vars.toNat (sweepSched s).2 L := by
  have hk := initSweeper_ak s
  have hvars : (initSweeper s.incSweep).1.vars.toNat = s.vars.toNat := by rw [ActKey.vars hk]
  have h := scheduleAll_sched (initSweeper s.incSweep).1 (initSweeper s.incSweep).2.1 [] hvars
    (fun i hi => hact i (by rw [← ActKey.active hk i]; exact hi))
    (by rw [initSweeper_sw]; exact freshSched _ _ (by omega))
  exact ⟨h.1.trans hk, h.2.2⟩

/-- `all_scheduled` keeps an invariant of the steps. -/
theorem allScheduled_inv {α : Type} (P : α → Prop) (sw : Sweeper) (f : α → UInt32 → α)
    (hf : ∀ a idx, P a → P (f a idx)) (idx : UInt32) (a : α) (h : SchedChain sw idx) :
    P a → P (allScheduled sw f idx a h) := by
  fun_induction allScheduled sw f idx a h with
  | case1 => exact id
  | case2 idx a h hi ih => exact fun ha => ih (hf _ _ ha)

theorem sweepBegin_sw (s : Solver) (ch : SchedChain (sweepSched s).2 (sweepSched s).2.first) :
    (sweepBegin s ch).2.1 = (sweepSched s).2 ∧ (sweepBegin s ch).2.2 = (initSweeper s.incSweep).2.2 := by
  unfold sweepBegin scheduleSweeping
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem sweepBegin_vars (s : Solver) (ch : SchedChain (sweepSched s).2 (sweepSched s).2.first)
    (hk : ActKey (sweepSched s).1 = ActKey s) : (sweepBegin s ch).1.vars = s.vars := by
  have hv : (sweepSched s).1.vars = s.vars := ActKey.vars hk
  unfold sweepBegin scheduleSweeping markIncomplete
  dsimp only
  split
  · exact hv
  · refine allScheduled_inv (fun t : Solver => t.vars = s.vars) _ _ ?_ _ _ _ ?_
    · intro a idx ha
      split
      · rw [setVarFlag_vars]; exact ha
      · exact ha
    · split
      · exact hv
      · exact hv

/-- The options are clamped: the maximal sweeping depth fits into an `int`. -/
theorem OptsOK.sweepmaxdepth {s : Solver} (h : OptsOK s) : s.options.sweepmaxdepth < 2 ^ 31 := by
  obtain ⟨o, ho⟩ := h
  rw [ho]
  show clampOpt o.sweepmaxdepth 1 2147483647 < 2 ^ 31
  unfold clampOpt
  split
  · omega
  · split <;> omega

/-- The depth limit of `init_sweeper` is at most `sweepmaxdepth`. -/
theorem sweeperLimits_dlim (t : Solver) (sw : Sweeper) (ho : t.options.sweepmaxdepth < 2 ^ 31) :
    (sweeperLimits t sw).limDepth.toNat < 2 ^ 31 := by
  unfold sweeperLimits
  dsimp only
  generalize GET! t sweep_completed + UInt64.ofNat t.options.sweepdepth = d
  have hm : (UInt64.ofNat t.options.sweepmaxdepth).toNat < 2 ^ 31 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact ho
  generalize UInt64.ofNat t.options.sweepmaxdepth = m at hm
  split
  · rw [UInt64.toNat_toUInt32]; omega
  · rename_i hle
    have : d.toNat ≤ m.toNat := by
      have := mt (UInt64.lt_iff_toNat_lt (a := m) (b := d)).mpr hle; omega
    rw [UInt64.toNat_toUInt32]; omega

/-- The depths of a fresh sweeper are zero. -/
theorem replicate_zero_get (V i : Nat) : (Array.replicate V (0 : UInt32))[i]! = 0 := by
  by_cases hi : i < V <;> simp [hi] <;> rfl

/-! ### The start -/

/-- The schedule of `schedule_sweeping` is a list. -/
theorem sweepSched_chain (s : Solver) (hv : s.vars.toNat < 2 ^ 30) (_ho : OptsOK s)
    (hact : ∀ i, s.isActive i = true → i.toNat < s.vars.toNat) :
    SchedChain (sweepSched s).2 (sweepSched s).2.first := by
  obtain ⟨-, L, hL⟩ := sweepSched_sched s hv hact
  exact hL.chain

/-- The invariant of the main loop of `kissat_sweep` holds at its start. -/
theorem sweepBegin_swJ (s : Solver) (hv : s.vars.toNat < 2 ^ 30) (ho : OptsOK s)
    (hact : ∀ i, s.isActive i = true → i.toNat < s.vars.toNat) (ht : s.terminationFlagged = false) (ch : SchedChain (sweepSched s).2 (sweepSched s).2.first) :
    SwJ s.vars.toNat (sweepBegin s ch).2.1 (sweepBegin s ch).2.2 ∧ (sweepBegin s ch).1.vars = s.vars := by
  obtain ⟨hk, L, hL⟩ := sweepSched_sched s hv hact
  obtain ⟨e1, e2⟩ := sweepBegin_sw s ch
  refine ⟨?_, sweepBegin_vars s ch hk⟩
  rw [e1, e2]
  obtain ⟨p, n, f, l, e⟩ := scheduleAll_eq (initSweeper s.incSweep).1 (initSweeper s.incSweep).2.1
  have e' : (sweepSched s).2 = { (initSweeper s.incSweep).2.1 with prev := p, next := n, first := f, last := l } := e
  have hsw := initSweeper_sw s
  have hF := setKittenTicksLimit_facts (initSweeper s.incSweep).2.1 (sweepKitten s.incSweep)
  have hko : (initSweeper s.incSweep).1.options = s.options := ActKey.options (initSweeper_ak s)
  have hdl := sweeperLimits_dlim (initSweeper s.incSweep).1 (freshSweeper s.vars.toNat)
    (by rw [hko]; exact ho.sweepmaxdepth)
  rw [← hsw] at hdl
  have hk2 : (initSweeper s.incSweep).2.2 = setKittenTicksLimit (initSweeper s.incSweep).2.1 (sweepKitten s.incSweep) := rfl
  refine ⟨hv, ⟨L, hL⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [e', hsw]
    exact Array.size_ofFn
  · rw [e', hsw]; rfl
  · rw [e', hsw]; rfl
  · rw [hk2, hF.2.1]; rfl
  · rw [e', hsw]; rfl
  · intro i
    rw [e', hsw]
    exact replicate_zero_get _ _
  · rw [e', hsw]
    intro x hx
    exact absurd hx List.not_mem_nil
  · rw [e', hsw]; rfl
  · rw [hk2, e']; exact hF.2.2
  · rw [hk2, hF.1]; exact ht
  · rw [e', hsw]
    show s.vars.toNat ≤ (Array.replicate s.vars.toNat (0 : UInt32)).size
    simp
  · rw [e']; exact hdl

/-- The cores of the sweeper are empty at the start. -/
theorem sweepBegin_cores (s : Solver) (ch : SchedChain (sweepSched s).2 (sweepSched s).2.first) :
    (sweepBegin s ch).2.1.core0 = #[] ∧ (sweepBegin s ch).2.1.core1 = #[] := by
  rw [(sweepBegin_sw s ch).1]
  obtain ⟨p, n, f, l, e⟩ := scheduleAll_eq (initSweeper s.incSweep).1 (initSweeper s.incSweep).2.1
  have e' : (sweepSched s).2 = { (initSweeper s.incSweep).2.1 with prev := p, next := n, first := f, last := l } := e
  rw [e', initSweeper_sw]
  exact ⟨rfl, rfl⟩

end Solver
end LeanKissat
