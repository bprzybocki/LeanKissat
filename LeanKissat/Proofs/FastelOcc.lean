import LeanKissat.Proofs.FastelFfs

/-!
# Flushing the occurrences of a literal (`flush_occurrences`)

`flush_occurrences` compacts the watch list of a literal in place: it drops the watches of garbage
clauses, the binary watches of eliminated variables and the watches of the clauses it finds
subsumed (`fast_forward_subsumed`, which marks them garbage). The invariant `OccI` is stated on the
state with the original watch lists (`setW X s0.watches`), which has the invariant `FH`: only the
subsumed clauses become garbage. At the end the compacted list replaces the original one
(`DI.setWatches`). When the occurrences are within `fasteloccs` the list is flushed completely, so
the view keeps all of it (`flushOcc_spec`).
-/

namespace LeanKissat
namespace Solver

section Occ
variable {Φ : (Nat → Bool) → Prop}

/-! ### Steps that keep the invariant at a head -/

/-- A step on the view keeps `FA`, given the other fields. -/
theorem FA.step {E t t' : Solver} {T0 : List Lit} (h : FA Φ E T0 t)
    (f : ∀ S : Solver → Prop, DI Φ S t.propagate true (fv t) → DI Φ S t.propagate true (fv t'))
    (ho : t'.outOfResources = t.outOfResources) (hm : ∀ j, t'.marks.get! j = 0)
    (hp : t'.propagate = t.propagate) (htr : ∃ L, t'.trailL = T0 ++ L)
    (hns : ∀ r, t'.LiveRef r → t'.arena.redundant r = false → ∀ x ∈ t'.clauseL r, t'.IsTrue x →
      x ∈ t'.trailL.drop T0.length) :
    FA Φ E T0 t' := by
  let S' : Solver → Prop := fun v => t.outOfResources = false → CovRel E v
  have D1 : DI Φ S' t.propagate true (fv t) := h.di.recov (CovP.of h.cov)
  have D2 := f S' D1
  rw [← hp] at D2
  refine ⟨D2.recov (CovP.of trivial), fun ho' => ?_, hm, by rw [hp]; exact h.prop, htr, hns⟩
  obtain ⟨w, hw, h1⟩ := D2.cov
  exact (hw (by rw [← ho]; exact ho')).trans h1.covRel

/-- A step on the view that keeps the trail and only removes live irredundant clauses keeps `FH`. -/
theorem FH.step {E t t' : Solver} (h : FH Φ E t)
    (f : ∀ S : Solver → Prop, DI Φ S t.propagate true (fv t) → DI Φ S t.propagate true (fv t'))
    (ho : t'.outOfResources = t.outOfResources) (hm : ∀ j, t'.marks.get! j = 0)
    (hp : t'.propagate = t.propagate) (ha : t'.asg = t.asg)
    (hlive : ∀ r, t'.LiveRef r → t'.arena.redundant r = false →
      t.LiveRef r ∧ t.arena.redundant r = false ∧ t'.clauseL r = t.clauseL r) :
    FH Φ E t' := by
  have htr : t'.trailL = t.trailL := by unfold trailL; rw [ha]
  show FA Φ E t'.trailL t'
  rw [htr]
  refine FA.step h f ho hm hp ⟨[], by rw [htr, List.append_nil]⟩ (fun r hr hred x hx hxt => ?_)
  obtain ⟨l1, l2, l3⟩ := hlive r hr hred
  have hxt' : t.IsTrue x := by unfold IsTrue at hxt ⊢; rw [← ha]; exact hxt
  rw [l3] at hx
  exact absurd hxt' (h.noSat l1 l2 hx)

theorem fv_marks (s : Solver) (m : ByteArray) : fv { s with marks := m } = { fv s with marks := m } := rfl

theorem fv_stats (s : Solver) (st : Counters) : fv { s with stats := st } = { fv s with stats := st } := rfl

/-- Clear marks of the same size keep `FH`. -/
theorem FH.setMarks {E t : Solver} (h : FH Φ E t) (m : ByteArray) (hm : m.size = t.marks.size)
    (hm0 : ∀ j, m.get! j = 0) : FH Φ E { t with marks := m } :=
  h.step (fun _ D => by rw [fv_marks]; exact D.marks m hm) rfl hm0 rfl rfl (fun _ hr hred => ⟨hr, hred, rfl⟩)

/-- Removing a live irredundant clause subsumed by a clause of the view (up to false literals),
  with clear marks of the same size, keeps `FH`. -/
theorem FH.subsumed {E t : Solver} (h : FH Φ E t) {c : Ref} (hc : t.LiveRef c) {D : List Lit}
    (hD : FInW (fv t) c D) (hDc : ∀ y ∈ D, y ∈ t.clauseL c ∨ t.IsFalse y) (m : ByteArray)
    (hm : m.size = t.marks.size) (hm0 : ∀ j, m.get! j = 0) (st : Counters) :
    FH Φ E { ({ t with marks := m } : Solver).markClauseAsGarbage c with stats := st } := by
  have hlay : t.arena.Layout := h.di.lay
  have f : ∀ S : Solver → Prop, DI Φ S t.propagate true (fv t) →
      DI Φ S t.propagate true (fv { ({ t with marks := m } : Solver).markClauseAsGarbage c with stats := st }) := by
    intro S D
    rw [fv_stats, fv_mcg, fv_marks]
    have D1 := D.marks m hm
    have hcov := D1.cov_sub (c := c) hc.1 hD hDc
    exact (D1.garbage hc.1 hcov).stats st
  have hl := fun r => mcg_live (t := { t with marks := m }) hlay hc.1 (r' := r)
  have hsh := markClauseAsGarbage_shape ({ t with marks := m } : Solver) c
  generalize ({ t with marks := m } : Solver).markClauseAsGarbage c = u at hsh f hl
  refine h.step f ?_ ?_ ?_ ?_ (fun r hr hred => ?_)
  · show u.outOfResources = _
    rw [hsh]
  · intro j
    show u.marks.get! j = 0
    rw [hsh]; exact hm0 j
  · show u.propagate = _
    rw [hsh]
  · show u.asg = _
    rw [hsh]
  · obtain ⟨-, l2, l3, l4⟩ := hl r hr
    exact ⟨l2, by rw [← l4]; exact hred, l3⟩

/-! ### The literal loop of a clause without true literals -/

theorem flushOccSatLoop_nop (c : Ref) (n : Nat) (s : Solver)
    (h : ∀ j, j < n → vPos (s.value (s.arena.lit c j)) = false) (i q : Nat) :
    flushOccSatLoop c n i q s = (q, s) := by
  rw [flushOccSatLoop]
  split
  · rename_i hi
    dsimp only
    rw [ite_eq_right (by rw [h i hi]; simp)]
    exact flushOccSatLoop_nop c n s h (i + 1) q
  · rfl
termination_by n - i

/-! ### Moving the watches down -/

theorem take_succ_set {α : Type} (L : List α) (q : Nat) (x : α) (hq : q < L.length) :
    (L.set q x).take (q + 1) = L.take q ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl q), List.getElem?_set_self (by omega)]
  rfl

theorem moveWatchesDown_spec (ws : WVec) (e : Nat) (he : e = ws.size) (p q : Nat) (hq : q ≤ p) :
    ((moveWatchesDown ws e p q).1.data.toList.take (moveWatchesDown ws e p q).2) =
      ws.data.toList.take q ++ ws.data.toList.drop p := by
  rw [moveWatchesDown]
  split
  · rename_i hp
    rw [moveWatchesDown_spec _ e (by rw [he]; simp [WVec.set!, WVec.size]) (p + 1) (q + 1) (by omega)]
    have hlen : ws.data.toList.length = e := by rw [Array.length_toList]; exact he.symm
    have hg : ws.get! p = ws.data.toList[p]'(by omega) := by
      show ws.data[p]! = _
      rw [getElem!_pos ws.data p (by rw [← Array.length_toList]; omega)]; simp
    show ((ws.data.set! q (ws.get! p)).toList.take (q + 1)) ++ (ws.data.set! q (ws.get! p)).toList.drop (p + 1) = _
    rw [Array.set!, Array.toList_setIfInBounds, List.drop_set_of_lt (by omega), hg,
      take_succ_set _ _ _ (by omega), List.append_assoc, List.singleton_append,
      ← List.drop_eq_getElem_cons]
  · rename_i hp
    rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; show ws.size ≤ p; omega), List.append_nil]
termination_by e - p

/-! ### The invariant of the loop -/

/-- The invariant of the loop of `flush_occurrences` over the watches of `lit` of `s0` at position
  `p` with the compaction position `q`: the state with the original watch lists has the invariant
  `FH`; only the list of `lit` changed, its watches are watches of `s0` and it is the original list
  from position `p` on; below `q` it holds the binary watches of `s0` below `p` without those of
  eliminated variables, and the large watches below `p` that are not kept are of garbage clauses. -/
structure OccI (Φ : (Nat → Bool) → Prop) (E s0 : Solver) (lit : Lit) (p q : Nat) (X : Solver) : Prop where
  fh : FH Φ E (setW X s0.watches)
  wsz : X.watches.size = s0.watches.size
  other : ∀ i, i ≠ lit.toNat → X.watches[i]! = s0.watches[i]!
  len : (X.watchesOf lit).data.toList.length = (s0.watchesOf lit).data.toList.length
  qp : q ≤ p
  pe : p ≤ (s0.watchesOf lit).data.toList.length
  drop : (X.watchesOf lit).data.toList.drop p = (s0.watchesOf lit).data.toList.drop p
  mem : ∀ w ∈ (X.watchesOf lit).data.toList, w ∈ (s0.watchesOf lit).data.toList
  bin : ((X.watchesOf lit).data.toList.take q).filter watchIsBinary =
    ((s0.watchesOf lit).data.toList.take p).filter (fun w => watchIsBinary w && keepW s0.flags w)
  gar : ∀ w ∈ (s0.watchesOf lit).data.toList.take p, watchIsBinary w = false →
    w ∉ (X.watchesOf lit).data.toList.take q → X.arena.garbage (watchRef w) = true
  flags : ∀ v, elimF X.flags v = elimF s0.flags v
  vars : X.vars = s0.vars
  opts : X.options = s0.options
  asg : X.asg = s0.asg
  act : ∀ v, actF X.flags v = actF s0.flags v

theorem OccI.start {E s0 : Solver} (h : FH Φ E s0) (lit : Lit) : OccI Φ E s0 lit 0 0 s0 where
  fh := by rw [setW_self]; exact h
  wsz := rfl
  other _ _ := rfl
  len := rfl
  qp := Nat.le_refl 0
  pe := Nat.zero_le _
  drop := rfl
  mem _ h := h
  bin := by simp
  gar _ h := by simp at h
  flags _ := rfl
  vars := rfl
  opts := rfl
  asg := rfl
  act _ := rfl

theorem OccI.watchesOf {E s0 X : Solver} {lit : Lit} {p q : Nat} (I : OccI Φ E s0 lit p q X) {l : Lit}
    (hl : l ≠ lit) : X.watchesOf l = s0.watchesOf l :=
  I.other l.toNat (fun e => hl (UInt32.toNat_inj.mp e))

/-- The watches of `X` are watches of `s0`. -/
theorem OccI.prov {E s0 X : Solver} {lit : Lit} {p q : Nat} (I : OccI Φ E s0 lit p q X) (l : Lit) :
    ∀ w ∈ (X.watchesOf l).data.toList, w ∈ (s0.watchesOf l).data.toList := by
  intro w hw
  by_cases e : l = lit
  · subst e; exact I.mem w hw
  · rw [I.watchesOf e] at hw; exact hw

/-- A watch of `s0` is in the view of the state with the original watch lists, if it is large or
  its other literal is not eliminated. -/
theorem OccI.inView {E s0 X : Solver} {lit : Lit} {p q : Nat} (I : OccI Φ E s0 lit p q X) {l : Lit} {w : UInt32}
    (hw : w ∈ (s0.watchesOf l).data.toList) (hk : keepW s0.flags w = true) :
    w ∈ ((fv (setW X s0.watches)).watchesOf l).data.toList := by
  rw [fv_watchesOf]
  split
  · rw [fvL_data]
    exact List.mem_filter.mpr ⟨hw, by show keepW X.flags w = true; rw [keepW_congr I.flags]; exact hk⟩
  · exact hw

theorem keepW_large {fl : U32Vec} {w : UInt32} (h : watchIsBinary w = false) : keepW fl w = true := by
  unfold keepW; simp [h]

/-- The facts on a large watch of `lit` in `s0`. -/
theorem OccI.ref {E s0 X : Solver} {lit : Lit} {p q : Nat} (I : OccI Φ E s0 lit p q X)
    (hl2 : lit.toNat < 2 * s0.vars.toNat) {w : UInt32} (hw : w ∈ (s0.watchesOf lit).data.toList)
    (hnb : watchIsBinary w = false) :
    watchRef w ∈ X.refsL ∧ X.arena.redundant (watchRef w) = false ∧
      (X.arena.garbage (watchRef w) = false → lit ∈ X.clauseL (watchRef w)) :=
  I.fh.di.occ lit (by show lit.toNat < 2 * X.vars.toNat; rw [I.vars]; exact hl2) w
    (I.inView hw (keepW_large hnb)) hnb

theorem occ_drop_get {L M : List UInt32} {p : Nat} (h : L.drop p = M.drop p) (hL : p < L.length) (hM : p < M.length) :
    L[p] = M[p] := by
  rw [List.drop_eq_getElem_cons hL, List.drop_eq_getElem_cons hM] at h
  exact (List.cons.inj h).1

theorem modify_get_ne (A : Array WVec) (i j : Nat) (f : WVec → WVec) (h : j ≠ i) :
    (A.modify i f)[j]! = A[j]! := by
  by_cases hj : j < A.size
  · rw [getElem!_pos (A.modify i f) j (by simpa using hj), Array.getElem_modify, ite_eq_right (Ne.symm h),
      getElem!_pos A j hj]
  · rw [getElem!_neg (A.modify i f) j (by simpa using hj), getElem!_neg A j hj]

/-- One step of the loop: the watch at `p` is written at `q`, and kept (`b`) or dropped. -/
theorem OccI.next {E s0 X : Solver} {lit : Lit} {p q : Nat} (I : OccI Φ E s0 lit p q X)
    (hp : p < (s0.watchesOf lit).data.toList.length) (hlt : lit.toNat < s0.watches.size)
    (hl2 : lit.toNat < 2 * s0.vars.toNat) (w : UInt32) (hw : (X.watchesOf lit).get! p = w)
    (Z : Solver) (b : Bool) (hZw : Z.watches = X.watches.modify lit.toNat (·.set! q w))
    (hk : b = true → watchIsBinary w = true → keepW s0.flags w = true)
    (hd1 : b = false → watchIsBinary w = true → keepW s0.flags w = false)
    (hd2 : b = false → watchIsBinary w = false → Z.arena.garbage (watchRef w) = true)
    (hfh : FH Φ E (setW Z s0.watches)) (hfl : ∀ v, elimF Z.flags v = elimF X.flags v) (hv : Z.vars = X.vars)
    (ho : Z.options = X.options) (ha : Z.asg = X.asg) (hG : GSet X.arena Z.arena)
    (hac : ∀ v, actF Z.flags v = actF X.flags v) :
    OccI Φ E s0 lit (p + 1) (if b then q + 1 else q) Z := by
  have hpX : p < (X.watchesOf lit).data.toList.length := by rw [I.len]; exact hp
  have hwp : w = (s0.watchesOf lit).data.toList[p] := by
    rw [← hw, ← occ_drop_get I.drop hpX hp]
    show (X.watchesOf lit).data[p]! = _
    rw [getElem!_pos _ p (by simpa using hpX)]; simp
  have hlt' : lit.toNat < X.watches.size := by rw [I.wsz]; exact hlt
  have hZl : (Z.watchesOf lit).data.toList = (X.watchesOf lit).data.toList.set q w := by
    show (Z.watches[lit.toNat]!).data.toList = _
    rw [hZw, getElem!_pos _ _ (by simpa using hlt'), Array.getElem_modify, ite_eq_left rfl]
    show (((X.watches[lit.toNat]'hlt').data.set! q w)).toList = _
    rw [Array.set!, Array.toList_setIfInBounds]
    rw [show X.watchesOf lit = X.watches[lit.toNat]! from rfl, getElem!_pos X.watches lit.toNat hlt']
  have hZo : ∀ i, i ≠ lit.toNat → Z.watches[i]! = X.watches[i]! := fun i hi => by
    rw [hZw]; exact modify_get_ne _ _ _ _ hi
  have hW0 : (s0.watchesOf lit).data.toList.take (p + 1) = (s0.watchesOf lit).data.toList.take p ++ [w] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hp, hwp]; rfl
  have hqp := I.qp
  have hqL : q < (X.watchesOf lit).data.toList.length := by omega
  refine ⟨hfh, by rw [hZw, Array.size_modify]; exact I.wsz, fun i hi => (hZo i hi).trans (I.other i hi),
    by rw [hZl, List.length_set]; exact I.len, by have := I.qp; cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega, by omega, ?_, ?_, ?_, ?_,
    fun v => (hfl v).trans (I.flags v), hv.trans I.vars, ho.trans I.opts, ha.trans I.asg,
    fun v => (hac v).trans (I.act v)⟩
  · rw [hZl, List.drop_set_of_lt (i := q) (j := p + 1) (by omega), ← List.drop_drop, I.drop, List.drop_drop]
  · intro w' hw'
    rw [hZl] at hw'
    rcases List.mem_or_eq_of_mem_set hw' with h1 | h1
    · exact I.mem w' h1
    · rw [h1, hwp]; exact List.getElem_mem hp
  · rw [hW0, hZl, List.filter_append]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      rw [List.take_set_of_le (Nat.le_refl q), I.bin]
      cases hb : watchIsBinary w
      · simp [hb]
      · simp [hb, hd1 rfl hb]
    · simp only [ite_true]
      rw [take_succ_set _ _ _ hqL, List.filter_append, I.bin]
      cases hb : watchIsBinary w
      · simp [hb]
      · simp [hb, hk rfl hb]
  · intro w' hw' hnb hnk
    rw [hW0] at hw'
    have hK : ∀ y ∈ (X.watchesOf lit).data.toList.take q, y ∈ (Z.watchesOf lit).data.toList.take (if b then q + 1 else q) := by
      intro y hy
      rw [hZl]
      cases b
      · simp only [Bool.false_eq_true, ite_false]; rw [List.take_set_of_le (Nat.le_refl q)]; exact hy
      · simp only [ite_true]; rw [take_succ_set _ _ _ hqL]; exact List.mem_append_left _ hy
    rcases List.mem_append.mp hw' with h1 | h1
    · have hg := I.gar w' h1 hnb (fun hy => hnk (hK w' hy))
      have hr := (I.ref hl2 (List.mem_of_mem_take h1) hnb).1
      exact (hG.flags hr).2.2 hg
    · have e : w' = w := by simpa using h1
      subst e
      cases b
      · exact hd2 rfl hnb
      · exfalso; apply hnk
        simp only [ite_true]; rw [hZl, take_succ_set _ _ _ hqL]; simp

/-- `fast_forward_subsumed` in the loop keeps the invariant `FH` of the state with the original
  watch lists: a subsumed clause is subsumed by a clause of the view. -/
theorem OccI.ffs {E s0 X : Solver} {lit : Lit} {p q : Nat} (I : OccI Φ E s0 lit p q X)
    {ref : Ref} (hc : X.LiveRef ref) (hred : X.arena.redundant ref = false) :
    FH Φ E (setW (X.fastForwardSubsumed ref).2 s0.watches) ∧ (X.fastForwardSubsumed ref).2.watches = X.watches ∧
      (∀ v, elimF (X.fastForwardSubsumed ref).2.flags v = elimF X.flags v) ∧
      (X.fastForwardSubsumed ref).2.vars = X.vars ∧ (X.fastForwardSubsumed ref).2.options = X.options ∧
      (X.fastForwardSubsumed ref).2.asg = X.asg ∧ GSet X.arena (X.fastForwardSubsumed ref).2.arena ∧
      ((X.fastForwardSubsumed ref).1 = true → (X.fastForwardSubsumed ref).2.arena.garbage ref = true) ∧
      (∀ v, actF (X.fastForwardSubsumed ref).2.flags v = actF X.flags v) := by
  have hT := I.fh
  have D := hT.di
  have hlay : X.arena.Layout := D.lay
  have hm0 : ∀ j, X.marks.get! j = 0 := hT.marks
  obtain ⟨z1, z2, z3⟩ := ffs_spec X ref hm0
  have hsz := ffs_msize X ref
  generalize X.fastForwardSubsumed ref = F at z1 z2 z3 hsz
  obtain ⟨sub, R⟩ := F
  dsimp only at z1 z2 z3 hsz ⊢
  cases sub
  · obtain ⟨m, rfl⟩ := z3 rfl
    exact ⟨hT.setMarks m hsz z1, rfl, fun _ => rfl, rfl, rfl, rfl, GSet.refl _, fun e => absurd e (by simp),
      fun _ => rfl⟩
  · obtain ⟨⟨k, hk, w, hw, M, hM, hW⟩, m, st, rfl⟩ := z2 rfl
    have hmm : (({ X with marks := m } : Solver).markClauseAsGarbage ref).marks = m := by
      rw [markClauseAsGarbage_shape]
    dsimp only at z1 hsz
    rw [hmm] at z1 hsz
    have hMc : ∀ y, Mk M y → y ∈ X.clauseL ref := by
      intro y hy
      obtain ⟨k', -, hk', e⟩ := hM y.toNat hy
      rw [← UInt32.toNat_inj.mp e]; exact lit_mem_clauseL' hk'
    have hw' := I.prov _ w hw
    have hcT : (fv (setW X s0.watches)).LiveRef ref := hc
    obtain ⟨D0, hD, hDc⟩ : ∃ D0, FInW (fv (setW X s0.watches)) ref D0 ∧
        ∀ y ∈ D0, y ∈ (setW X s0.watches).clauseL ref ∨ (setW X s0.watches).IsFalse y := by
      rcases hW with ⟨hb, hmk⟩ | ⟨hnb, hne, hg, hall⟩
      · have hkeep : keepW s0.flags w = true := by
          unfold keepW
          cases he : elimF s0.flags (IDX (watchLit w)).toNat
          · simp
          · exfalso
            have he' : elimF (fv (setW X s0.watches)).flags (IDX (watchLit w)).toNat = true := by
              show elimF X.flags _ = true; rw [I.flags]; exact he
            exact D.noElimClause he' ref hcT hred (watchLit w) (hMc _ hmk) rfl
        refine ⟨[X.arena.lit ref k, watchLit w], Or.inl ⟨_, _, ⟨w, I.inView hw' hkeep, hb, rfl⟩, rfl⟩, ?_⟩
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact Or.inl (lit_mem_clauseL' hk)
        · exact Or.inl (hMc _ hmk)
      · have hinV := I.inView hw' (keepW_large hnb)
        have hx2 : (X.arena.lit ref k).toNat < 2 * (fv (setW X s0.watches)).vars.toNat := by
          apply Classical.byContradiction; intro hx
          have := D.hiw (X.arena.lit ref k) (by omega)
          rw [this] at hinV; simp at hinV
        obtain ⟨o1, o2, -⟩ := D.occ _ hx2 w hinV hnb
        refine ⟨(fv (setW X s0.watches)).clauseL (watchRef w), Or.inr ⟨watchRef w, hne, ⟨o1, hg⟩, o2, rfl⟩, ?_⟩
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        rcases hall j (List.mem_range.mp hj) with h1 | h1
        · exact Or.inr ((vneg_val D.core _).mp h1)
        · exact Or.inl (hMc _ h1)
    have e : setW { ({ X with marks := m } : Solver).markClauseAsGarbage ref with stats := st } s0.watches =
        { (({ setW X s0.watches with marks := m } : Solver)).markClauseAsGarbage ref with stats := st } := by
      show { setW (({ X with marks := m } : Solver).markClauseAsGarbage ref) s0.watches with stats := st } = _
      rw [← markClauseAsGarbage_w]; rfl
    obtain ⟨-, l2, l3, -⟩ := markClauseAsGarbage_lf ({ X with marks := m } : Solver) ref
    obtain ⟨G, hg, -⟩ := setGarbage_gset hlay hc.1
    have hFH : FH Φ E (setW { ({ X with marks := m } : Solver).markClauseAsGarbage ref with stats := st } s0.watches) := by
      rw [e]
      exact hT.subsumed hcT hD hDc m hsz z1 st
    have f1 := fun v => elimF_mcg ({ X with marks := m } : Solver) ref v
    have f2 := mcg_vars ({ X with marks := m } : Solver) ref
    have f3 := mcg_asg ({ X with marks := m } : Solver) ref
    have f4 : (({ X with marks := m } : Solver).markClauseAsGarbage ref).options = X.options := by
      rw [markClauseAsGarbage_shape]
    have f5 := fun v => congrFun (actF_markClauseAsGarbage ({ X with marks := m } : Solver) ref) v
    generalize ({ X with marks := m } : Solver).markClauseAsGarbage ref = u at f1 f2 f3 f4 f5 hFH l2 l3
    exact ⟨hFH, l3, f1, f2, f4, f3, by rw [l2]; exact G, fun _ => by rw [l2]; exact hg, f5⟩


/-! ### The loop -/

theorem flushOccLoop_spec {E s0 : Solver} {lit : Lit} (hlt : lit.toNat < s0.watches.size)
    (hl2 : lit.toNat < 2 * s0.vars.toNat) (p q res : Nat) (X : Solver) (I : OccI Φ E s0 lit p q X)
    (hr : res ≤ s0.options.fasteloccs) :
    OccI Φ E s0 lit (flushOccLoop lit (s0.watchesOf lit).size p q res X).1
      (flushOccLoop lit (s0.watchesOf lit).size p q res X).2.1
      (flushOccLoop lit (s0.watchesOf lit).size p q res X).2.2.2 ∧
    ((flushOccLoop lit (s0.watchesOf lit).size p q res X).2.2.1 ≤ s0.options.fasteloccs →
      (flushOccLoop lit (s0.watchesOf lit).size p q res X).1 = (s0.watchesOf lit).size) := by
  rw [flushOccLoop]
  split
  · rename_i hp
    have hpL : p < (s0.watchesOf lit).data.toList.length := by simpa [WVec.size] using hp
    dsimp only
    generalize hw : (X.watchesOf lit).get! p = w
    have hwm : w ∈ (s0.watchesOf lit).data.toList := by
      have := I.mem w (by
        rw [← hw]; show (X.watchesOf lit).data[p]! ∈ _
        rw [getElem!_pos _ p (by rw [← Array.length_toList, I.len]; exact hpL)]; simp)
      exact this
    have N := fun (b : Bool) hk hd1 hd2 => I.next hpL hlt hl2 w hw (X.modifyWatches lit (·.set! q w)) b rfl hk hd1 hd2
      I.fh (fun _ => rfl) rfl rfl rfl (GSet.refl _) (fun _ => rfl)
    have hXar : (X.modifyWatches lit (·.set! q w)).arena = X.arena := rfl
    have hXo : (X.modifyWatches lit (·.set! q w)).options = X.options := rfl
    have hXw : (X.modifyWatches lit (·.set! q w)).watches = X.watches.modify lit.toNat (·.set! q w) := rfl
    have hXT : setW (X.modifyWatches lit (·.set! q w)) s0.watches = setW X s0.watches := rfl
    have hXfl : (X.modifyWatches lit (·.set! q w)).flags = X.flags := rfl
    have hXv : (X.modifyWatches lit (·.set! q w)).vars = X.vars := rfl
    have hXa : (X.modifyWatches lit (·.set! q w)).asg = X.asg := rfl
    have hXval : ∀ o, (X.modifyWatches lit (·.set! q w)).value o = X.value o := fun _ => rfl
    have D := I.fh.di
    generalize X.modifyWatches lit (·.set! q w) = X' at N hXar hXo hXw hXT hXfl hXv hXa hXval
    have hopt : X'.options = s0.options := hXo.trans I.opts
    split
    · rename_i hb
      split
      · rename_i hv
        refine flushOccLoop_spec hlt hl2 (p + 1) (q + 1) res X' (N true (fun _ _ => ?_) (fun e => by cases e)
          (fun e => by cases e)) hr
        unfold keepW
        cases he : elimF s0.flags (IDX (watchLit w)).toNat
        · simp
        · exfalso
          have he' : elimF (fv (setW X s0.watches)).flags (IDX (watchLit w)).toNat = true := by
            show elimF X.flags _ = true; rw [I.flags]; exact he
          have h0 := D.elimVal he'
          rw [hXval] at hv
          have : X.value (watchLit w) = 0 := h0
          rw [this] at hv; exact absurd hv (by decide)
      split
      · rename_i _ he
        refine flushOccLoop_spec hlt hl2 (p + 1) q res X' (N false (fun e => by cases e) (fun _ _ => ?_)
          (fun _ e => by rw [hb] at e; cases e)) hr
        unfold keepW
        have : elimF s0.flags (IDX (watchLit w)).toNat = true := by
          rw [← I.flags, ← hXfl]; exact he
        rw [this, hb]; rfl
      · rename_i _ he
        have hk : watchIsBinary w = true → keepW s0.flags w = true := fun _ => by
          unfold keepW
          have : elimF s0.flags (IDX (watchLit w)).toNat = false := by
            rw [← I.flags, ← hXfl]
            cases e : elimF X'.flags (IDX (watchLit w)).toNat
            · rfl
            · exact absurd e he
          rw [this]; simp
        split
        · rename_i hgt
          refine ⟨N true (fun _ => hk) (fun e => by cases e) (fun e => by cases e), fun hle => ?_⟩
          rw [hopt] at hgt; dsimp only at hle; omega
        · rename_i hgt
          exact flushOccLoop_spec hlt hl2 (p + 1) (q + 1) (res + 1) X'
            (N true (fun _ => hk) (fun e => by cases e) (fun e => by cases e)) (by rw [hopt] at hgt; omega)
    · rename_i hb
      have hnb : watchIsBinary w = false := by simpa using hb
      have I' := N true (fun _ e => by rw [hnb] at e; cases e) (fun e => by cases e) (fun e => by cases e)
      split
      · rename_i hg
        exact flushOccLoop_spec hlt hl2 (p + 1) q res X' (N false (fun e => by cases e)
          (fun _ e => by rw [hnb] at e; cases e) (fun _ _ => hg)) hr
      split
      · rename_i _ hgt
        refine ⟨I', fun hle => ?_⟩
        dsimp only at hle; rw [hopt] at hle; omega
      · rename_i hg _
        have hg' : X.arena.garbage (watchRef w) = false := by rw [← hXar]; simpa using hg
        obtain ⟨o1, o2, -⟩ := I.ref hl2 hwm hnb
        have hc : X.LiveRef (watchRef w) := ⟨o1, hg'⟩
        have hns : ∀ j, j < (X'.arena.size (watchRef w)).toNat →
            vPos (X'.value (X'.arena.lit (watchRef w) j)) = false := by
          intro j hj
          rw [hXval, hXar]
          rw [hXar] at hj
          cases e : vPos (X.value (X.arena.lit (watchRef w) j))
          · rfl
          · exfalso
            exact I.fh.noSat (r := watchRef w) hc o2 (lit_mem_clauseL' hj) ((vpos_val D.core _).mp e)
        rw [flushOccSatLoop_nop _ _ _ hns]
        dsimp only
        have hc' : X'.LiveRef (watchRef w) := by unfold LiveRef refsL; rw [hXar]; exact hc
        have hred' : X'.arena.redundant (watchRef w) = false := by rw [hXar]; exact o2
        have F := I'.ffs hc' hred'
        split
        · generalize X'.fastForwardSubsumed (watchRef w) = r at F
          obtain ⟨sub, Z⟩ := r
          obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := F
          dsimp only at f1 f2 f3 f4 f5 f6 f7 f8 f9 ⊢
          have hZw : Z.watches = X.watches.modify lit.toNat (·.set! q w) := f2.trans hXw
          have hG : GSet X.arena Z.arena := by rw [← hXar]; exact f7
          have hZo : Z.options = s0.options := f5.trans hopt
          cases sub
          · have IZ := I.next hpL hlt hl2 w hw Z true hZw (fun _ e => by rw [hnb] at e; cases e)
              (fun e => by cases e) (fun e => by cases e) f1 (fun v => (f3 v).trans (by rw [hXfl]))
              (f4.trans hXv) (f5.trans hXo) (f6.trans hXa) hG (fun v => (f9 v).trans (by rw [hXfl]))
            simp only [Bool.false_eq_true, ite_false]
            split
            · rename_i hgt
              refine ⟨IZ, fun hle => ?_⟩
              dsimp only at hle; rw [hZo] at hgt; omega
            · rename_i hgt
              exact flushOccLoop_spec hlt hl2 (p + 1) (q + 1) (res + 1) Z IZ (by rw [hZo] at hgt; omega)
          · have IZ := I.next hpL hlt hl2 w hw Z false hZw (fun e => by cases e)
              (fun _ e => by rw [hnb] at e; cases e) (fun _ _ => f8 rfl) f1 (fun v => (f3 v).trans (by rw [hXfl]))
              (f4.trans hXv) (f5.trans hXo) (f6.trans hXa) hG (fun v => (f9 v).trans (by rw [hXfl]))
            simp only [ite_true, Nat.add_sub_cancel]
            exact flushOccLoop_spec hlt hl2 (p + 1) q res Z IZ hr
        · simp only [Bool.false_eq_true, ite_false]
          split
          · rename_i _ hgt
            refine ⟨I', fun hle => ?_⟩
            dsimp only at hle; rw [hopt] at hgt; omega
          · rename_i _ hgt
            exact flushOccLoop_spec hlt hl2 (p + 1) (q + 1) (res + 1) X' I' (by rw [hopt] at hgt; omega)
  · rename_i hp
    refine ⟨I, fun _ => ?_⟩
    have := I.pe
    simp only [Array.length_toList] at this
    show p = (s0.watchesOf lit).size
    have : p ≤ (s0.watchesOf lit).size := this
    omega
termination_by (s0.watchesOf lit).size - p

/-! ### Replacing the list of `lit` by the compacted list -/

theorem bin_list (K T D : List UInt32) (k : UInt32 → Bool)
    (hK : K.filter watchIsBinary = T.filter (fun w => watchIsBinary w && k w)) :
    ((K ++ D).filter k).filter watchIsBinary = ((T ++ D).filter k).filter watchIsBinary := by
  simp only [List.filter_filter, List.filter_append]
  congr 1
  have e1 : K.filter (fun a => watchIsBinary a && k a) = (K.filter watchIsBinary).filter k := by
    rw [List.filter_filter]; congr 1; funext a; rw [Bool.and_comm]
  rw [e1, hK, List.filter_filter]
  congr 1; funext a
  cases watchIsBinary a <;> cases k a <;> rfl

/-- The compacted list of `lit` keeps the invariant `FH`. -/
theorem OccI.final {E s0 X : Solver} {lit : Lit} {p q : Nat} (I : OccI Φ E s0 lit p q X)
    (hl2 : lit.toNat < 2 * s0.vars.toNat) (W' : Array WVec) (hsz : W'.size = X.watches.size)
    (ho : ∀ i, i ≠ lit.toNat → W'[i]! = X.watches[i]!)
    (hl : (W'[lit.toNat]!).data.toList =
      (X.watchesOf lit).data.toList.take q ++ (s0.watchesOf lit).data.toList.drop p) :
    FH Φ E (setW X W') := by
  have hT := I.fh
  have D := hT.di
  have hlay : X.arena.Layout := D.lay
  have hv : X.vars = s0.vars := I.vars
  -- the new view and the old view
  have hVi : ∀ i, i ≠ lit.toNat → (fvW (setW X W'))[i]! = (fv (setW X s0.watches)).watches[i]! := by
    intro i hi
    show (fvW (setW X W'))[i]! = (fvW (setW X s0.watches))[i]!
    rw [fvW_get, fvW_get]
    show (if i < 2 * X.vars.toNat then fvL X.flags W'[i]! else W'[i]!) =
      (if i < 2 * X.vars.toNat then fvL X.flags s0.watches[i]! else s0.watches[i]!)
    rw [ho i hi, I.other i hi]
  have hVl : ((fvW (setW X W'))[lit.toNat]!).data.toList =
      ((X.watchesOf lit).data.toList.take q ++ (s0.watchesOf lit).data.toList.drop p).filter (keepW X.flags) := by
    rw [fvW_get]
    show ((if lit.toNat < 2 * X.vars.toNat then fvL X.flags W'[lit.toNat]! else W'[lit.toNat]!)).data.toList = _
    rw [ite_eq_left (by rw [hv]; exact hl2), fvL_data, hl]
  have hOl : ((fv (setW X s0.watches)).watches[lit.toNat]!).data.toList =
      (s0.watchesOf lit).data.toList.filter (keepW X.flags) := by
    show ((fv (setW X s0.watches)).watchesOf lit).data.toList = _
    rw [fv_watchesOf_lo _ (by show lit.toNat < 2 * X.vars.toNat; rw [hv]; exact hl2), fvL_data]; rfl
  have hk : keepW X.flags = keepW s0.flags := keepW_congr I.flags
  have hW0 : ∀ w ∈ (X.watchesOf lit).data.toList.take q ++ (s0.watchesOf lit).data.toList.drop p,
      w ∈ (s0.watchesOf lit).data.toList := by
    intro w hw
    rcases List.mem_append.mp hw with h1 | h1
    · exact I.mem w (List.mem_of_mem_take h1)
    · exact List.mem_of_mem_drop h1
  have hVsz : (fvW (setW X W')).size = (fv (setW X s0.watches)).watches.size := by
    show (fvW (setW X W')).size = (fvW (setW X s0.watches)).size
    rw [fvW_size, fvW_size]; show W'.size = s0.watches.size; rw [hsz, I.wsz]
  refine hT.step (fun S D' => ?_) rfl hT.marks rfl rfl (fun _ hr hred => ⟨hr, hred, rfl⟩)
  have DW := D'.setWatches (fvW (setW X W')) ?_ ?_ ?_ ?_
  · exact DW
  · -- the binary watches
    apply Array.ext
    · simp only [Array.size_map]; exact hVsz
    · intro i h1 h2
      simp only [Array.getElem_map]
      have h1' : i < (fvW (setW X W')).size := by simpa using h1
      have h2' : i < (fv (setW X s0.watches)).watches.size := by simpa using h2
      rw [← getElem!_pos _ i h1', ← getElem!_pos _ i h2']
      by_cases e : i = lit.toNat
      · subst e
        unfold binOnly
        congr 1
        apply Array.toList_inj.mp
        rw [Array.toList_filter, Array.toList_filter, hVl, hOl, hk]
        conv => rhs; rw [← List.take_append_drop p (s0.watchesOf lit).data.toList]
        exact bin_list _ _ _ _ I.bin
      · rw [hVi i e]
  · intro l hl' w hw hnb
    by_cases e : l = lit
    · subst e
      have hw' : w ∈ ((fvW (setW X W'))[l.toNat]!).data.toList := hw
      rw [hVl] at hw'
      exact I.ref hl2 (hW0 w (List.mem_filter.mp hw').1) hnb
    · have hw' : w ∈ ((fvW (setW X W'))[l.toNat]!).data.toList := hw
      rw [hVi l.toNat (fun h => e (UInt32.toNat_inj.mp h))] at hw'
      exact D'.occ l hl' w hw' hnb
  · intro l hl'
    have e : l.toNat ≠ lit.toNat := by
      intro h
      have h1 : 2 * (fv (setW X s0.watches)).vars.toNat ≤ lit.toNat := by rw [← h]; exact hl'
      have h2 : (fv (setW X s0.watches)).vars.toNat = s0.vars.toNat := by
        rw [show (fv (setW X s0.watches)).vars = s0.vars from hv]
      omega
    show ((fvW (setW X W'))[l.toNat]!).data.toList = []
    rw [hVi l.toNat e]; exact D'.hiw l hl'
  · intro _ r hr hred x hx
    have hc := D'.conn rfl r hr hred x hx
    show largeWatch r ∈ ((fvW (setW X W'))[x.toNat]!).data.toList
    by_cases e : x = lit
    · subst e
      rw [hVl]
      have hc' : largeWatch r ∈ ((fv (setW X s0.watches)).watches[x.toNat]!).data.toList := hc
      rw [hOl] at hc'
      have hm := (List.mem_filter.mp hc').1
      refine List.mem_filter.mpr ⟨?_, keepW_large (large_mask r)⟩
      rw [← List.take_append_drop p (s0.watchesOf x).data.toList] at hm
      rcases List.mem_append.mp hm with h1 | h1
      · apply List.mem_append_left
        apply Classical.byContradiction; intro hn
        have hg := I.gar _ h1 (large_mask r) hn
        rw [watchRef_largeWatch r (ref_lt_of_mem hlay hr.1)] at hg
        have : X.arena.garbage r = false := hr.2
        rw [this] at hg; cases hg
      · exact List.mem_append_right _ h1
    · rw [hVi x.toNat (fun h => e (UInt32.toNat_inj.mp h))]; exact hc

/-! ### `flush_occurrences` -/

/-- `flush_occurrences` keeps the invariant `FH` and changes only the list of `lit`; when the
  occurrences are within `fasteloccs`, the view keeps all of that list. -/
theorem flushOcc_spec {E s0 : Solver} (h : FH Φ E s0) (lit : Lit) :
    FH Φ E (s0.flushOccurrences lit).2 ∧
    (s0.flushOccurrences lit).2.watches.size = s0.watches.size ∧
    (∀ i, i ≠ lit.toNat → (s0.flushOccurrences lit).2.watches[i]! = s0.watches[i]!) ∧
    (∀ v, elimF (s0.flushOccurrences lit).2.flags v = elimF s0.flags v) ∧
    (s0.flushOccurrences lit).2.vars = s0.vars ∧ (s0.flushOccurrences lit).2.options = s0.options ∧
    (s0.flushOccurrences lit).2.asg = s0.asg ∧
    ((s0.flushOccurrences lit).1 ≤ s0.options.fasteloccs →
      ∀ w ∈ ((s0.flushOccurrences lit).2.watchesOf lit).data.toList, keepW s0.flags w = true) ∧
    (∀ v, actF (s0.flushOccurrences lit).2.flags v = actF s0.flags v) := by
  unfold flushOccurrences
  dsimp only
  by_cases he : (s0.watchesOf lit).size = 0
  · rw [he, flushOccLoop, ite_eq_right (Nat.lt_irrefl 0)]
    dsimp only
    rw [ite_eq_right (Nat.lt_irrefl 0)]
    refine ⟨h, rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl, fun _ w hw => ?_, fun _ => rfl⟩
    have : (s0.watchesOf lit).data.toList = [] :=
      List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact he)
    rw [this] at hw; cases hw
  have hlt : lit.toNat < s0.watches.size := watchesOf_bound (by simpa using he)
  have hl2 : lit.toNat < 2 * s0.vars.toNat := by
    apply Classical.byContradiction; intro hl
    have h1 := h.di.hiw lit (by show 2 * s0.vars.toNat ≤ lit.toNat; omega)
    rw [fv_watchesOf_hi _ (by omega)] at h1
    apply he
    have := congrArg List.length h1
    rw [Array.length_toList] at this; exact this
  obtain ⟨I, hex⟩ := flushOccLoop_spec hlt hl2 0 0 0 s0 (OccI.start h lit) (Nat.zero_le _)
  generalize flushOccLoop lit (s0.watchesOf lit).size 0 0 0 s0 = r at I hex
  obtain ⟨p, q, res, X⟩ := r
  dsimp only at I hex ⊢
  have hqp := I.qp
  have hXlt : lit.toNat < X.watches.size := by rw [I.wsz]; exact hlt
  have hXl : X.watches[lit.toNat]'hXlt = X.watchesOf lit := (getElem!_pos X.watches lit.toNat hXlt).symm
  obtain ⟨W', hR, hsz, hoth, hl⟩ : ∃ W' : Array WVec,
      (if q < p then (res, X.modifyWatches lit (fun ws =>
          let (ws, q') := moveWatchesDown ws (s0.watchesOf lit).size p q; ws.shrink q')) else (res, X)) =
        (res, setW X W') ∧ W'.size = X.watches.size ∧ (∀ i, i ≠ lit.toNat → W'[i]! = X.watches[i]!) ∧
      (W'[lit.toNat]!).data.toList =
        (X.watchesOf lit).data.toList.take q ++ (s0.watchesOf lit).data.toList.drop p := by
    split
    · refine ⟨X.watches.modify lit.toNat (fun ws =>
          let (ws, q') := moveWatchesDown ws (s0.watchesOf lit).size p q; ws.shrink q'), rfl,
        Array.size_modify .., fun i hi => modify_get_ne _ _ _ _ hi, ?_⟩
      rw [getElem!_pos _ _ (by simpa using hXlt), Array.getElem_modify, ite_eq_left rfl, hXl]
      dsimp only
      have he' : (s0.watchesOf lit).size = (X.watchesOf lit).size := by
        have := I.len; rw [Array.length_toList, Array.length_toList] at this; exact this.symm
      have hm := moveWatchesDown_spec (X.watchesOf lit) (s0.watchesOf lit).size he' p q hqp
      generalize moveWatchesDown (X.watchesOf lit) (s0.watchesOf lit).size p q = r at hm
      obtain ⟨ws, q'⟩ := r
      dsimp only at hm ⊢
      show (ws.data.shrink q').toList = _
      rw [Array.toList_shrink, hm, I.drop]
    · refine ⟨X.watches, rfl, rfl, fun _ _ => rfl, ?_⟩
      have : q = p := by omega
      subst this
      show (X.watchesOf lit).data.toList = _
      rw [← I.drop, List.take_append_drop]
  rw [hR]
  dsimp only
  refine ⟨I.final hl2 W' hsz hoth hl, by show W'.size = _; rw [hsz, I.wsz], fun i hi => (hoth i hi).trans (I.other i hi),
    I.flags, I.vars, I.opts, I.asg, fun hres w hw => ?_, I.act⟩
  have hpe := hex hres
  have hw' : w ∈ (W'[lit.toNat]!).data.toList := hw
  rw [hl, hpe, List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_refl _), List.append_nil] at hw'
  by_cases hb : watchIsBinary w = true
  · have h1 : w ∈ ((X.watchesOf lit).data.toList.take q).filter watchIsBinary := List.mem_filter.mpr ⟨hw', hb⟩
    rw [I.bin] at h1
    have h2 := (List.mem_filter.mp h1).2
    simp only [Bool.and_eq_true] at h2
    exact h2.2
  · exact keepW_large (by simpa using hb)

/-! ### Gathering the candidates -/

theorem gatherLoop_fh {E : Solver} (n pivot : Nat) (cands : Array FastelCandidate) (s : Solver) (h : FH Φ E s) :
    FH Φ E (gatherLoop n pivot cands s).2 := by
  rw [gatherLoop]
  split
  · dsimp only
    split
    · exact gatherLoop_fh n (pivot + 1) cands s h
    split
    · exact gatherLoop_fh n (pivot + 1) cands s h
    have F1 := (flushOcc_spec h (LIT (UInt32.ofNat pivot))).1
    generalize s.flushOccurrences (LIT (UInt32.ofNat pivot)) = r at F1
    obtain ⟨pos, s1⟩ := r
    dsimp only at F1 ⊢
    split
    · exact gatherLoop_fh n (pivot + 1) cands s1 F1
    have F2 := (flushOcc_spec F1 (LIT (UInt32.ofNat pivot))).1
    generalize s1.flushOccurrences (LIT (UInt32.ofNat pivot)) = r at F2
    obtain ⟨neg, s2⟩ := r
    dsimp only at F2 ⊢
    split
    · exact gatherLoop_fh n (pivot + 1) cands s2 F2
    split
    · exact gatherLoop_fh n (pivot + 1) cands s2 F2
    · exact gatherLoop_fh n (pivot + 1) _ s2 F2
  · exact h
termination_by n - pivot

theorem gatherCandidates_spec {E s : Solver} (h : FH Φ E s) : FH Φ E s.gatherCandidates.2 :=
  gatherLoop_fh _ 0 #[] s h

end Occ

end Solver
end LeanKissat
