import LeanKissat.Proofs.ActInv

/-!
# Array sizes

`SzMono t s`: the per-variable arrays of `t` are at least as large as those of `s`, with the same
capacity `size`. Assignments, fixing and deactivating keep the sizes.
-/

namespace LeanKissat
namespace Heap

theorem bubbleUp_pos_size (h : Heap) (idx : UInt32) : (h.bubbleUp idx).pos.size = h.pos.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  unfold bubbleUp
  dsimp only
  have := bubbleUpLoop_pos_size stack pos score (score.get! idx.toNat) (pos.get! idx.toNat).toNat
  generalize bubbleUpLoop stack pos score (score.get! idx.toNat) (pos.get! idx.toNat).toNat = R at this
  obtain ⟨a, b, c⟩ := R
  simp only [U32Vec.size_set!]; exact this

theorem bubbleDown_pos_size (h : Heap) (idx : UInt32) : (h.bubbleDown idx).pos.size = h.pos.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  unfold bubbleDown
  dsimp only
  have := bubbleDownLoop_pos_size stack pos score stack.size (score.get! idx.toNat) (pos.get! idx.toNat).toNat
  generalize bubbleDownLoop stack pos score stack.size (score.get! idx.toNat) (pos.get! idx.toNat).toNat = R at this
  obtain ⟨a, b, c⟩ := R
  simp only [U32Vec.size_set!]; exact this

theorem heapImport_pos_size (h : Heap) (idx : UInt32) : (h.heapImport idx).pos.size = h.pos.size := by
  unfold heapImport; split
  · obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
    unfold enlarge; dsimp only; exact fillPos_size _ _ _
  · rfl

theorem push_pos_size (h : Heap) (idx : UInt32) : (h.push idx).pos.size = h.pos.size := by
  unfold push
  dsimp only
  rw [bubbleUp_pos_size]
  have := heapImport_pos_size h idx
  generalize h.heapImport idx = h1 at this
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h1
  simp only [U32Vec.size_set!]; exact this

theorem pop_pos_size (h : Heap) (idx : UInt32) : (h.pop idx).pos.size = h.pos.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  unfold pop
  dsimp only
  split
  · simp [U32Vec.size_set!]
  · rw [bubbleDown_pos_size, bubbleUp_pos_size]; simp [U32Vec.size_set!]

theorem popMax_pos_size (h : Heap) : h.popMax.2.pos.size = h.pos.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  unfold popMax
  dsimp only
  split
  · simp [U32Vec.size_set!]
  · rw [bubbleDown_pos_size]; simp [U32Vec.size_set!]

theorem update_pos_size (h : Heap) (idx : UInt32) (sc : Float) : (h.update idx sc).pos.size = h.pos.size := by
  unfold update
  dsimp only
  split
  · rfl
  · have := heapImport_pos_size h idx
    generalize h.heapImport idx = h1 at this
    obtain ⟨tainted, vars, size, stack, score, pos⟩ := h1
    dsimp only
    split
    · exact this
    · split
      · rw [bubbleUp_pos_size]; exact this
      · rw [bubbleDown_pos_size]; exact this

/-! The heap capacity `size` is changed only by `kissat_resize_heap`. -/

theorem bubbleUp_hsize (h : Heap) (idx : UInt32) : (h.bubbleUp idx).size = h.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  unfold bubbleUp
  dsimp only

theorem bubbleDown_hsize (h : Heap) (idx : UInt32) : (h.bubbleDown idx).size = h.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  unfold bubbleDown
  dsimp only

theorem heapImport_hsize (h : Heap) (idx : UInt32) : (h.heapImport idx).size = h.size := by
  unfold heapImport; split
  · obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
    rfl
  · rfl

theorem push_hsize (h : Heap) (idx : UInt32) : (h.push idx).size = h.size := by
  unfold push
  dsimp only
  rw [bubbleUp_hsize]
  have := heapImport_hsize h idx
  generalize h.heapImport idx = h1 at this
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h1
  exact this

theorem pop_hsize (h : Heap) (idx : UInt32) : (h.pop idx).size = h.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  unfold pop
  dsimp only
  split
  · rfl
  · rw [bubbleDown_hsize, bubbleUp_hsize]

theorem popMax_hsize (h : Heap) : h.popMax.2.size = h.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  unfold popMax
  dsimp only
  split
  · rfl
  · rw [bubbleDown_hsize]

theorem update_hsize (h : Heap) (idx : UInt32) (sc : Float) : (h.update idx sc).size = h.size := by
  unfold update
  dsimp only
  split
  · rfl
  · have := heapImport_hsize h idx
    generalize h.heapImport idx = h1 at this
    obtain ⟨tainted, vars, size, stack, score, pos⟩ := h1
    dsimp only
    split
    · exact this
    · split
      · rw [bubbleUp_hsize]; exact this
      · rw [bubbleDown_hsize]; exact this

theorem rescale_hsize (h : Heap) (f : Float) : (h.rescale f).size = h.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  rfl

end Heap

namespace Solver

/-- The arrays of `t` are at least as large as those of `s`; the capacity is unchanged. -/
structure SzMono (t s : Solver) : Prop where
  size : t.size = s.size
  values : s.asg.values.size ≤ t.asg.values.size
  aLevel : s.asg.aLevel.size ≤ t.asg.aLevel.size
  aReason : s.asg.aReason.size ≤ t.asg.aReason.size
  aBits : s.asg.aBits.size ≤ t.asg.aBits.size
  watches : s.watches.size ≤ t.watches.size
  marks : s.marks.size ≤ t.marks.size
  flags : s.flags.size ≤ t.flags.size
  qprev : s.queue.prev.size ≤ t.queue.prev.size
  qnext : s.queue.next.size ≤ t.queue.next.size
  hpos : s.scores.pos.size ≤ t.scores.pos.size
  /-- the capacity of the scores heap -/
  hsize : t.scores.size = s.scores.size

theorem SzMono.refl (s : Solver) : SzMono s s :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl⟩

theorem SzMono.trans {a b c : Solver} (h1 : SzMono a b) (h2 : SzMono b c) : SzMono a c :=
  ⟨h1.size.trans h2.size, Nat.le_trans h2.values h1.values, Nat.le_trans h2.aLevel h1.aLevel,
    Nat.le_trans h2.aReason h1.aReason, Nat.le_trans h2.aBits h1.aBits, Nat.le_trans h2.watches h1.watches,
    Nat.le_trans h2.marks h1.marks, Nat.le_trans h2.flags h1.flags, Nat.le_trans h2.qprev h1.qprev,
    Nat.le_trans h2.qnext h1.qnext, Nat.le_trans h2.hpos h1.hpos, h1.hsize.trans h2.hsize⟩

/-- Same sizes from equal fields. -/
theorem SzMono.of_eq {t s : Solver} (h1 : t.size = s.size) (h2 : t.asg.values.size = s.asg.values.size)
    (h3 : t.asg.aLevel.size = s.asg.aLevel.size) (h4 : t.asg.aReason.size = s.asg.aReason.size)
    (h5 : t.asg.aBits.size = s.asg.aBits.size) (h6 : t.watches.size = s.watches.size)
    (h7 : t.marks.size = s.marks.size) (h8 : t.flags.size = s.flags.size)
    (h9 : t.queue.prev.size = s.queue.prev.size) (h10 : t.queue.next.size = s.queue.next.size)
    (h11 : t.scores.pos.size = s.scores.pos.size)
    (h12 : t.scores.size = s.scores.size := by first | rfl | assumption) : SzMono t s :=
  ⟨h1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, h12⟩

macro "sz_rfl" : tactic => `(tactic| exact SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

/-- `SzMono` between states whose sizes agree definitionally with those of `h`. -/
macro "sz_cast" h:term:max : term =>
  `(⟨($h).1, ($h).2, ($h).3, ($h).4, ($h).5, ($h).6, ($h).7, ($h).8, ($h).9, ($h).10, ($h).11, ($h).12⟩)

/-- Array capacities for `N` variables. -/
structure CapOK (N : Nat) (s : Solver) : Prop where
  small : N < 2 ^ 30
  size : N ≤ s.size.toNat
  values : 2 * N ≤ s.asg.values.size
  aLevel : N ≤ s.asg.aLevel.size
  aReason : N ≤ s.asg.aReason.size
  aBits : N ≤ s.asg.aBits.size
  watches : 2 * N ≤ s.watches.size
  marks : 2 * N ≤ s.marks.size
  flags : N ≤ s.flags.size
  qprev : N ≤ s.queue.prev.size
  qnext : N ≤ s.queue.next.size
  hpos : N ≤ s.scores.pos.size

theorem CapOK.mono {N : Nat} {s t : Solver} (h : CapOK N s) (m : SzMono t s) : CapOK N t :=
  ⟨h.small, by rw [m.size]; exact h.size, Nat.le_trans h.values m.values, Nat.le_trans h.aLevel m.aLevel,
    Nat.le_trans h.aReason m.aReason, Nat.le_trans h.aBits m.aBits, Nat.le_trans h.watches m.watches,
    Nat.le_trans h.marks m.marks, Nat.le_trans h.flags m.flags, Nat.le_trans h.qprev m.qprev,
    Nat.le_trans h.qnext m.qnext, Nat.le_trans h.hpos m.hpos⟩

/-- Room for `size` variables in arrays of the given sizes, with `vars ≤ size` and a heap of
  capacity at most `size`. -/
structure CapN (vars size values aLevel aReason aBits watches marks flags qprev qnext hpos heap : Nat) :
    Prop where
  vars : vars ≤ size
  values : 2 * size ≤ values
  aLevel : size ≤ aLevel
  aReason : size ≤ aReason
  aBits : size ≤ aBits
  watches : 2 * size ≤ watches
  marks : 2 * size ≤ marks
  flags : size ≤ flags
  qprev : size ≤ qprev
  qnext : size ≤ qnext
  hpos : size ≤ hpos
  heap : heap ≤ size

/-- The capacity of the per-variable arrays: room for `size` variables, with `vars ≤ size`.
  `kissat_enlarge_variables` reallocates only when `size` is exceeded, so the arrays must have
  `size` entries (`kissat_increase_size` allocates them, `kissat_decrease_size` shrinks to `vars`).
  The scores heap has capacity at most `size`, so that `kissat_resize_heap` in
  `kissat_increase_size` extends its position array to the new size.
  A definition over the sizes, so that it carries over to record updates by unfolding. -/
def CapS (s : Solver) : Prop :=
  CapN s.vars.toNat s.size.toNat s.asg.values.size s.asg.aLevel.size s.asg.aReason.size s.asg.aBits.size
    s.watches.size s.marks.size s.flags.size s.queue.prev.size s.queue.next.size s.scores.pos.size
    s.scores.size

theorem CapS.mono {s t : Solver} (h : CapS s) (m : SzMono t s) (hv : t.vars = s.vars) : CapS t := by
  unfold CapS at *
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have := m.values; have := m.aLevel; have := m.aReason; have := m.aBits; have := m.watches; have := m.marks
  have := m.flags; have := m.qprev; have := m.qnext; have := m.hpos
  rw [hv, m.size, m.hsize]
  exact ⟨h0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, h11⟩

theorem CapS.capOK {s : Solver} (h : CapS s) (hs : s.size.toNat < 2 ^ 30) : CapOK s.size.toNat s := by
  unfold CapS at h
  exact ⟨hs, Nat.le_refl _, h.values, h.aLevel, h.aReason, h.aBits, h.watches, h.marks, h.flags, h.qprev,
    h.qnext, h.hpos⟩

/-- Capacity for exactly `size` variables. -/
theorem CapOK.capS {N : Nat} {s : Solver} (h : CapOK N s) (hs : s.size.toNat = N) (hv : s.vars.toNat ≤ N)
    (hh : s.scores.size ≤ N) : CapS s := by
  unfold CapS; rw [hs]
  exact ⟨hv, h.values, h.aLevel, h.aReason, h.aBits, h.watches, h.marks, h.flags, h.qprev, h.qnext, h.hpos, hh⟩

theorem CapS.vars_le {s : Solver} (h : CapS s) : s.vars.toNat ≤ s.size.toNat := by
  unfold CapS at h; exact h.vars

theorem CapS.heap_le {s : Solver} (h : CapS s) : s.scores.size ≤ s.size.toNat := by
  unfold CapS at h; exact h.heap

theorem setVarFlag_sz (s : Solver) (idx : UInt32) (b : UInt32) (on : Bool) : SzMono (s.setVarFlag idx b on) s := by
  unfold setVarFlag; exact SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl (by simp) rfl rfl rfl

theorem asg_assign_sizes (a : Asg) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32) :
    (a.assign probing k bb x rr).values.size = a.values.size ∧ (a.assign probing k bb x rr).aLevel.size = a.aLevel.size ∧
    (a.assign probing k bb x rr).aReason.size = a.aReason.size ∧ (a.assign probing k bb x rr).aBits.size = a.aBits.size := by
  simp [Asg.assign]

theorem deactivate_sz (s : Solver) (idx : UInt32) : SzMono (s.deactivateVariable idx) s := by
  unfold deactivateVariable
  dsimp only
  have h1 := setVarFlag_sz s idx VarFlags.active false
  generalize s.setVarFlag idx VarFlags.active false = s1 at h1
  obtain ⟨d1, d2⟩ := dequeue_sizes s1.queue idx
  have h2 : SzMono { s1 with active := s1.active - 1, queue := s1.queue.dequeue idx } s1 :=
    SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl d1 d2 rfl
  refine SzMono.trans ?_ (h2.trans h1)
  split
  · exact SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Heap.pop_pos_size _ _) (Heap.pop_hsize _ _)
  · exact SzMono.refl _

theorem markFixed_sz (s : Solver) (lit : Lit) : SzMono (s.markFixedLiteral lit) s := by
  unfold markFixedLiteral
  dsimp only
  have h1 := (deactivate_sz (s.setVarFlag (IDX lit) VarFlags.fixed true) (IDX lit)).trans
    (setVarFlag_sz s (IDX lit) VarFlags.fixed true)
  generalize (s.setVarFlag (IDX lit) VarFlags.fixed true).deactivateVariable (IDX lit) = s1 at h1
  refine SzMono.trans (b := s1) ?_ h1
  sz_rfl

theorem assign_sz (s : Solver) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32) :
    SzMono (s.assign probing k bb x rr) s := by
  unfold assign
  dsimp only
  have h1 : SzMono (if k == 0 then s.markFixedLiteral x else s) s := by
    split
    · exact markFixed_sz s x
    · exact SzMono.refl _
  generalize (if k == 0 then s.markFixedLiteral x else s) = s1 at h1
  obtain ⟨a1, a2, a3, a4⟩ := asg_assign_sizes s1.asg probing k bb x rr
  refine SzMono.trans (b := s1) ?_ h1
  exact SzMono.of_eq rfl a1 a2 a3 a4 rfl rfl rfl rfl rfl rfl

theorem activateCore_sz (s : Solver) (idx : UInt32) : SzMono (s.activateCoreP idx) s := by
  have eQ : (s.activateCoreP idx).queue = s.queue.enqueueP idx (s.asg.values.get! (LIT idx).toNat != 0) := rfl
  obtain ⟨sc, eH⟩ : ∃ sc, (s.activateCoreP idx).scores =
      (if (s.stable && s.asg.values.get! (LIT idx).toNat == 0) = true then (s.scores.update idx sc).push idx
        else s.scores.update idx sc) := ⟨_, rfl⟩
  have eF : (s.activateCoreP idx).flags = (s.setVarFlag idx VarFlags.active true).flags := rfl
  obtain ⟨e1, e2⟩ := Queue.enqueueP_sizes s.queue idx (s.asg.values.get! (LIT idx).toNat != 0)
  have hP : (s.activateCoreP idx).scores.pos.size = s.scores.pos.size := by
    rw [eH]; split
    · rw [Heap.push_pos_size, Heap.update_pos_size]
    · rw [Heap.update_pos_size]
  have hS : (s.activateCoreP idx).scores.size = s.scores.size := by
    rw [eH]; split
    · rw [Heap.push_hsize, Heap.update_hsize]
    · rw [Heap.update_hsize]
  exact SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl (by rw [eF]; simp [setVarFlag]) (by rw [eQ, e1]) (by rw [eQ, e2]) hP hS

theorem markRemovedLiteral_sz (s : Solver) (lit : Lit) : SzMono (s.markRemovedLiteral lit) s := by
  unfold markRemovedLiteral
  dsimp only
  split
  · exact SzMono.refl _
  · split
    · refine SzMono.trans (b := s.setVarFlag (IDX lit) VarFlags.eliminate true) ?_ (setVarFlag_sz _ _ _ _)
      sz_rfl
    · exact SzMono.refl _

theorem markAddedLiteral_sz (s : Solver) (lit : Lit) : SzMono (s.markAddedLiteral lit) s := by
  have hb : ∀ (p : U32Vec × Counters) (i : Nat) (b : UInt32) (c : Nat), (markFlagBit p i b c).1.size = p.1.size := by
    intro p i b c; unfold markFlagBit; split <;> simp
  refine SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl
  show (markAddedFlags s.flags s.stats lit).1.size = _
  unfold markAddedFlags; dsimp only; rw [hb, hb]

theorem markRemovedLiterals_sz (s : Solver) (lits : Array Lit) : SzMono (s.markRemovedLiterals lits) s := by
  unfold markRemovedLiterals
  rw [← Array.foldl_toList]
  generalize lits.toList = L
  induction L generalizing s with
  | nil => exact SzMono.refl _
  | cons x xs ih => exact (ih _).trans (markRemovedLiteral_sz _ _)

theorem markClauseAsGarbage_sz (s : Solver) (r : Ref) : SzMono (s.markClauseAsGarbage r) s := by
  unfold markClauseAsGarbage decClause
  dsimp only
  have h1 : SzMono (if !s.arena.redundant r then s.markRemovedLiterals (s.arena.lits r) else s) s := by
    split
    · exact markRemovedLiterals_sz _ _
    · exact SzMono.refl _
  generalize (if !s.arena.redundant r then s.markRemovedLiterals (s.arena.lits r) else s) = s1 at h1
  refine SzMono.trans (b := s1) ?_ h1
  split
  · sz_rfl
  · split <;> sz_rfl

/-- `kissat_mark_eliminated_variable` keeps the array sizes. -/
theorem markElim_sz (s : Solver) (idx : UInt32) : SzMono (s.markEliminatedVariable idx) s :=
  sz_cast ((deactivate_sz _ idx).trans (setVarFlag_sz s idx VarFlags.eliminated true))

theorem activateLiteral_sz (s : Solver) (lit : Lit) : SzMono (s.activateLiteralP lit) s := by
  unfold activateLiteralP
  dsimp only
  split
  · exact SzMono.refl _
  · exact (markAddedLiteral_sz _ _).trans ((markRemovedLiteral_sz _ _).trans (activateCore_sz _ _))

end Solver
end LeanKissat
