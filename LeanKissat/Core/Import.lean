import LeanKissat.Core.Macros
import LeanKissat.Proofs.QueueList
import LeanKissat.Util.BitTac

/-
Variable management: `resize.c`, `phases.c` (resize part), `import.c`, `flags.c`,
and the inline helpers `kissat_mark_added_literal`, `kissat_mark_removed_literal`,
`kissat_export_literal`, `kissat_fixed` from `inline.h`.
-/
namespace LeanKissat
namespace Solver

/-- Grow a `ByteArray` with zeros to size `n`. -/
def growBytes (b : ByteArray) (n : Nat) : ByteArray :=
  if b.size < n then growBytes (b.push 0) n else b
termination_by n - b.size
decreasing_by simp [ByteArray.size_push]; omega

/-- Grow a `U32Vec` with `v` to size `n`. -/
def growU32 (a : U32Vec) (n : Nat) (v : UInt32 := 0) : U32Vec :=
  if a.size < n then growU32 (a.push v) n v else a
termination_by n - a.size
decreasing_by simp [U32Vec.size_push]; omega

/-- Port of `kissat_increase_size` (resize.c). Per-variable arrays are grown to
  `newSize` (C capacity); only `[0, vars)` is ever read. -/
def increaseSize (s : Solver) (newSize : UInt32) : Solver :=
  let oldSize := s.size
  if oldSize ≥ newSize then s else
  let n := newSize.toNat
  let a := s.asg
  let s := { s with asg := {} }
  let a := { a with
    aLevel := growU32 a.aLevel n
    aTrail := growU32 a.aTrail n
    aReason := growU32 a.aReason n
    aBits := growBytes a.aBits n
    values := growBytes a.values (2 * n)
    phaseSaved := growBytes a.phaseSaved n }
  { s with
    asg := a
    flags := growU32 s.flags n
    queue := s.queue.resizeLinks n
    marks := growBytes s.marks (2 * n)
    watches := s.watches ++ Array.replicate (2 * n - s.watches.size) WVec.empty
    scores := s.scores.resize n
    phaseBest := growBytes s.phaseBest n
    phaseTarget := growBytes s.phaseTarget n
    size := newSize }

/-- `while (new_size < new_vars) new_size *= 2`. -/
def doubleUntil (newVars n : Nat) (hn : 0 < n) : Nat :=
  if h : n < newVars then doubleUntil newVars (2 * n) (by omega) else n
termination_by newVars - n

/-- Port of `kissat_enlarge_variables` (resize.c). -/
def enlargeVariables (s : Solver) (newVars : UInt32) : Solver :=
  if s.vars ≥ newVars then s else
  let oldSize := s.size.toNat
  let s :=
    if oldSize < newVars.toNat then
      let newSize :=
        if oldSize == 0 then newVars.toNat
        else
          let start := if oldSize &&& (oldSize - 1) == 0 then 2 * oldSize else 2
          doubleUntil newVars.toNat (max start 1) (by omega)
      s.increaseSize (UInt32.ofNat newSize)
    else s
  { s with vars := newVars }

/-! ### Import / export -/

@[inline] def importBitsAt (s : Solver) (eidx : Nat) : UInt8 := s.importBits.get! eidx

/-- `adjust_imports_for_external_literal` (import.c). -/
def adjustImports (s : Solver) (eidx : Nat) : Solver :=
  if eidx < s.importLit.size then s else
  { s with
    importLit := growU32 s.importLit (eidx + 1)
    importBits := growBytes s.importBits (eidx + 1) }

/-- `adjust_exports_for_external_literal` (import.c). -/
def adjustExports (s : Solver) (eidx : Nat) (extension : Bool) : Solver :=
  let iidx := s.vars
  let s := s.enlargeVariables (iidx + 1)
  let ilit := 2 * iidx
  let bits := (if extension then ImportBits.extension else 0) ||| ImportBits.imported
  let s := { s with
    importBits := s.importBits.set! eidx bits
    importLit := s.importLit.set! eidx ilit }
  let s := if extension then INC! s variables_extension else INC! s variables_original
  let ex := growU32 s.exportMap (iidx.toNat + 1)
  { s with exportMap := ex.set! iidx.toNat (UInt32.ofNat eidx) }

/-- `import_literal` (import.c). `elit` is a non-zero external literal. -/
def importLiteralAux (s : Solver) (elit : Int) (extension : Bool) : Lit × Solver :=
  let eidx := elit.natAbs
  let s := s.adjustImports eidx
  if s.importBitsAt eidx &&& ImportBits.eliminated != 0 then (INVALID_LIT, s) else
  let s := if s.importBitsAt eidx &&& ImportBits.imported == 0 then
      s.adjustExports eidx extension else s
  let ilit := s.importLit.get! eidx
  let ilit := if elit < 0 then NOT ilit else ilit
  (ilit, s)

/-- Import all external variables `other .. eidx` in order (tumble = 0 path). -/
def importUpTo (s : Solver) (other eidx : Nat) (ilit : Lit) : Lit × Solver :=
  if _h : other ≤ eidx then
    let (ilit, s) := s.importLiteralAux other false
    importUpTo s (other + 1) eidx ilit
  else (ilit, s)
termination_by eidx + 1 - other

/-- Port of `kissat_import_literal` (import.c). -/
def importLiteral (s : Solver) (elit : Int) : Lit × Solver :=
  if s.options.tumble != 0 then s.importLiteralAux elit false else
  let eidx := elit.natAbs
  let other := s.importLit.size
  if eidx < other then s.importLiteralAux elit false else
  let (s, other) := if other == 0 then (s.adjustImports 0, 1) else (s, other)
  let (ilit, s) := importUpTo s other eidx 0
  ((if elit < 0 then NOT ilit else ilit), s)

/-- Port of `kissat_export_literal` (inline.h). Returns 0 if not exported. -/
@[inline] def exportLiteral (s : Solver) (ilit : Lit) : Int :=
  let e := s.exportMap.get! (IDX ilit).toNat
  if e == 0 then 0 else if NEGATED ilit then -(e.toNat : Int) else (e.toNat : Int)

/-- Port of `kissat_fixed` (inline.h). -/
@[inline] def fixedValue (s : Solver) (lit : Lit) : Value :=
  let v := s.value lit
  if v == 0 then 0 else if s.level' lit != 0 then 0 else v

/-! ### Flags (`flags.c`, `inline.h`) -/

/-- Port of `kissat_mark_removed_literal` (inline.h). -/
@[inline] def markRemovedLiteral (s : Solver) (lit : Lit) : Solver :=
  let idx := IDX lit
  let f := s.varFlags idx
  if f &&& VarFlags.fixed != 0 then s
  else if f &&& VarFlags.eliminate == 0 then
    let s := s.setVarFlag idx VarFlags.eliminate true
    INC! s variables_eliminate
  else s

/-- Set flag `bit` of variable `i`, counting the first time in `counter`. -/
@[inline] def markFlagBit (p : U32Vec × Counters) (i : Nat) (bit : UInt32) (counter : Nat) : U32Vec × Counters :=
  if p.1.get! i &&& bit == 0 then (p.1.set! i (p.1.get! i ||| bit), p.2.add counter 1) else p

/-- The flag and counter updates of `kissat_mark_added_literal` (inline.h). -/
def markAddedFlags (flags : U32Vec) (stats : Counters) (lit : Lit) : U32Vec × Counters :=
  let i := (IDX lit).toNat
  let bit : UInt32 := ((1 : UInt32) <<< (if NEGATED lit then (1 : UInt32) else 0)) <<< VarFlags.factorShift
  markFlagBit (markFlagBit (flags, stats) i VarFlags.subsume Counters.idx_variables_subsume) i bit
    Counters.idx_literals_factor

/-- Port of `kissat_mark_added_literal` (inline.h). -/
@[inline] def markAddedLiteral (s : Solver) (lit : Lit) : Solver :=
  let (flags, stats) := markAddedFlags s.flags s.stats lit
  { s with flags := flags, stats := stats }

def markRemovedLiterals (s : Solver) (lits : Array Lit) : Solver :=
  lits.foldl markRemovedLiteral s

def markAddedLiterals (s : Solver) (lits : Array Lit) : Solver :=
  lits.foldl markAddedLiteral s

/-! ### Activation

`kissat_enqueue` links the activated variable at the end of the decision queue. C relies on the
queue being a list of the active variables (`Queue.QL`): otherwise the walk of the stamp
reassignment (`kissat_reassign_queue_stamps`) need not end. Activation takes this fact
(`ActPre`, erased at runtime) and keeps it (`activateLiteral_pre`). -/

/-- The decision queue links exactly the active variables, which are below `vars`. -/
abbrev QueueOK (s : Solver) : Prop :=
  Queue.QL (fun v => (s.flags.get! v &&& VarFlags.active) != 0) s.vars.toNat s.queue ∧
  ∀ v, ((s.flags.get! v &&& VarFlags.active) != 0) = true → v < s.vars.toNat

/-- The precondition of `activate_literal` (flags.c). -/
abbrev ActPre (s : Solver) : Prop := QueueOK s ∧ s.vars.toNat < 2 ^ 31 ∧ s.vars.toNat ≤ s.flags.size

theorem ActPre.enqueuePre {s : Solver} (h : ActPre s) {idx : UInt32} (hi : idx.toNat < s.vars.toNat)
    (ha : ¬ s.isActive idx = true) : Queue.EnqueuePre (s.queue.detach idx) idx :=
  h.1.1.enqueuePre (by have := h.2.1; omega) hi (by simpa [isActive, varFlags] using ha)

/-- The flag, counter, queue and heap updates of `activate_literal` (flags.c). -/
def activateCore (s : Solver) (idx : UInt32) (h : Queue.EnqueuePre (s.queue.detach idx) idx) : Solver :=
  let s0 := s
  let s := s.setVarFlag idx VarFlags.active true
  let s := { s with active := s.active + 1 }
  let s := INC! s variables_activated
  -- `kissat_enqueue`: the steps before change neither the queue nor the values
  let s := { s with queue := s0.queue.enqueue idx (s0.value (LIT idx) != 0) h }
  let score : Float := 1.0 - 1.0 / s.stats.variables_activated.toFloat
  let s := { s with scores := s.scores.update idx score }
  let s := { s with scores := if s.stable && s.value (LIT idx) == 0 then s.scores.push idx else s.scores }
  { s with asg := { s.asg with unassigned := s.asg.unassigned + 1 } }

/-- Port of `activate_literal` (flags.c). -/
def activateLiteral (s : Solver) (lit : Lit) (h : ActPre s) (hl : (IDX lit).toNat < s.vars.toNat) :
    Solver :=
  let idx := IDX lit
  if ha : s.isActive idx then s else
  ((s.activateCore idx (h.enqueuePre hl ha)).markRemovedLiteral (STRIP lit)).markAddedLiteral (STRIP lit)

/-! #### Activation keeps `ActPre` -/

theorem IDX_STRIP (lit : Lit) : IDX (STRIP lit) = IDX lit := by
  unfold IDX STRIP; bv_k

theorem IDX_LIT_ofNat (i : Nat) (h : i < 2 ^ 31) : (IDX (LIT (UInt32.ofNat i))).toNat = i := by
  unfold IDX LIT
  rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft]
  simp only [UInt32.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h1 : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
  simp [h1]; omega

theorem or_active (w b : UInt32) (h : (w &&& VarFlags.active != 0) = true) :
    ((w ||| b) &&& VarFlags.active != 0) = true := by
  simp only [bne_iff_ne, ne_eq] at *; intro e; apply h; revert e; unfold VarFlags.active; bv_k

theorem markFlagBit_get (p : U32Vec × Counters) (i : Nat) (bit : UInt32) (c : Nat) (j : Nat) :
    ((markFlagBit p i bit c).1.get! j = p.1.get! j ∨ j = i) ∧
    ((p.1.get! i &&& VarFlags.active != 0) = true → ((markFlagBit p i bit c).1.get! i &&& VarFlags.active != 0) = true) := by
  unfold markFlagBit
  split
  · constructor
    · by_cases hj : j = i
      · exact Or.inr hj
      · left; exact U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hj)
    · intro h; dsimp only; rw [U32Vec.get!_set!]; split
      · exact or_active _ _ h
      · exact h
  · exact ⟨Or.inl rfl, id⟩

theorem markFlagBit_size (p : U32Vec × Counters) (i : Nat) (bit : UInt32) (c : Nat) :
    (markFlagBit p i bit c).1.size = p.1.size := by
  unfold markFlagBit; split
  · exact U32Vec.size_set! _ _ _
  · rfl

theorem markAddedFlags_get (flags : U32Vec) (stats : Counters) (lit : Lit) (j : Nat) :
    ((markAddedFlags flags stats lit).1.get! j = flags.get! j ∨ j = (IDX lit).toNat) ∧
    ((flags.get! (IDX lit).toNat &&& VarFlags.active != 0) = true →
      ((markAddedFlags flags stats lit).1.get! (IDX lit).toNat &&& VarFlags.active != 0) = true) := by
  unfold markAddedFlags
  dsimp only
  obtain ⟨a1, a2⟩ := markFlagBit_get (flags, stats) (IDX lit).toNat VarFlags.subsume Counters.idx_variables_subsume j
  generalize markFlagBit (flags, stats) (IDX lit).toNat VarFlags.subsume Counters.idx_variables_subsume = p at a1 a2
  obtain ⟨b1, b2⟩ := markFlagBit_get p (IDX lit).toNat
    ((1 : UInt32) <<< (if NEGATED lit then (1 : UInt32) else 0) <<< VarFlags.factorShift) Counters.idx_literals_factor j
  refine ⟨?_, fun h => b2 (a2 h)⟩
  rcases b1 with e | e
  · rw [e]; exact a1
  · exact Or.inr e

theorem markAddedFlags_size (flags : U32Vec) (stats : Counters) (lit : Lit) :
    (markAddedFlags flags stats lit).1.size = flags.size := by
  unfold markAddedFlags; dsimp only; rw [markFlagBit_size, markFlagBit_size]

/-- The facts of a flag update used for `ActPre`. -/
def ActFrame (t s : Solver) (idx : UInt32) : Prop :=
  t.flags.size = s.flags.size ∧ (∀ j, j ≠ idx.toNat → t.flags.get! j = s.flags.get! j) ∧
    (s.isActive idx = true → t.isActive idx = true) ∧ t.queue = s.queue ∧ t.vars = s.vars

theorem markRemovedLiteral_step (s : Solver) (lit : Lit) : ActFrame (s.markRemovedLiteral lit) s (IDX lit) := by
  unfold markRemovedLiteral
  dsimp only
  split
  · exact ⟨rfl, fun _ _ => rfl, id, rfl, rfl⟩
  split
  · refine ⟨U32Vec.size_set! _ _ _, fun j hj => ?_, fun h => ?_, rfl, rfl⟩
    · simp only [setVarFlag]; rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hj)]
    · simp only [isActive, varFlags, setVarFlag] at h ⊢
      rw [U32Vec.get!_set!]; split
      · simp only [ite_true]; exact or_active _ _ h
      · exact h
  · exact ⟨rfl, fun _ _ => rfl, id, rfl, rfl⟩

theorem markAddedLiteral_step (s : Solver) (lit : Lit) : ActFrame (s.markAddedLiteral lit) s (IDX lit) := by
  have hf : (s.markAddedLiteral lit).flags = (markAddedFlags s.flags s.stats lit).1 := rfl
  refine ⟨by rw [hf]; exact markAddedFlags_size _ _ _, fun j hj => ?_, fun h => ?_, rfl, rfl⟩
  · rw [hf]; rcases (markAddedFlags_get s.flags s.stats lit j).1 with e | e
    · exact e
    · exact absurd e hj
  · unfold isActive varFlags at *; rw [hf]; exact (markAddedFlags_get s.flags s.stats lit 0).2 h

theorem activateCore_step (s : Solver) (idx : UInt32) (h : Queue.EnqueuePre (s.queue.detach idx) idx)
    (hfs : idx.toNat < s.flags.size) :
    (s.activateCore idx h).flags.size = s.flags.size ∧ (s.activateCore idx h).isActive idx = true ∧
    (∀ j, j ≠ idx.toNat → (s.activateCore idx h).flags.get! j = s.flags.get! j) ∧
    (s.activateCore idx h).queue = s.queue.enqueue idx (s.value (LIT idx) != 0) h ∧
    (s.activateCore idx h).vars = s.vars := by
  have hf : (s.activateCore idx h).flags = (s.setVarFlag idx VarFlags.active true).flags := rfl
  refine ⟨by rw [hf]; exact U32Vec.size_set! _ _ _, ?_, fun j hj => ?_, rfl, rfl⟩
  · unfold isActive varFlags; rw [hf]; simp only [setVarFlag, varFlags, ite_true]
    rw [U32Vec.get!_set!]; split
    · simp only [bne_iff_ne, ne_eq]; unfold VarFlags.active; generalize s.flags.get! idx.toNat = w; bv_k
    · rename_i hn; exfalso; apply hn; exact ⟨rfl, hfs⟩
  · rw [hf]; simp only [setVarFlag]; exact U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hj)

theorem ActFrame.trans {u t s : Solver} {idx : UInt32} (h1 : ActFrame u t idx) (h2 : ActFrame t s idx) :
    ActFrame u s idx :=
  ⟨h1.1.trans h2.1, fun j hj => (h1.2.1 j hj).trans (h2.2.1 j hj), fun h => h1.2.2.1 (h2.2.2.1 h),
    h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

/-- Activation keeps `ActPre` and the number of variables. -/
theorem activateLiteral_pre (s : Solver) (lit : Lit) (h : ActPre s) (hl : (IDX lit).toNat < s.vars.toNat) :
    ActPre (s.activateLiteral lit h hl) ∧ (s.activateLiteral lit h hl).vars = s.vars := by
  unfold activateLiteral
  dsimp only
  split
  · exact ⟨h, rfl⟩
  rename_i ha
  have hfs : (IDX lit).toNat < s.flags.size := by have := h.2.2; omega
  obtain ⟨c1, c2, c3, c4, c5⟩ := activateCore_step s (IDX lit) (h.enqueuePre hl ha) hfs
  have hr := markRemovedLiteral_step (s.activateCore (IDX lit) (h.enqueuePre hl ha)) (STRIP lit)
  have hm := markAddedLiteral_step ((s.activateCore (IDX lit) (h.enqueuePre hl ha)).markRemovedLiteral (STRIP lit))
    (STRIP lit)
  rw [IDX_STRIP] at hr hm
  generalize s.activateCore (IDX lit) (h.enqueuePre hl ha) = t at c1 c2 c3 c4 c5 hr hm ⊢
  generalize t.markRemovedLiteral (STRIP lit) = u at hr hm ⊢
  generalize u.markAddedLiteral (STRIP lit) = w at hm ⊢
  obtain ⟨w1, w2, w3, w4, w5⟩ := hm.trans hr
  have hwi : ((w.flags.get! (IDX lit).toNat &&& VarFlags.active) != 0) = true := w3 c2
  have hsi : ((s.flags.get! (IDX lit).toNat &&& VarFlags.active) != 0) = false := by
    simpa [isActive, varFlags] using ha
  have hA : ∀ j, j ≠ (IDX lit).toNat →
      ((w.flags.get! j &&& VarFlags.active) != 0) = ((s.flags.get! j &&& VarFlags.active) != 0) :=
    fun j hj => by rw [w2 j hj, c3 j hj]
  have hv : w.vars = s.vars := w5.trans c5
  refine ⟨⟨⟨?_, fun v hv' => ?_⟩, by rw [hv]; exact h.2.1, by rw [w1, c1, hv]; exact h.2.2⟩, hv⟩
  · rw [w4, c4, hv]
    exact h.1.1.enqueue (by have := h.2.1; omega) hl hsi hwi hA _ _
  · rw [hv]
    by_cases e : v = (IDX lit).toNat
    · rw [e]; exact hl
    · rw [hA v e] at hv'; exact h.1.2 v hv'

/-- Loop of `activate_literals` (flags.c) from position `i`. -/
def activateLits (s : Solver) (lits : Array Lit) (i : Nat) (h : ActPre s)
    (hl : ∀ x ∈ lits, (IDX x).toNat < s.vars.toNat) : Solver :=
  if hi : i < lits.size then
    activateLits (s.activateLiteral lits[i] h (hl _ (Array.getElem_mem hi))) lits (i + 1)
      (activateLiteral_pre s lits[i] h (hl _ (Array.getElem_mem hi))).1
      (fun x hx => by rw [(activateLiteral_pre s lits[i] h (hl _ (Array.getElem_mem hi))).2]; exact hl x hx)
  else s
termination_by lits.size - i

/-- Port of `activate_literals` (flags.c). -/
def activateLiterals (s : Solver) (lits : Array Lit) (h : ActPre s)
    (hl : ∀ x ∈ lits, (IDX x).toNat < s.vars.toNat) : Solver :=
  s.activateLits lits 0 h hl

/-- Port of `deactivate_variable` (flags.c). -/
def deactivateVariable (s : Solver) (idx : UInt32) : Solver :=
  let s := s.setVarFlag idx VarFlags.active false
  let s := { s with active := s.active - 1, queue := s.queue.dequeue idx }
  if s.scores.contains idx then { s with scores := s.scores.pop idx } else s

/-- Encode an external literal as the `int` bit pattern stored in `int` stacks. -/
@[inline] def intToU32 (i : Int) : UInt32 := (Int32.ofInt i).toUInt32
@[inline] def u32ToInt (u : UInt32) : Int := u.toInt32.toInt

/-- Port of `kissat_mark_fixed_literal` (flags.c). -/
@[noinline] def markFixedLiteral (s : Solver) (lit : Lit) : Solver :=
  let idx := IDX lit
  let s := s.setVarFlag idx VarFlags.fixed true
  let s := s.deactivateVariable idx
  let s := INC! s units
  let elit := s.exportLiteral lit
  { s with units := s.units.push (intToU32 elit) }

/-- Port of `kissat_mark_eliminated_variable` (flags.c). -/
def markEliminatedVariable (s : Solver) (idx : UInt32) : Solver :=
  let lit := LIT idx
  let s := s.setVarFlag idx VarFlags.eliminated true
  let s := s.deactivateVariable idx
  let elit := s.exportLiteral lit
  let eidx := elit.natAbs
  let pos := s.eliminated.size
  { s with
    importLit := s.importLit.set! eidx (UInt32.ofNat pos)
    importBits := s.importBits.set! eidx (s.importBitsAt eidx ||| ImportBits.eliminated)
    eliminated := s.eliminated.push 0
    asg := { s.asg with unassigned := s.asg.unassigned - 1 } }

/-- The precondition of `kissat_fresh_literal`: activation of the imported literal. -/
abbrev FreshPre (s : Solver) : Prop :=
  s.importLit.size < EXTERNAL_MAX_VAR →
    ActPre (s.importLiteralAux s.importLit.size true).2 ∧
    (IDX (s.importLiteralAux s.importLit.size true).1).toNat < (s.importLiteralAux s.importLit.size true).2.vars.toNat

/-- Port of `kissat_fresh_literal` (import.c). `INVALID_LIT` if no external
  variable is left. -/
def freshLiteral (s : Solver) (h : FreshPre s) : Lit × Solver :=
  let imported := s.importLit.size
  if hi : imported ≥ EXTERNAL_MAX_VAR then (INVALID_LIT, s) else
  let r := s.importLiteralAux imported true
  -- `INC (fresh)` is a STATISTIC (ignored in the default build)
  (r.1, r.2.activateLiteral r.1 (h (by omega)).1 (h (by omega)).2)

/-- The import loop of `kissat_reserve` (internal.c). -/
def reserveImport (s : Solver) (idx n : Nat) : Solver :=
  if idx ≤ n then reserveImport (s.importLiteral idx).2 (idx + 1) n else s
termination_by n + 1 - idx

/-- The activation loop of `kissat_reserve` (internal.c). -/
def reserveActivate (s : Solver) (idx n : Nat) (h : ActPre s) (hn : n ≤ s.vars.toNat) : Solver :=
  if hi : idx < n then
    reserveActivate (s.activateLiteral (LIT (UInt32.ofNat idx)) h
        (by rw [IDX_LIT_ofNat idx (by have := h.2.1; omega)]; omega)) (idx + 1) n
      (activateLiteral_pre s _ h (by rw [IDX_LIT_ofNat idx (by have := h.2.1; omega)]; omega)).1
      (by rw [(activateLiteral_pre s _ h (by rw [IDX_LIT_ofNat idx (by have := h.2.1; omega)]; omega)).2]; exact hn)
  else s
termination_by n - idx

/-- The precondition of `kissat_reserve`: the activation loop starts from `ActPre`. -/
abbrev ReservePre (s : Solver) (maxVar : Nat) : Prop :=
  ¬ maxVar > EXTERNAL_MAX_VAR → (s.increaseSize (UInt32.ofNat maxVar)).options.tumble = 0 →
    ActPre ((s.increaseSize (UInt32.ofNat maxVar)).reserveImport 1 maxVar) ∧
    maxVar ≤ ((s.increaseSize (UInt32.ofNat maxVar)).reserveImport 1 maxVar).vars.toNat

/-- Port of `kissat_reserve` (internal.c); `max_var` is not negative (`Nat`). -/
def reserve (s : Solver) (maxVar : Nat) (h : ReservePre s maxVar) : Solver :=
  -- `kissat_require (max_var <= EXTERNAL_MAX_VAR)` aborts in C (`kissat_fatal`)
  if hm : maxVar > EXTERNAL_MAX_VAR then { s with outOfResources := true } else
  if ht : (s.increaseSize (UInt32.ofNat maxVar)).options.tumble == 0 then
    ((s.increaseSize (UInt32.ofNat maxVar)).reserveImport 1 maxVar).reserveActivate 0 maxVar
      (h hm (by simpa using ht)).1 (h hm (by simpa using ht)).2
  else s.increaseSize (UInt32.ofNat maxVar)

end Solver
end LeanKissat
