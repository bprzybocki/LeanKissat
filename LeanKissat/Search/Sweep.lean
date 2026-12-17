import LeanKissat.Search.SweepBase
import LeanKissat.Proofs.SweepPart
import LeanKissat.Proofs.SweepDense

/-!
SAT sweeping (`sweep.c`): the loops of `sweep_variable`, the scheduling and `kissat_sweep`. The
sweeper and the steps of `sweep_variable` are in `SweepBase.lean`.

The main loop of `kissat_sweep` sweeps the scheduled variables until the schedule is empty, the
solver is inconsistent or terminated, or the ticks limit is reached. Its invariant (erased) comes
with the hooks `SweepHooks`, which also give the certificate of the dense propagation after every
variable (`kissat_dense_propagate`), of `kissat_resume_sparse_mode` and of the final
`kissat_probing_propagate`.
-/

namespace LeanKissat
namespace Solver

open Sweep

/-! ### The environment loop -/

theorem mem_swapIfInBounds {xs : Array UInt32} {i j : Nat} {x : UInt32}
    (h : x ∈ (xs.swapIfInBounds i j).toList) : x ∈ xs.toList := by
  rw [Array.swapIfInBounds_def] at h
  split at h
  · split at h
    · exact Array.mem_toList_iff.mpr ((Array.swap_perm _ _).mem_iff.mp (Array.mem_toList_iff.mp h))
    · exact h
  · exact h

theorem nodup_swapIfInBounds {xs : Array UInt32} {i j : Nat} (h : xs.toList.Nodup) :
    (xs.swapIfInBounds i j).toList.Nodup := by
  rw [Array.swapIfInBounds_def]
  split
  · split
    · exact ((Array.swap_perm _ _).toList.nodup_iff).mpr h
    · exact h
  · exact h

theorem EnvLe.partition {V : Nat} {e e' : EnvSt V} (h : EnvLe e e') : e'.sw.partition = e.sw.partition :=
  h.2.2.2.2.1

theorem EnvLe.limTicks {V : Nat} {e e' : EnvSt V} (h : EnvLe e e') : e'.sw.limTicks = e.sw.limTicks :=
  h.2.2.2.2.2.1

theorem EnvLe.lfr {V : Nat} {e e' : EnvSt V} (h : EnvLe e e') : Kitten.LFr e.k.1 e'.k.1 :=
  h.2.2.2.2.2.2.2

/-- The swap of `sweeprand` in the environment loop of `sweep_variable` (sweep.c): with
  `choices = next - expand` candidates left at the current depth, a random one goes to position
  `expand` (`kissat_pick_random (&solver->random, 0, choices)`). -/
def envRandomSwap {V : Nat} (expand : Nat) (choices : UInt32) (e : EnvSt V) : {e' : EnvSt V // EnvLe e e'} :=
  if e.s.options.sweeprand != 0 && choices > 1 then
    let r := Generator.pickRandom e.s.random 0 choices
    let e1 : EnvSt V := { e with
      s := { e.s with random := r.2 }
      env := e.env.frame rfl rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      vars := e.vars }
    if r.1 != 0 then
      ⟨{ e1 with
          sw := { e1.sw with vars := e1.sw.vars.swapIfInBounds expand (expand + r.1.toNat) }
          vlt := fun x hx => e1.vlt x (mem_swapIfInBounds hx)
          nodup := nodup_swapIfInBounds e1.nodup
          dep := fun x hx => e1.dep x (mem_swapIfInBounds hx) },
        ⟨by simp [e1], rfl, rfl, rfl, rfl, rfl, rfl, Kitten.LFr.refl _⟩⟩
    else ⟨e1, ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, Kitten.LFr.refl _⟩⟩
  else ⟨e, EnvLe.refl e⟩

/-- The environment loop of `sweep_variable` (sweep.c) from position `expand`, with the end
  `next` of the variables of the current depth `depth`. It stops at the clause limit, the depth
  limit, the variable limit, or when all clauses are copied. -/
def envLoop {V : Nat} (expand next : Nat) (depth : UInt32) (hd : depth.toNat < 2 ^ 31) (e : EnvSt V)
    (h : expand ≤ next ∧ next ≤ e.sw.vars.size) : {e' : EnvSt V // EnvLe e e'} :=
  if e.sw.encoded ≥ e.sw.limClauses then ⟨e, EnvLe.refl e⟩ else
  -- `if (expand == next)`: the next depth
  if hx : expand = next ∧ depth ≥ e.sw.limDepth then ⟨e, EnvLe.refl e⟩ else
  if hy : expand = next ∧ expand = e.sw.vars.size then ⟨e, EnvLe.refl e⟩ else
  let next' := if expand = next then e.sw.vars.size else next
  let depth' := if expand = next then depth + 1 else depth
  -- the depth stays below the depth limit, below `2 ^ 31` (C asserts `depth < UINT_MAX` in
  -- `add_literal_to_environment`)
  have hd' : depth'.toNat < 2 ^ 31 := by
    by_cases he : expand = next
    · have hlt : depth < e.sw.limDepth := UInt32.not_le.mp (fun h' => hx ⟨he, h'⟩)
      have h1 := UInt32.lt_iff_toNat_lt.mp hlt
      have h2 := e.dlim
      simp only [depth', he, ite_true]
      rw [UInt32.toNat_add, UInt32.toNat_one]; omega
    · simp only [depth', he, ite_false]; exact hd
  let choices : UInt32 := UInt32.ofNat (next' - expand)
  let r := envRandomSwap expand choices e
  have hlt : expand < r.1.sw.vars.size := by
    have := r.2.1
    by_cases he : expand = next
    · have : expand ≠ e.sw.vars.size := fun h' => hy ⟨he, h'⟩
      omega
    · omega
  let idx := r.1.sw.vars[expand]!
  have hi : idx.toNat < V := r.1.vlt idx (by
    show r.1.sw.vars[expand]! ∈ _
    rw [getElem!_pos r.1.sw.vars expand hlt]; exact Array.getElem_mem_toList hlt)
  let r2 := envVariable depth' hd' idx hi r.1
  have hle : EnvLe e r2.1.2 := EnvLe.trans r.2 r2.2
  if r2.1.1 then ⟨r2.1.2, hle⟩ else
  let r3 := envLoop (expand + 1) next' depth' hd' r2.1.2 (by
    have h1 := r.2.1; have h2 := r2.2.1
    by_cases he : expand = next
    · have : expand ≠ e.sw.vars.size := fun h' => hy ⟨he, h'⟩
      simp only [next', he, ite_true]
      omega
    · simp only [next', he, ite_false]
      omega)
  ⟨r3.1, hle.trans r3.2⟩
termination_by (e.sw.limDepth.toNat - depth.toNat, next - expand)
decreasing_by
  have hd : r2.1.2.sw.limDepth = e.sw.limDepth := (EnvLe.trans r.2 r2.2).limDepth
  rw [hd]
  by_cases he : expand = next
  · have hlt : depth < e.sw.limDepth := UInt32.not_le.mp (fun h' => hx ⟨he, h'⟩)
    have h1 := UInt32.lt_iff_toNat_lt.mp hlt
    have e1 : (depth + 1).toNat = depth.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one]; have := e.sw.limDepth.toNat_lt; omega
    apply Prod.Lex.left
    rw [dite_eq_left he, e1]
    omega
  · rw [dite_eq_right he, dite_eq_right he]
    apply Prod.Lex.right
    omega

/-! ### The backbone candidates are literals of variables below `2 ^ 30` -/

/-- The backbone candidates are below `2 ^ 31`. -/
def BbLt (bb : Array Lit) : Prop := ∀ l ∈ bb.toList, l.toNat < 2 ^ 31

theorem bbLt_set {bb : Array Lit} (h : BbLt bb) (i : Nat) {v : Lit} (hv : v.toNat < 2 ^ 31) :
    BbLt (bb.set! i v) := by
  intro l hl
  change l ∈ (bb.setIfInBounds i v).toList at hl
  rw [Array.toList_setIfInBounds] at hl
  rcases List.mem_or_eq_of_mem_set hl with h1 | h1
  · exact h l h1
  · rw [h1]; exact hv

theorem bbLt_shrink {bb : Array Lit} (h : BbLt bb) (n : Nat) : BbLt (bb.shrink n) := by
  intro l hl
  rw [Array.toList_shrink] at hl
  exact h l (List.mem_of_mem_take hl)

theorem bbLt_pop {bb : Array Lit} (h : BbLt bb) : BbLt bb.pop := by
  intro l hl
  rw [Array.toList_pop] at hl
  exact h l (List.dropLast_subset _ hl)

theorem bbLt_filter {bb : Array Lit} (h : BbLt bb) (p : Lit → Bool) : BbLt (bb.filter p) := by
  intro l hl
  exact h l (Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hl)).1)

theorem bbLt_get {bb : Array Lit} (h : BbLt bb) {p : Nat} (hp : p < bb.size) :
    bb[p]!.toNat < 2 ^ 31 := by
  rw [getElem!_pos bb p hp]; exact h _ (Array.getElem_mem_toList hp)

theorem extLitOK_NOT {l : Lit} (h : l.toNat < 2 ^ 31) : Kitten.ExtLitOK (NOT l) := by
  unfold Kitten.ExtLitOK NOT
  rw [Kitten.toNat_xor_one, Kitten.xor_one]
  split <;> omega

theorem flipBackboneRound_bb : ∀ (n : Nat) (bb : Array Lit) (p q flipped : Nat) (k : SKit)
    (hs : k.1.status = 10), bb.size - p = n → BbLt bb →
    BbLt (flipBackboneRound bb p q flipped k hs).1 ∧
      (flipBackboneRound bb p q flipped k hs).1.size = bb.size := by
  intro n
  induction n with
  | zero =>
    intro bb p q flipped k hs hn h
    rw [flipBackboneRound, ite_eq_right (by omega)]
    exact ⟨h, rfl⟩
  | succ n ih =>
    intro bb p q flipped k hs hn h
    rw [flipBackboneRound, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih bb (p + 1) q _ _ _ (by omega) h
    · rw [show bb.size = (bb.set! q bb[p]!).size by simp]
      exact ih _ (p + 1) (q + 1) _ _ _ (by simp; omega) (bbLt_set h q (bbLt_get h (by omega)))

theorem flipBackboneRounds_bb (s : Solver) (maxRounds : Nat) : ∀ (n round : Nat) (sw : Sweeper)
    (k : SKit) (hs : k.1.status = 10), maxRounds - round = n → BbLt sw.backbone →
    BbLt (flipBackboneRounds s maxRounds round sw k hs).1.backbone ∧
      (flipBackboneRounds s maxRounds round sw k hs).1.backbone.size ≤ sw.backbone.size := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro round sw k hs hn hb
  rw [flipBackboneRounds]
  obtain ⟨h1, h2⟩ := flipBackboneRound_bb _ sw.backbone 0 0 0 k hs rfl hb
  generalize flipBackboneRound sw.backbone 0 0 0 k hs = R at h1 h2 ⊢
  obtain ⟨bb, q, flipped, k'⟩ := R
  dsimp only at h1 h2 ⊢
  have hsz : (bb.shrink q).size ≤ sw.backbone.size := by
    rw [Array.size_shrink]; omega
  have hb' : BbLt (bb.shrink q) := bbLt_shrink h1 q
  split
  · exact ⟨hb', hsz⟩
  split
  · exact ⟨hb', hsz⟩
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have := ih (maxRounds - (round + 1)) (by omega) (round + 1) { sw with backbone := bb.shrink q }
      k'.1 k'.2 rfl hb'
    exact ⟨this.1, Nat.le_trans this.2 hsz⟩
  · exact ⟨hb', hsz⟩

theorem flipBackboneLiterals_bb (s : Solver) (sw : Sweeper) (k : SKit) (hb : BbLt sw.backbone) :
    BbLt (flipBackboneLiterals s sw k).1.backbone ∧
      (flipBackboneLiterals s sw k).1.backbone.size ≤ sw.backbone.size := by
  unfold flipBackboneLiterals
  dsimp only
  split
  · exact ⟨hb, Nat.le_refl _⟩
  split
  · exact flipBackboneRounds_bb s _ _ 0 sw k _ rfl hb
  · exact ⟨hb, Nat.le_refl _⟩

theorem setCore_backbone (sw : Sweeper) (i : Nat) (c : Array Lit) :
    (sw.setCore i c).backbone = sw.backbone := by
  unfold Sweeper.setCore; split <;> rfl

theorem saveAddClearCore_bb (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) :
    (saveAddClearCore s sw k hs).2.1.backbone = sw.backbone := by
  unfold saveAddClearCore saveCore addCore clearCore
  dsimp only
  repeat' split
  all_goals simp only [setCore_backbone]

theorem sweepRefine_bb (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10)
    (hb : BbLt sw.backbone) :
    BbLt (sweepRefine s sw k hs).backbone ∧ (sweepRefine s sw k hs).backbone.size ≤ sw.backbone.size := by
  have hp : ∀ sw' : Sweeper, (sweepRefinePartition s sw' k hs).backbone = sw'.backbone := by
    intro sw'; unfold sweepRefinePartition; rfl
  unfold sweepRefine
  dsimp only
  split
  · split
    · exact ⟨hb, Nat.le_refl _⟩
    · rw [hp]; exact ⟨hb, Nat.le_refl _⟩
  · have h1 : BbLt (sweepRefineBackbone s sw k hs).backbone := bbLt_filter hb _
    have h2 : (sweepRefineBackbone s sw k hs).backbone.size ≤ sw.backbone.size := Array.size_filter_le
    split
    · exact ⟨h1, h2⟩
    · rw [hp]; exact ⟨h1, h2⟩

theorem sweepBackboneCandidate_bb (s : Solver) (sw : Sweeper) (k : SKit) (lit : Lit)
    (hl : Kitten.ExtLitOK (NOT lit)) (hb : BbLt sw.backbone) :
    BbLt (sweepBackboneCandidate s sw k lit hl).2.2.1.backbone ∧
      (sweepBackboneCandidate s sw k lit hl).2.2.1.backbone.size ≤ sw.backbone.size := by
  unfold sweepBackboneCandidate sweepBackboneFlipped sweepBackboneSolved
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨hb, Nat.le_refl _⟩
    | exact sweepRefine_bb _ _ _ _ hb
    | (rw [saveAddClearCore_bb]; exact ⟨hb, Nat.le_refl _⟩)

theorem back!_lt {bb : Array Lit} (h : BbLt bb) (hne : bb.isEmpty = false) : bb.back!.toNat < 2 ^ 31 := by
  have hs : 0 < bb.size := by
    cases hb : bb.size with
    | zero => simp [Array.isEmpty, hb] at hne
    | succ n => omega
  unfold Array.back!
  exact bbLt_get h (by omega)

theorem bbLt_push {bb : Array Lit} (h : BbLt bb) {v : Lit} (hv : v.toNat < 2 ^ 31) : BbLt (bb.push v) := by
  intro l hl
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hl
  rcases hl with h1 | h1
  · exact h l h1
  · rw [h1]; exact hv

theorem LIT_lt (idx : UInt32) (h : idx.toNat < 2 ^ 30) :
    (LIT idx).toNat < 2 ^ 31 ∧ (NOT (LIT idx)).toNat < 2 ^ 31 := by
  have e := sw_LIT_toNat idx (by omega)
  refine ⟨by omega, ?_⟩
  unfold NOT
  rw [Kitten.toNat_xor_one, Kitten.xor_one, e]
  split <;> omega

theorem addLit_backbone (sw : Sweeper) (d : UInt32) (l : Lit) :
    (addLiteralToEnvironment sw d l).backbone = sw.backbone := by
  unfold addLiteralToEnvironment; dsimp only; split
  · rfl
  · split <;> rfl

theorem initBackboneAndPartition_bb (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10)
    (hb : BbLt sw.backbone) (hv : ∀ x ∈ sw.vars.toList, x.toNat < 2 ^ 30) :
    BbLt (initBackboneAndPartition s sw k hs).backbone := by
  unfold initBackboneAndPartition
  dsimp only
  rw [← Array.foldl_toList]
  generalize sw.vars.toList = L at hv
  revert hb
  induction L generalizing sw with
  | nil => intro hb; exact hb
  | cons x L ih =>
    intro hb
    simp only [List.foldl_cons]
    apply ih _ (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    have hx := LIT_lt x (hv x (List.mem_cons_self ..))
    unfold initCandidate
    split
    · exact hb
    · dsimp only
      split
      · exact bbLt_push hb hx.2
      · exact bbLt_push hb hx.1

/-! ### The backbone and the partition -/

/-- The loop `while (!EMPTY_STACK (sweeper->backbone))` of `sweep_variable` (sweep.c): `true`
  when it ends with `goto DONE` (inconsistent, terminated or the ticks limit hit), which skips
  the partition loop. -/
def sweepBackboneLoop (s : Solver) (sw : Sweeper) (k : SKit) (hb : BbLt sw.backbone) :
    Bool × Solver × Sweeper × SKit :=
  if sw.backbone.isEmpty then (false, s, sw, k) else
  if s.inconsistent || s.terminationFlagged || kittenTicksLimitHit sw k then (true, s, sw, k) else
  let f := flipBackboneLiterals s sw k
  have hf := flipBackboneLiterals_bb s sw k hb
  let sw1 := f.1
  let k1 := f.2
  if s.terminationFlagged || kittenTicksLimitHit sw1 k1 then (true, s, sw1, k1) else
  if he : sw1.backbone.isEmpty then (false, s, sw1, k1) else
  let lit := sw1.backbone.back!
  have hlit : lit.toNat < 2 ^ 31 := back!_lt hf.1 (by simpa using he)
  have hne : 0 < sw1.backbone.size := by
    cases hz : sw1.backbone.size with
    | zero => simp [Array.isEmpty, hz] at he
    | succ n => omega
  let sw2 : Sweeper := { sw1 with backbone := sw1.backbone.pop }
  have hp : BbLt sw2.backbone := bbLt_pop hf.1
  if !s.isActive (IDX lit) then sweepBackboneLoop s sw2 k1 hp else
  let r := sweepBackboneCandidate s sw2 k1 lit (extLitOK_NOT hlit)
  have hr := sweepBackboneCandidate_bb s sw2 k1 lit (extLitOK_NOT hlit) hp
  sweepBackboneLoop r.2.1 r.2.2.1 r.2.2.2 hr.1
termination_by sw.backbone.size
decreasing_by
  · show sw2.backbone.size < sw.backbone.size
    have h1 : sw2.backbone.size = sw1.backbone.size - 1 := Array.size_pop
    have h2 : sw1.backbone.size ≤ sw.backbone.size := hf.2
    omega
  · show (sweepBackboneCandidate s sw2 k1 lit (extLitOK_NOT hlit)).2.2.1.backbone.size < sw.backbone.size
    have h1 : sw2.backbone.size = sw1.backbone.size - 1 := Array.size_pop
    have h2 : sw1.backbone.size ≤ sw.backbone.size := hf.2
    omega

/-- The backbone loop keeps the certificate of the partition loop. -/
theorem sweepBackboneLoop_pre : ∀ (n : Nat) (s : Solver) (sw : Sweeper) (k : SKit) (hb : BbLt sw.backbone),
    sw.backbone.size = n → PartPre sw k →
      PartPre (sweepBackboneLoop s sw k hb).2.2.1 (sweepBackboneLoop s sw k hb).2.2.2 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s sw k hb hn hp
  rw [sweepBackboneLoop]
  have hf := flipBackboneLiterals_pre s sw k hp
  have hf2 := flipBackboneLiterals_bb s sw k hb
  split
  · exact hp
  split
  · exact hp
  dsimp only
  split
  · exact hf
  split
  · exact hf
  rename_i he
  have hne : 0 < (flipBackboneLiterals s sw k).1.backbone.size := by
    cases hz : (flipBackboneLiterals s sw k).1.backbone.size with
    | zero => simp [Array.isEmpty, hz] at he
    | succ n => omega
  have hpp : PartPre { (flipBackboneLiterals s sw k).1 with
      backbone := (flipBackboneLiterals s sw k).1.backbone.pop } (flipBackboneLiterals s sw k).2 :=
    hf.lfr hf.part rfl (Kitten.LFr.refl _)
  have hsz : ({ (flipBackboneLiterals s sw k).1 with
      backbone := (flipBackboneLiterals s sw k).1.backbone.pop } : Sweeper).backbone.size < n := by
    show (flipBackboneLiterals s sw k).1.backbone.pop.size < n
    rw [Array.size_pop]; omega
  split
  · exact ih _ hsz _ _ _ _ rfl hpp
  · exact ih _ (Nat.lt_of_le_of_lt (sweepBackboneCandidate_bb _ _ _ _ _ (bbLt_pop hf2.1)).2 hsz) _ _ _ _ rfl
      (sweepBackboneCandidate_pre _ _ _ _ _ hpp)

/-- The loop `while (!EMPTY_STACK (sweeper->partition))` of `sweep_variable` (sweep.c). -/
def sweepPartitionLoop (s : Solver) (sw : Sweeper) (k : SKit) (hp : PartPre sw k) : Solver × Sweeper × SKit :=
  if _he : sw.partition.isEmpty then (s, sw, k) else
  if _hc : s.inconsistent || s.terminationFlagged || kittenTicksLimitHit sw k then (s, sw, k) else
  let f := flipPartitionLiterals s sw k
  have hf := flipPartitionLiterals_pre s sw k hp
  let sw1 := f.1
  let k1 := f.2
  if s.terminationFlagged || kittenTicksLimitHit sw1 k1 then (s, sw1, k1) else
  if sw1.partition.isEmpty then (s, sw1, k1) else
  if h3 : sw1.partition.size > 2 then
    let size := sw1.partition.size
    let lit := sw1.partition[size - 3]!
    let other := sw1.partition[size - 2]!
    have hl := part_lits hf.1.part h3
    let r := sweepEquivalenceCandidates s sw1 k1 lit other hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2
    have hr := sec_spec s sw1 k1 hf.1 h3 lit other rfl rfl hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2
    sweepPartitionLoop r.2.1 r.2.2.1 r.2.2.2 hr.1
  else sweepPartitionLoop s { sw1 with partition := #[] } k1 (hf.1.lfr PartOK.empty rfl (Kitten.LFr.refl _))
termination_by partMeasure s sw k
decreasing_by
  · exact partMeasure_sec _hc hf.2 hr.2
  · exact partMeasure_clear _hc _he

/-! ### `sweep_variable` -/

/-- `sweep_variable` (sweep.c) after the environment: `sweep_solve`, and for the answer 10 the
  backbone and partition loops, for the answer 20 `sweep_empty_clause`. -/
def sweepCandidates (s : Solver) (sw : Sweeper) (k : SKit) (hk : k.1.status = 0)
    (hb : BbLt sw.backbone) (hv : ∀ x ∈ sw.vars.toList, x.toNat < 2 ^ 30) (hn : sw.vars.toList.Nodup)
    (hp0 : sw.partition = #[]) (hlim : sw.limTicks ≤ k.1.limitTicks)
    (hterm : k.1.kissat.terminated = false) :
    Solver × Sweeper × SKit :=
  let r := sweepSolve s ⟨k.1, k.2.mono (Nat.zero_le _), hk⟩
  have hr1 : Kitten.LFr k.1 r.k.1 := sweepSolve_ltk s ⟨k.1, k.2.mono (Nat.zero_le _), hk⟩
  if hr : r.res = 10 then
    have hb' := initBackboneAndPartition_bb r.s sw r.k (r.hs.trans hr) hb hv
    have hi := initBackboneAndPartition_part r.s sw r.k (r.hs.trans hr) hp0 hn hv
    let sw := initBackboneAndPartition r.s sw r.k (r.hs.trans hr)
    have hP : PartPre sw r.k := ⟨hi.1, by rw [hi.2, hr1.limit]; exact hlim, by rw [hr1.terminated]; exact hterm⟩
    let b := sweepBackboneLoop r.s sw r.k hb'
    have hbp : PartPre b.2.2.1 b.2.2.2 := sweepBackboneLoop_pre _ r.s sw r.k hb' rfl hP
    if b.1 then b.2 else sweepPartitionLoop b.2.1 b.2.2.1 b.2.2.2 hbp
  else if hr : r.res = 20 then
    -- `sweep_empty_clause`
    saveAddClearCore r.s sw r.k (r.hs.trans hr)
  else (r.s, sw, r.k)

/-- The certificate of `sweep_variable` (erased): the environment can be exported to kitten,
  and the kitten is cleared. -/
structure VarPre (s : Solver) (sw : Sweeper) (k : SKit) : Prop where
  env : EnvOK s
  k0 : k.1.status = 0
  vars0 : sw.vars = #[]
  depth0 : ∀ i : Nat, sw.depths[i]! = 0
  act : ∀ i, s.isActive i = true → i.toNat < s.vars.toNat
  bb : BbLt sw.backbone
  part0 : sw.partition = #[]
  lim : sw.limTicks ≤ k.1.limitTicks
  term : k.1.kissat.terminated = false
  dsz : s.vars.toNat ≤ sw.depths.size
  dlim : sw.limDepth.toNat < 2 ^ 31

/-- Port of `sweep_variable` (sweep.c) up to `clear_sweeper` (before the dense propagation of
  `DONE`). The `INC (sweep_variables)` and `ADD (sweep_depth, ...)` counters are `STATISTIC`s, and
  the result is a message. -/
def sweepVariableCore (s : Solver) (sw : Sweeper) (k : SKit) (idx : UInt32) (h : VarPre s sw k) :
    Solver × Sweeper × SKit :=
  if ha : !s.isActive idx then (s, sw, k) else
  let start := LIT idx
  if hr : sw.reprs.1[start.toNat]! != start then (s, sw, k) else
  have hi : idx.toNat < s.vars.toNat := h.act idx (by simpa using ha)
  have hV := h.env.vars
  have e1 : (addLiteralToEnvironment sw 0 start).vars = #[idx] := by
    rw [addLit_start sw idx (by omega) (by simpa using hr) (h.depth0 _), h.vars0]; rfl
  have hb0 : BbLt (addLiteralToEnvironment sw 0 start).backbone := by
    rw [addLit_backbone]; exact h.bb
  have hinv := addLit_inv sw 0 start (by decide)
    (by rw [sw_IDX_toNat, sw_LIT_toNat idx (by omega)]; have := h.dsz; omega)
    (by rw [h.vars0]; exact List.nodup_nil) (by rw [h.vars0]; intro x hx; exact absurd hx List.not_mem_nil)
  have hld : (addLiteralToEnvironment sw 0 start).limDepth = sw.limDepth := (addLits_fields 0 #[start] sw).2.1
  let sw := addLiteralToEnvironment sw 0 start
  let e0 : EnvSt s.vars.toNat := ⟨s, sw, k, h.env, rfl, fun x hx => by
    rw [e1] at hx; simp at hx; rw [hx]; exact hi, h.k0, hinv.1, hinv.2.1,
    by rw [hinv.2.2.1]; exact h.dsz, by rw [hld]; exact h.dlim⟩
  let e := envLoop 0 1 1 (by decide) e0 ⟨by omega, by show 1 ≤ sw.vars.size; rw [e1]; exact Nat.le_refl _⟩
  have hbb : BbLt e.1.sw.backbone := by rw [e.2.backbone]; exact hb0
  have hvv : ∀ x ∈ e.1.sw.vars.toList, x.toNat < 2 ^ 30 := fun x hx => by
    have := e.1.vlt x hx; omega
  have hp0 : e.1.sw.partition = #[] := by rw [e.2.partition]; exact hinv.2.2.2.1.trans h.part0
  have hlim : e.1.sw.limTicks ≤ e.1.k.1.limitTicks := by
    rw [e.2.limTicks, e.2.lfr.limit]; show sw.limTicks ≤ k.1.limitTicks; rw [hinv.2.2.2.2]; exact h.lim
  have hterm : e.1.k.1.kissat.terminated = false := by rw [e.2.lfr.terminated]; exact h.term
  let r := sweepCandidates e.1.s e.1.sw e.1.k e.1.k0 hbb hvv e.1.nodup hp0 hlim hterm
  clearSweeper r.1 r.2.1 r.2.2

/-- The end of `sweep_variable` (sweep.c, `DONE`): `kissat_dense_propagate` unless inconsistent
  or propagated. -/
def sweepDense (s : Solver) (h : s.inconsistent = false → s.propagated = false → KAt SDK s) : Solver :=
  if hi : s.inconsistent then s else
  if hp : s.propagated then s else
  (s.densePropagate sdkHooks (h (by simpa using hi) (by simpa using hp))).2

/-! ### Scheduling -/

/-- Port of `scheduable_variable` (sweep.c): the number of occurrences, if both literals occur
  and at most `sweeper->limit.clauses` times. -/
def scheduableVariable (s : Solver) (sw : Sweeper) (idx : UInt32) : Option Nat :=
  let lit := LIT idx
  let pos := (s.watchesOf lit).size
  if pos == 0 then none else
  let maxOccurrences := sw.limClauses.toNat
  if pos > maxOccurrences then none else
  let neg := (s.watchesOf (NOT lit)).size
  if neg == 0 then none else
  if neg > maxOccurrences then none else
  some (pos + neg)

/-- The loop of `reschedule_previously_remaining` (sweep.c) over `solver->sweep_schedule` from
  position `i`. -/
def rescheduleLoop (rem : Array UInt32) (i : Nat) (s : Solver) (sw : Sweeper) : Solver × Sweeper :=
  if h : i < rem.size then
    let idx := rem[i]
    if !s.isActive idx then rescheduleLoop rem (i + 1) s sw
    else if scheduledVariable sw idx then rescheduleLoop rem (i + 1) s sw
    else match scheduableVariable s sw idx with
      | none => rescheduleLoop rem (i + 1) (s.setVarFlag idx VarFlags.sweep false) sw
      | some _ => rescheduleLoop rem (i + 1) s (scheduleInner s sw idx)
  else (s, sw)
termination_by rem.size - i

/-- Port of `reschedule_previously_remaining` (sweep.c); the number of rescheduled variables is
  for messages only. -/
def reschedulePreviouslyRemaining (s : Solver) (sw : Sweeper) : Solver × Sweeper :=
  let r := rescheduleLoop s.sweepSchedule 0 s sw
  ({ r.1 with sweepSchedule := #[] }, r.2)

/-- A candidate of `schedule_all_other_not_scheduled_yet` (`struct sweep_candidate`). -/
structure SweepCandidate where
  rank : UInt32
  idx : UInt32
  deriving Inhabited

/-- The variable loop of `schedule_all_other_not_scheduled_yet` (sweep.c) from `idx`. -/
def scheduleFreshLoop (incomplete : Bool) (sw : Sweeper) (idx : Nat) (s : Solver)
    (fresh : Array SweepCandidate) : Solver × Array SweepCandidate :=
  if idx < s.vars.toNat then
    let i := UInt32.ofNat idx
    let f := s.varFlags i
    if f &&& VarFlags.active == 0 then scheduleFreshLoop incomplete sw (idx + 1) s fresh
    else if incomplete && f &&& VarFlags.sweep == 0 then scheduleFreshLoop incomplete sw (idx + 1) s fresh
    else if scheduledVariable sw i then scheduleFreshLoop incomplete sw (idx + 1) s fresh
    else match scheduableVariable s sw i with
      | none => scheduleFreshLoop incomplete sw (idx + 1) (s.setVarFlag i VarFlags.sweep false) fresh
      | some occ => scheduleFreshLoop incomplete sw (idx + 1) s (fresh.push ⟨UInt32.ofNat occ, i⟩)
  else (s, fresh)
termination_by s.vars.toNat - idx
decreasing_by all_goals (show s.vars.toNat - (idx + 1) < s.vars.toNat - idx; omega)

/-- Port of `schedule_all_other_not_scheduled_yet` (sweep.c): the fresh candidates sorted by
  their number of occurrences (`RADIX_STACK`), the variable with the most occurrences first. -/
def scheduleAllOtherNotScheduledYet (s : Solver) (sw : Sweeper) : Solver × Sweeper :=
  let r := scheduleFreshLoop s.sweepIncomplete sw 0 s #[]
  let fresh := Radix.radixSortArray32 (fun c : SweepCandidate => c.rank) r.2
  (r.1, fresh.foldl (fun sw c => scheduleOuter sw c.idx) sw)

/-- Port of `incomplete_variables` (sweep.c). -/
def incompleteVariables (s : Solver) : Nat :=
  (List.range s.vars.toNat).foldl (fun n i =>
    let f := s.varFlags (UInt32.ofNat i)
    if f &&& VarFlags.active == 0 then n
    else if f &&& VarFlags.sweep != 0 then n + 1 else n) 0

/-- The schedule from `x` ends: `all_scheduled` follows `sweeper->next` until `INVALID_IDX`
  (erased certificate; C relies on the schedule being a list). -/
def SchedChain (sw : Sweeper) (x : UInt32) : Prop :=
  ∃ n, Nat.repeat (fun y => sw.next[y.toNat]!) n x = INVALID_IDX

theorem schedChain_next {sw : Sweeper} {x : UInt32} (h : SchedChain sw x) (hx : x ≠ INVALID_IDX) :
    SchedChain sw sw.next[x.toNat]! := by
  obtain ⟨k, hk⟩ := exists_succ_of h hx
  exact ⟨k, by rw [← repeat_succ_start]; exact hk⟩

/-- The scheduled variables from `idx` on (`all_scheduled`), following `sweeper->next`; `f` is
  applied to each of them. It recurses on the number of steps to `INVALID_IDX`. -/
def allScheduled {α : Type} (sw : Sweeper) (f : α → UInt32 → α) (idx : UInt32) (a : α)
    (h : SchedChain sw idx) : α :=
  if hi : idx = INVALID_IDX then a else
  allScheduled sw f sw.next[idx.toNat]! (f a idx) (schedChain_next h hi)
termination_by leastW h
decreasing_by exact leastW_step (fun y : UInt32 => sw.next[y.toNat]!) (fun y => y = INVALID_IDX) idx h hi _

/-- Port of `mark_incomplete` (sweep.c). -/
def markIncomplete (s : Solver) (sw : Sweeper) (h : SchedChain sw sw.first) : Solver :=
  let s := allScheduled sw (fun (s : Solver) idx =>
    if s.varFlags idx &&& VarFlags.sweep == 0 then s.setVarFlag idx VarFlags.sweep true else s) sw.first s h
  { s with sweepIncomplete := true }

/-- `INC (sweep_completed)`. -/
def incSweepCompleted (s : Solver) : Solver := INC! s sweep_completed

/-- The schedule of `schedule_sweeping` (sweep.c) before the incomplete variables are counted:
  `reschedule_previously_remaining` and `schedule_all_other_not_scheduled_yet`. -/
def scheduleAll (s : Solver) (sw : Sweeper) : Solver × Sweeper :=
  let r := reschedulePreviouslyRemaining s sw
  scheduleAllOtherNotScheduledYet r.1 r.2

/-- Port of `schedule_sweeping` (sweep.c); the number of scheduled variables is for messages
  only. -/
def scheduleSweeping (s : Solver) (sw : Sweeper) (h : SchedChain (scheduleAll s sw).2 (scheduleAll s sw).2.first) :
    Solver × Sweeper :=
  let r := scheduleAll s sw
  let s := r.1
  let incomplete := incompleteVariables s
  if incomplete != 0 then (s, r.2) else
  let s := if s.sweepIncomplete then s.incSweepCompleted else s
  (markIncomplete s r.2 h, r.2)

/-- Port of `unschedule_sweeping` (sweep.c). -/
def unscheduleSweeping (s : Solver) (sw : Sweeper) (h : SchedChain sw sw.first) : Solver :=
  let sched := allScheduled sw (fun (a : Array UInt32) idx => if s.isActive idx then a.push idx else a)
    sw.first s.sweepSchedule h
  let s := { s with sweepSchedule := sched }
  let incomplete := incompleteVariables s
  if incomplete != 0 then s else
  { s.incSweepCompleted with sweepIncomplete := false }

/-! ### `kissat_sweep` -/

/-- The representatives among the literals of the variables below `n` (`reprs[LIT (idx)] == LIT (idx)`). -/
def rootCount (sw : Sweeper) (n : Nat) : Nat :=
  ((List.range n).filter (fun i => sw.reprs.1[2 * i]! == UInt32.ofNat (2 * i))).length

/-- The scheduled variables below `n`. -/
def schedCount (sw : Sweeper) (n : Nat) : Nat :=
  ((List.range n).filter (fun i => scheduledVariable sw (UInt32.ofNat i))).length

/-- The measure of the main loop of `kissat_sweep`: every round dequeues a variable, and a
  variable is scheduled again (`schedule_inner`) only for a new equivalence, which makes a
  representative a non-representative. -/
def sweepMeasure (sw : Sweeper) : Nat := 2 * rootCount sw sw.prev.size + schedCount sw sw.prev.size

/-- One round of the main loop of `kissat_sweep` (sweep.c) after `next_scheduled` returned
  `idx`: `FLAGS (idx)->sweep = false` and `sweep_variable` up to the dense propagation. -/
def sweepRoundCore (s : Solver) (sw : Sweeper) (k : SKit) (idx : UInt32)
    (h : VarPre (s.setVarFlag idx VarFlags.sweep false) sw k) : Solver × Sweeper × SKit :=
  sweepVariableCore (s.setVarFlag idx VarFlags.sweep false) sw k idx h

/-- The hooks of the main loop of `kissat_sweep` (erased). The invariant `J` of the loop gives the
  certificate of `sweep_variable` and of the dense propagation after it, is kept by a round and
  makes `sweepMeasure` decrease. -/
structure SweepHooks (J : Solver → Sweeper → SKit → Prop) : Prop where
  pre : ∀ s sw k, J s sw k → s.inconsistent = false → (nextScheduled sw).1 ≠ INVALID_IDX →
    VarPre (s.setVarFlag (nextScheduled sw).1 VarFlags.sweep false) (nextScheduled sw).2 k
  dense : ∀ s sw k (h : J s sw k) (hi : s.inconsistent = false) (hn : (nextScheduled sw).1 ≠ INVALID_IDX),
    (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (pre s sw k h hi hn)).1.inconsistent = false →
    (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (pre s sw k h hi hn)).1.propagated = false →
    KAt SDK (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (pre s sw k h hi hn)).1
  step : ∀ s sw k (h : J s sw k) (hi : s.inconsistent = false) (hn : (nextScheduled sw).1 ≠ INVALID_IDX),
    J (sweepDense (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (pre s sw k h hi hn)).1
        (dense s sw k h hi hn))
      (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (pre s sw k h hi hn)).2.1
      (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (pre s sw k h hi hn)).2.2
  dec : ∀ s sw k (h : J s sw k) (hi : s.inconsistent = false) (hn : (nextScheduled sw).1 ≠ INVALID_IDX),
    sweepMeasure (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (pre s sw k h hi hn)).2.1 <
      sweepMeasure sw

/-- The certificate of the main loop of `kissat_sweep` (erased): the invariant of some hooks. -/
def SweepLoopOK (s : Solver) (sw : Sweeper) (k : SKit) : Prop :=
  ∃ J : Solver → Sweeper → SKit → Prop, SweepHooks J ∧ J s sw k

theorem SweepLoopOK.pre {s : Solver} {sw : Sweeper} {k : SKit} (h : SweepLoopOK s sw k)
    (hi : s.inconsistent = false) (hn : (nextScheduled sw).1 ≠ INVALID_IDX) :
    VarPre (s.setVarFlag (nextScheduled sw).1 VarFlags.sweep false) (nextScheduled sw).2 k := by
  obtain ⟨J, H, hJ⟩ := h; exact H.pre s sw k hJ hi hn

theorem SweepLoopOK.dense {s : Solver} {sw : Sweeper} {k : SKit} (h : SweepLoopOK s sw k)
    (hi : s.inconsistent = false) (hn : (nextScheduled sw).1 ≠ INVALID_IDX) :
    (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (h.pre hi hn)).1.inconsistent = false →
    (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (h.pre hi hn)).1.propagated = false →
    KAt SDK (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (h.pre hi hn)).1 := by
  obtain ⟨J, H, hJ⟩ := h; exact H.dense s sw k hJ hi hn

theorem SweepLoopOK.step {s : Solver} {sw : Sweeper} {k : SKit} (h : SweepLoopOK s sw k)
    (hi : s.inconsistent = false) (hn : (nextScheduled sw).1 ≠ INVALID_IDX) :
    SweepLoopOK (sweepDense (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (h.pre hi hn)).1
        (h.dense hi hn))
      (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (h.pre hi hn)).2.1
      (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (h.pre hi hn)).2.2 := by
  obtain ⟨J, H, hJ⟩ := h; exact ⟨J, H, H.step s sw k hJ hi hn⟩

theorem SweepLoopOK.dec {s : Solver} {sw : Sweeper} {k : SKit} (h : SweepLoopOK s sw k)
    (hi : s.inconsistent = false) (hn : (nextScheduled sw).1 ≠ INVALID_IDX) :
    sweepMeasure (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (h.pre hi hn)).2.1 <
      sweepMeasure sw := by
  obtain ⟨J, H, hJ⟩ := h; exact H.dec s sw k hJ hi hn

/-- The main loop of `kissat_sweep` (sweep.c); `swept` counts the swept variables. PERF: the
  sweeper returned when nothing is scheduled is the one from `nextScheduled` (the same,
  `nextScheduled_invalid`): returning `sw` would keep it alive across `nextScheduled`, which would
  then copy its arrays. -/
def sweepMainLoop (s : Solver) (sw : Sweeper) (k : SKit) (swept : Nat) (h : SweepLoopOK s sw k) :
    Solver × Sweeper × SKit × Nat :=
  if hi : s.inconsistent then (s, sw, k, swept) else
  if s.terminationFlagged then (s, sw, k, swept) else
  if k.1.kissat.kitten_ticks > sw.limTicks then (s, sw, k, swept) else
  if hn : (nextScheduled sw).1 = INVALID_IDX then (s, (nextScheduled sw).2, k, swept) else
  let r := sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 (h.pre (by simpa using hi) hn)
  sweepMainLoop (sweepDense r.1 (h.dense (by simpa using hi) hn)) r.2.1 r.2.2 (swept + 1)
    (h.step (by simpa using hi) hn)
termination_by sweepMeasure sw
decreasing_by exact h.dec (by simpa using hi) hn

/-- The certificate of `release_sweeper` and the final propagation of `kissat_sweep` (erased):
  `kissat_resume_sparse_mode (solver, false, 0)` after releasing the kitten, and
  `kissat_probing_propagate (solver, 0, true)` from the start of the trail. -/
structure SweepFinPre (s : Solver) (k : SKit) : Prop where
  resume : ResumePre (s.releaseKitten k) .empty
  prop : ((s.releaseKitten k).resumeSparseMode .empty resume).inconsistent = false →
    PropPre none { (s.releaseKitten k).resumeSparseMode .empty resume with propagate := 0 }

/-- `release_sweeper` (sweep.c) and the final propagation of `kissat_sweep`:
  `kissat_resume_sparse_mode (solver, false, 0)`, and unless inconsistent
  `kissat_probing_propagate (solver, 0, true)` from the start of the trail
  (`solver->propagate = solver->trail.begin`). -/
def sweepFinish (s : Solver) (k : SKit) (h : SweepFinPre s k) : Solver :=
  let t := (s.releaseKitten k).resumeSparseMode .empty h.resume
  if hi : t.inconsistent then t else
  (({ t with propagate := 0 } : Solver).probingPropagate none true (h.prop (by simpa using hi))).1

/-- The delay update at the end of `kissat_sweep` (sweep.c). -/
def sweepDelay (s : Solver) (eliminated swept : Nat) : Solver :=
  if average eliminated swept < 0.001 then
    { s with delays := { s.delays with sweep := bumpDelay s.delays.sweep } }
  else { s with delays := { s.delays with sweep := reduceDelay s.delays.sweep } }

/-- `INC (sweep)`. -/
def incSweep (s : Solver) : Solver := INC! s sweep

/-- The state of `kissat_sweep` (sweep.c) after `INC (sweep)`, `init_sweeper` and the
  scheduling of `schedule_sweeping` (before `mark_incomplete`). -/
def sweepSched (s : Solver) : Solver × Sweeper :=
  let i := initSweeper s.incSweep
  scheduleAll i.1 i.2.1

/-- The state of `kissat_sweep` (sweep.c) at the start of the main loop: `INC (sweep)`,
  `init_sweeper` and `schedule_sweeping`. -/
def sweepBegin (s : Solver) (h : SchedChain (sweepSched s).2 (sweepSched s).2.first) :
    Solver × Sweeper × SKit :=
  let i := initSweeper s.incSweep
  let sch := scheduleSweeping i.1 i.2.1 h
  (sch.1, sch.2, i.2.2)

/-- The certificate of the end of `kissat_sweep` (erased): the schedule is a list, and the
  certificate of `release_sweeper` and the final propagation after `unschedule_sweeping`. -/
structure SweepFin (t : Solver) (sw : Sweeper) (k : SKit) : Prop where
  chain : SchedChain sw sw.first
  fin : SweepFinPre (unscheduleSweeping t sw chain) k

/-- The certificate of `kissat_sweep` (erased) when it runs: the schedule is a list, and the main
  loop starts with the invariant of some hooks, whose invariant also gives the certificate of the
  end (`unschedule_sweeping`, `release_sweeper` and the final propagation). -/
structure SweepRunOK (s : Solver) : Prop where
  chain : SchedChain (sweepSched s).2 (sweepSched s).2.first
  run : ∃ J : Solver → Sweeper → SKit → Prop, SweepHooks J ∧
    J (sweepBegin s chain).1 (sweepBegin s chain).2.1 (sweepBegin s chain).2.2 ∧
    ∀ t sw k, J t sw k → SweepFin t sw k

/-- With nothing scheduled, `nextScheduled` leaves the sweeper unchanged. -/
theorem nextScheduled_invalid {sw : Sweeper} (h : (nextScheduled sw).1 = INVALID_IDX) :
    (nextScheduled sw).2 = sw := by
  unfold nextScheduled at h ⊢
  dsimp only at h ⊢
  by_cases hl : (sw.last == INVALID_IDX) = true
  · rw [ite_eq_left hl]
  · rw [ite_eq_right hl] at h
    exact absurd (beq_iff_eq.mpr h) hl

theorem sweepMainLoop_J (J : Solver → Sweeper → SKit → Prop) (H : SweepHooks J) :
    ∀ (n : Nat) (s : Solver) (sw : Sweeper) (k : SKit) (swept : Nat) (h : SweepLoopOK s sw k),
      sweepMeasure sw = n → J s sw k →
      J (sweepMainLoop s sw k swept h).1 (sweepMainLoop s sw k swept h).2.1
        (sweepMainLoop s sw k swept h).2.2.1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s sw k swept h hn hJ
  rw [sweepMainLoop]
  by_cases h1 : s.inconsistent = true
  · rw [dite_eq_left h1]; exact hJ
  rw [dite_eq_right h1]
  by_cases h2 : s.terminationFlagged = true
  · rw [ite_eq_left h2]; exact hJ
  rw [ite_eq_right h2]
  by_cases h3 : k.1.kissat.kitten_ticks > sw.limTicks
  · rw [ite_eq_left h3]; exact hJ
  rw [ite_eq_right h3]
  by_cases h4 : (nextScheduled sw).1 = INVALID_IDX
  · rw [dite_eq_left h4, nextScheduled_invalid h4]; exact hJ
  rw [dite_eq_right h4]
  have h1' : s.inconsistent = false := by simpa using h1
  exact ih _ (hn ▸ h.dec h1' h4) _ _ _ _ _ rfl (H.step s sw k hJ h1' h4)

theorem sweepMainLoop_ok (s : Solver) (sw : Sweeper) (k : SKit) (swept : Nat) (h : SweepLoopOK s sw k) :
    SweepLoopOK (sweepMainLoop s sw k swept h).1 (sweepMainLoop s sw k swept h).2.1 (sweepMainLoop s sw k swept h).2.2.1 := by
  obtain ⟨J, H, hJ⟩ := id h
  exact ⟨J, H, sweepMainLoop_J J H _ s sw k swept h rfl hJ⟩

theorem SweepRunOK.loop {s : Solver} (h : SweepRunOK s) :
    SweepLoopOK (sweepBegin s h.chain).1 (sweepBegin s h.chain).2.1 (sweepBegin s h.chain).2.2 := by
  obtain ⟨J, H, hJ, -⟩ := h.run; exact ⟨J, H, hJ⟩

theorem SweepRunOK.fin {s : Solver} (h : SweepRunOK s) (swept : Nat) :
    SweepFin (sweepMainLoop (sweepBegin s h.chain).1 (sweepBegin s h.chain).2.1 (sweepBegin s h.chain).2.2 swept h.loop).1
      (sweepMainLoop (sweepBegin s h.chain).1 (sweepBegin s h.chain).2.1 (sweepBegin s h.chain).2.2 swept h.loop).2.1
      (sweepMainLoop (sweepBegin s h.chain).1 (sweepBegin s h.chain).2.1 (sweepBegin s h.chain).2.2 swept h.loop).2.2.1 := by
  obtain ⟨J, H, hJ, hfin⟩ := h.run
  exact hfin _ _ _ (sweepMainLoop_J J H _ _ _ _ swept h.loop rfl hJ)

/-- The equivalences and units found by `kissat_sweep` between the states `s` and `t`
  (`eliminated = equivalences + units`). -/
def sweepEliminated (s t : Solver) : UInt64 :=
  (GET! t sweep_equivalences - GET! s sweep_equivalences) + (GET! t sweep_units - GET! s sweep_units)

/-- The end of `kissat_sweep` (sweep.c) after the main loop with result `r`: `unschedule_sweeping`,
  `release_sweeper`, the final propagation and the delay update.

  DEVIATION: when kitten ran out of resources (C's watch references overflow, see
  `kittenTicksLimitHit`), `release_sweeper` sets `outOfResources`, and sweeping finishes; the solver
  then stops with `unknown`, as for fast elimination and factorization. -/
def sweepEnd (s : Solver) (r : Solver × Sweeper × SKit × Nat) (h : SweepFin r.1 r.2.1 r.2.2.1) :
    Bool × Solver :=
  let t := sweepFinish (unscheduleSweeping r.1 r.2.1 h.chain) r.2.2.1 h.fin
  let eliminated := sweepEliminated s.incSweep t
  let u := sweepDelay t eliminated.toNat r.2.2.2
  (eliminated != 0, u)

/-- `kissat_sweep` (sweep.c) after the entry checks: the main loop, `unschedule_sweeping`,
  `release_sweeper`, the final propagation and the delay update. The numbers of equivalences and
  units found decide the delay and the result. -/
def sweepRun (s : Solver) (h : SweepRunOK s) : Bool × Solver :=
  sweepEnd s (sweepMainLoop (sweepBegin s h.chain).1 (sweepBegin s h.chain).2.1 (sweepBegin s h.chain).2.2 0 h.loop)
    (h.fin 0)

/-- The certificate of `kissat_sweep` (erased). -/
abbrev SweepPre (s : Solver) : Prop :=
  s.options.sweep ≠ 0 → s.inconsistent = false → s.terminationFlagged = false →
    s.delays.sweep.count = 0 → SweepRunOK s

/-- Port of `kissat_sweep` (sweep.c): whether units or equivalences were found. -/
def sweep (s : Solver) (h : SweepPre s) : Bool × Solver :=
  if ho : s.options.sweep == 0 then (false, s)
  else if hi : s.inconsistent then (false, s)
  else if ht : s.terminationFlagged then (false, s)
  else
    -- `DELAYING (sweep)` decrements the delay counter
    let d := s.delays.sweep
    if hd : d.count != 0 then
      (false, { s with delays := { s.delays with sweep := { d with count := d.count - 1 } } })
    else sweepRun s (h (by simpa using ho) (by simpa using hi) (by simpa using ht) (by simpa using hd))

end Solver
end LeanKissat
