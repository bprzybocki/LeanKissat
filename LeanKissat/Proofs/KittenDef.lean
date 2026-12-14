import LeanKissat.Proofs.KittenKeep

/-!
# Kitten proofs for definition extraction (`definition.c`)

`kissat_find_definition` exports the occurrences of a literal and its negation to kitten with
their positions in the watch lists as identifiers, solves, computes clausal cores (shrinking to
the core between rounds) and reads the identifiers of the last core. Here:

* `OrigQ Q k`: every original clause of `k` satisfies `Q`, a property of its identifier and its
  literals; the API functions used by `kissat_find_definition` keep it (`OrigQ.kittenSolve`,
  `OrigQ.kittenComputeClausalCore`, `OrigQ.kittenShrinkToClausalCore`, …), and
  `kitten_clause_with_id_and_exception` adds the new clause (`kittenClauseWithIdAndException_new`);
* `DK`: the invariant of the kitten during `kissat_find_definition` (the API invariants, tracked
  antecedents, no assumptions, no empty original clause), with the preconditions it gives
  (`DK.shrinkPre` for `kitten_shrink_to_clausal_core`);
* the API answers used by `kissat_find_definition` (`kittenSolve_range`).
-/

namespace LeanKissat
namespace Kitten

/-! ### Properties of the original clauses -/

/-- Every original clause of `k` satisfies `Q`, a property of its identifier (the word before its
  size) and of its literals. -/
def OrigQ (Q : UInt32 → (Nat → Prop) → Prop) (k : Kitten) : Prop :=
  ∀ c, IsClK k c → LBit k.klauses c = false → Q k.klauses[c]! (InCl k.klauses c)

theorem eor_le {k : Kitten} (h : KS k) : k.endOriginalRef ≤ k.klauses.size := by
  rcases h.endOrig with e | e
  · exact Nat.le_of_lt (IsCl.bounds h.arena.parse e).1
  · omega

theorem inCl_iff_mem (A : Array UInt32) (c x : Nat) :
    InCl A c x ↔ x ∈ (List.range (csize A c)).map (clit A c) := by
  unfold InCl
  simp only [List.mem_map, List.mem_range]

theorem OrigQ.empty (Q : UInt32 → (Nat → Prop) → Prop) {k : Kitten} (h : k.klauses = #[]) : OrigQ Q k := by
  intro c hc _
  unfold IsClK IsCl at hc
  rw [h] at hc
  unfold starts at hc
  simp at hc

/-- `kitten_solve` in status 0 without assumptions keeps the original clauses (if it does not run
  out of resources). -/
theorem OrigQ.kittenSolve {Q : UInt32 → (Nat → Prop) → Prop} {k : Kitten} (h : KInv k) (hsem : KSem k)
    (hs : k.status = 0) (hA : k.assumptions = #[]) (hq : OrigQ Q k)
    (hf : (k.kittenSolve h).2.outOfResources = false) : OrigQ Q (k.kittenSolve h).2 := by
  have F := kittenSolve_kfr k h hs hA
  have hu := (kittenSolve_sem k h hsem).1 hf
  have hav := F.av
  simp only [AV, Prod.mk.injEq] at hav
  intro c hc hl
  have hlt := hu.origLt c hc hl
  rw [hav.2.2.1] at hlt
  have hc1 : IsCl k.antecedents (k.kittenSolve h).2.klauses c := by
    have := hc; unfold IsClK at this; rw [hav.1] at this; exact this
  have hc' : IsClK k c := F.ext c hc1 (by have := eor_le h.1; omega)
  have hin : InCl (k.kittenSolve h).2.klauses c = InCl k.klauses c :=
    funext fun x => propext (F.keeps.lits c hc' x)
  rw [F.keeps.aux c hc', hin]
  exact hq c hc' (by rw [← F.keeps.lbit c hc']; exact hl)

/-- `kitten_compute_clausal_core` keeps the original clauses. -/
theorem OrigQ.kittenComputeClausalCore {Q : UInt32 → (Nat → Prop) → Prop} {k : Kitten} (h : KInv k)
    (hsem : KSem k) (hs : k.status = 20 ∧ k.antecedents = true) (hq : OrigQ Q k) :
    OrigQ Q (k.kittenComputeClausalCore h hs).2.2 := by
  have hf : k.outOfResources = false := h.1.status_flag (by rw [hs.1]; decide)
  have A := computeClausalCore_arena h (hsem hf) hs (h.accCore hs)
  obtain ⟨-, -, a3, a4, a5, -⟩ := A
  show OrigQ Q (k.computeClausalCore (h.accCore hs)).2.2
  intro c hc hl
  have hc' : IsClK k c := by
    have := hc; unfold IsClK IsCl at this ⊢; rw [a4] at this; exact this
  have hin : InCl (k.computeClausalCore (h.accCore hs)).2.2.klauses c = InCl k.klauses c :=
    funext fun x => propext (a5.lits c hc' x)
  rw [a5.aux c hc', hin]
  exact hq c hc' (by rw [← a3 c]; exact hl)

/-- `kitten_shrink_to_clausal_core` keeps the original core clauses (and only them). -/
theorem OrigQ.kittenShrinkToClausalCore {Q : UInt32 → (Nat → Prop) → Prop} {k : Kitten} (h : KInv k)
    (hsem : KSemU k) (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0))
    (hq : OrigQ Q k) : OrigQ Q (k.kittenShrinkToClausalCore hs) := by
  have K := kittenShrinkToClausalCore_keeps h hsem hs
  obtain ⟨b1, -⟩ := K
  intro c hc _
  have hm : cdata (k.kittenShrinkToClausalCore hs) c ∈ (coreRefs k).map (cdata k) := by
    rw [← b1]; exact List.mem_map_of_mem hc
  obtain ⟨c', hc', he⟩ := List.mem_map.mp hm
  unfold coreRefs at hc'
  obtain ⟨hc'1, hc'2⟩ := List.mem_filter.mp hc'
  have hl' : LBit k.klauses c' = false := by
    cases e : LBit k.klauses c'
    · rfl
    · rw [e] at hc'2; simp at hc'2
  have hq' := hq c' hc'1 hl'
  unfold cdata at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨e1, e2⟩ := he
  have hin : InCl (k.kittenShrinkToClausalCore hs).klauses c = InCl k.klauses c' :=
    funext fun x => propext (by rw [inCl_iff_mem, inCl_iff_mem, e2])
  rw [← e1, hin]
  exact hq'

/-- `kitten_shuffle_clauses` keeps the arena. -/
theorem kittenShuffleClauses_arena (k : Kitten) (hs : k.status = 0) :
    (k.kittenShuffleClauses hs).klauses = k.klauses ∧
      (k.kittenShuffleClauses hs).antecedents = k.antecedents ∧
      (k.kittenShuffleClauses hs).exports = k.exports ∧
      (k.kittenShuffleClauses hs).assumptions = k.assumptions ∧
      (k.kittenShuffleClauses hs).status = k.status ∧
      (k.kittenShuffleClauses hs).inconsistent = k.inconsistent := by
  obtain ⟨k3, g, U, e, hv, -⟩ := kittenShuffleClauses_view k hs
  rw [e]
  exact ⟨congrArg (fun x => x.1) hv, congrArg (fun x => x.2.1) hv,
    congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.1) hv, congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.1) hv,
    congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hv, congrArg (fun x => x.2.2.2.2.2.2.1) hv⟩

theorem OrigQ.kittenShuffleClauses {Q : UInt32 → (Nat → Prop) → Prop} {k : Kitten} (hs : k.status = 0)
    (hq : OrigQ Q k) : OrigQ Q (k.kittenShuffleClauses hs) := by
  obtain ⟨a1, a2, -⟩ := kittenShuffleClauses_arena k hs
  intro c hc hl
  unfold IsClK at hc
  rw [a1, a2] at hc
  rw [a1] at hl ⊢
  exact hq c hc hl

theorem kittenSetTicksLimit_fields (k : Kitten) (d : UInt64) :
    (k.kittenSetTicksLimit d).klauses = k.klauses ∧ (k.kittenSetTicksLimit d).antecedents = k.antecedents ∧
      (k.kittenSetTicksLimit d).exports = k.exports ∧ (k.kittenSetTicksLimit d).assumptions = k.assumptions ∧
      (k.kittenSetTicksLimit d).status = k.status ∧ (k.kittenSetTicksLimit d).inconsistent = k.inconsistent ∧
      (k.kittenSetTicksLimit d).outOfResources = k.outOfResources := by
  unfold kittenSetTicksLimit
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem OrigQ.kittenSetTicksLimit {Q : UInt32 → (Nat → Prop) → Prop} {k : Kitten} (d : UInt64)
    (hq : OrigQ Q k) : OrigQ Q (k.kittenSetTicksLimit d) := by
  obtain ⟨a1, a2, -⟩ := kittenSetTicksLimit_fields k d
  intro c hc hl
  unfold IsClK at hc
  rw [a1, a2] at hc
  rw [a1] at hl ⊢
  exact hq c hc hl

/-! ### Adding an exported clause -/

/-- The result of `kitten_clause_with_id_and_exception` in status 0 (`kittenClauseWithIdAndException_new`). -/
def NewP (k : Kitten) (id : UInt32) (elits : Array UInt32) (except : UInt32) (r : Kitten) : Prop :=
  r.antecedents = k.antecedents ∧ r.assumptions = k.assumptions ∧ r.status = 0 ∧
    (∀ v, v < k.exports.size → r.exports[v]! = k.exports[v]!) ∧ k.exports.size ≤ r.exports.size ∧
    (r.klauses = k.klauses ∨
      (Keeps k.antecedents k.klauses r.klauses ∧
        (∀ c, IsClK r c ↔ IsClK k c ∨ c = k.klauses.size) ∧
        r.klauses[k.klauses.size]! = id ∧ LBit r.klauses k.klauses.size = false ∧
        (∀ x, InCl r.klauses k.klauses.size x → ∃ t, t < elits.size ∧ elits[t]! ≠ except ∧
          ImpLit r x elits[t]!.toNat) ∧
        (∀ t, t < elits.size → elits[t]! ≠ except → ∃ x, InCl r.klauses k.klauses.size x ∧
          ImpLit r x elits[t]!.toNat)))

/-- `kitten_clause_with_id_and_exception` in status 0: the clause is added at the end of the arena
  as an original clause with identifier `id`, whose literals are the imported literals of `elits`
  other than `except` (unless the arena is exhausted, and then the arena is not changed). -/
theorem kittenClauseWithIdAndException_new {k : Kitten} (h : KInv k) (hs : k.status = 0) (id : UInt32)
    (elits : Array UInt32) (except : UInt32) (hd : DistinctVars elits except)
    (hb : ExtLitsOK elits except) :
    NewP k id elits except (k.kittenClauseWithIdAndException id elits except hd hb) := by
  unfold Kitten.kittenClauseWithIdAndException
  dsimp only
  rw [show (if k.status != 0 then k.resetIncremental else k) = k from ite_eq_right (by simp [hs])]
  obtain ⟨L, hL⟩ := importClause_sem hd hb _ 0 k (Nat.le_refl _) (KS.impS h.1)
  generalize k.importClause elits except 0 = k1 at hL
  obtain ⟨M, eM⟩ := unmarkKlause_shape _ 0 k1 (Nat.le_refl _)
  rw [eM]
  have hKL : k1.klause.toList = L := by rw [hL.klause, h.1.klause]; rfl
  have hcl1 := hL.cl
  simp only [clView, Prod.mk.injEq] at hcl1
  obtain ⟨c1, c2, -, -, -, c6, -, c8⟩ := hcl1
  have hKs : k1.klause.size < 2 ^ 32 := by
    have hlen : L.length ≤ k1.exports.size := by
      have hnd : (L.map fun x => x.toNat / 2).Nodup := List.pairwise_map.mpr hL.distinct
      have := Kitten.nodup_length_le hnd (n := k1.exports.size) (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        obtain ⟨t, _, _, _, ht⟩ := hL.lits x hx
        exact ht.1)
      simpa using this
    have hex := hL.impS.imports.exports_le
    have hev := hL.impS.imports.evars_lt
    have : k1.klause.size = L.length := by rw [← hKL]; simp
    omega
  by_cases hge : k1.klauses.size ≥ MAX_REF
  · have e : ({ k1 with marks := M } : Kitten).newOriginalKlause id =
        { ({ k1 with marks := M } : Kitten) with outOfResources := true } := by
      unfold newOriginalKlause; rw [ite_eq_left hge]
    rw [e]
    exact ⟨c2, c8, c6.trans hs, hL.exports, hL.exports_le, Or.inl c1⟩
  have hlt : k1.klauses.size < MAX_REF := by omega
  rw [newOriginalKlause_eqS ({ k1 with marks := M } : Kitten) id hlt hKs]
  have hp0 := h.1.arena.parse
  refine ⟨c2, c8, c6.trans hs, hL.exports, hL.exports_le, Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show Keeps k.antecedents k.klauses (oArenaS k1.klauses id k1.klause)
    rw [c1]; exact Keeps.oArenaS hp0 hKs
  · intro c
    show IsCl k1.antecedents (oArenaS k1.klauses id k1.klause) c ↔ _
    rw [c1, c2]; exact isCl_oArenaS hp0 hKs c
  · show (oArenaS k1.klauses id k1.klause)[k.klauses.size]! = id
    rw [c1]; exact app3_x _ _ _ _ _
  · show LBit (oArenaS k1.klauses id k1.klause) k.klauses.size = false
    rw [c1]; exact lbit_oArenaS_new
  · intro x hx
    have hx1 : InCl (oArenaS k1.klauses id k1.klause) k.klauses.size x := hx
    have hx' : InCl (oArenaS k.klauses id k1.klause) k.klauses.size x := by rw [c1] at hx1; exact hx1
    obtain ⟨i, hi, e⟩ := hx'
    rw [csize_oArenaS_new hKs] at hi
    rw [clit_oArenaS_new hi] at e
    have hm : k1.klause[i]! ∈ L := by
      rw [← hKL, getElem!_pos k1.klause i hi]; exact Array.getElem_mem_toList hi
    obtain ⟨t, _, t2, t3, t4⟩ := hL.lits _ hm
    rw [e] at t4
    exact ⟨t, t2, t3, t4⟩
  · intro t ht hne
    obtain ⟨x, hx, hi⟩ := hL.all t (Nat.zero_le _) ht hne
    rw [← hKL] at hx
    obtain ⟨i, hi', ei⟩ := List.getElem_of_mem hx
    simp only [Array.length_toList] at hi'
    refine ⟨x.toNat, ?_, hi⟩
    show InCl (oArenaS k1.klauses id k1.klause) k.klauses.size x.toNat
    rw [c1]
    refine ⟨i, by rw [csize_oArenaS_new hKs]; exact hi', ?_⟩
    rw [clit_oArenaS_new hi', getElem!_pos k1.klause i hi']
    simp only [Array.getElem_toList] at ei
    rw [ei]

/-! ### The properties used by `kissat_find_definition` -/

/-- The original clause is not empty. -/
def NonE (_a : UInt32) (P : Nat → Prop) : Prop := ∃ x, P x

/-- Adding a clause with a literal other than the exception: no original clause is empty. -/
theorem OrigQ.nonE_new {k r : Kitten} {id : UInt32} {elits : Array UInt32} {except : UInt32}
    (hN : NewP k id elits except r) (hne : ∃ t, t < elits.size ∧ elits[t]! ≠ except)
    (hq : OrigQ NonE k) : OrigQ NonE r := by
  obtain ⟨n1, -, -, -, -, n6⟩ := hN
  rcases n6 with e | ⟨K, hcl, -, -, -, hall⟩
  · intro c hc hl
    have hc' : IsClK k c := by unfold IsClK at hc ⊢; rw [n1, e] at hc; exact hc
    rw [e] at hl ⊢
    exact hq c hc' hl
  · intro c hc hl
    rcases (hcl c).mp hc with hc' | rfl
    · have hin : InCl r.klauses c = InCl k.klauses c := funext fun x => propext (K.lits c hc' x)
      rw [hin]
      exact hq c hc' (by rw [← K.lbit c hc']; exact hl)
    · obtain ⟨t, ht, hn⟩ := hne
      obtain ⟨x, hx, -⟩ := hall t ht hn
      exact ⟨x, hx⟩

/-- The answer of `kitten_solve` is 0, 10 or 20. -/
theorem kittenSolve_range (k : Kitten) (h : KInv k) :
    (k.kittenSolve h).1 = 0 ∨ (k.kittenSolve h).1 = 10 ∨ (k.kittenSolve h).1 = 20 := by
  have h1 := incSolved_spec (solveStart_spec k h)
  have hr := solveSearch_spec _ h1.1.ks h1.2.1 h1.2.2
    (fun hf => h1.1.kt (by rw [← h1.1.flag]; exact hf)) h1.1.level
  have hloop := (kwhileI_inv solveCont SInv solveStep solveStep_inv SInv
    (fun s hc hp _ => solveStep_inv s hc hp) _ hr (solveAcc _) hr).1
  unfold kittenSolve
  dsimp only
  generalize kwhileI solveCont SInv solveStep solveStep_inv _ hr (solveAcc _) = r at hloop
  obtain ⟨-, -, hran, -⟩ := hloop
  unfold solveEnd
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i hn
    have : ¬ r.1 < 0 := fun e => hn (by simp [e])
    omega

/-! ### The invariant of the kitten in `kissat_find_definition` -/

/-- The kitten during `kissat_find_definition`: the API invariants, antecedents tracked, no
  assumptions and no empty original clause (every exported clause has a literal other than the
  exception). -/
structure DK (k : Kitten) : Prop where
  inv : KInv k
  sem : KSem k
  ant : k.antecedents = true
  asm : k.assumptions = #[]
  ne : OrigQ NonE k

/-- `kitten_clear` leaves status 0 with nothing learned (the precondition of
  `kitten_track_antecedents`). -/
theorem kittenClear_track (k : Kitten) : k.kittenClear.status = 0 ∧ k.kittenClear.learned = false :=
  ⟨(kittenClear_facts k).2.2.2.2.2, by unfold kittenClear clearKitten initializeKitten; rfl⟩

theorem DK.clearTrack {k : Kitten} (h : KInv k) :
    DK (k.kittenClear.kittenTrackAntecedents (kittenClear_track k)) ∧
      (k.kittenClear.kittenTrackAntecedents (kittenClear_track k)).status = 0 := by
  obtain ⟨f1, f2, -, -, f5, f6⟩ := kittenClear_facts k
  have hc := KInv.kittenClear h
  refine ⟨⟨KInv.kittenTrackAntecedents hc _, KSem.kittenTrackAntecedents hc (KSem.kittenClear k).1 _
    (Or.inl f5), rfl, f2, OrigQ.empty _ f1⟩, f6⟩

theorem DK.setKissat {k : Kitten} (h : DK k) (e : Embedding) : DK { k with kissat := e } :=
  ⟨h.inv.setKissat e, h.sem.view rfl, h.ant, h.asm, fun c hc hl => h.ne c hc hl⟩

theorem DK.export {k : Kitten} (h : DK k) (hs : k.status = 0) (id : UInt32) (elits : Array UInt32)
    (except : UInt32) (hd : DistinctVars elits except) (hb : ExtLitsOK elits except)
    (hne : ∃ t, t < elits.size ∧ elits[t]! ≠ except) :
    DK (k.kittenClauseWithIdAndException id elits except hd hb) ∧
      (k.kittenClauseWithIdAndException id elits except hd hb).status = 0 := by
  have hN := kittenClauseWithIdAndException_new h.inv hs id elits except hd hb
  have hN' := hN
  obtain ⟨n1, n2, n3, -⟩ := hN'
  exact ⟨⟨KInv.kittenClauseWithIdAndException h.inv id elits except hd hb,
    (KSem.kittenClauseWithIdAndException h.inv h.sem id elits except hd hb).1, n1.trans h.ant,
    n2.trans h.asm, OrigQ.nonE_new hN hne h.ne⟩, n3⟩

theorem DK.setTicks {k : Kitten} (h : DK k) (d : UInt64) :
    DK (k.kittenSetTicksLimit d) ∧ (k.kittenSetTicksLimit d).status = k.status := by
  obtain ⟨-, a2, -, a4, a5, -⟩ := kittenSetTicksLimit_fields k d
  exact ⟨⟨KInv.kittenSetTicksLimit h.inv d, KSem.kittenSetTicksLimit h.sem d, a2.trans h.ant,
    a4.trans h.asm, OrigQ.kittenSetTicksLimit d h.ne⟩, a5⟩

theorem DK.solve {k : Kitten} (h : DK k) (hs : k.status = 0) (h20 : (k.kittenSolve h.inv).1 = 20) :
    DK (k.kittenSolve h.inv).2 ∧ (k.kittenSolve h.inv).2.status = 20 := by
  have F := kittenSolve_kfr k h.inv hs h.asm
  have hav := F.av
  simp only [AV, Prod.mk.injEq] at hav
  obtain ⟨S1, -, S3, -⟩ := kittenSolve_sem k h.inv h.sem
  have hf := S3 (by rw [h20]; decide)
  obtain ⟨I1, I2, -⟩ := kittenSolve_spec k h.inv
  exact ⟨⟨I1, S1, hav.1.trans h.ant, hav.2.2.2.trans h.asm, OrigQ.kittenSolve h.inv h.sem hs h.asm h.ne hf⟩,
    I2.trans h20⟩

theorem DK.core {k : Kitten} (h : DK k) (hs : k.status = 20) :
    DK (k.kittenComputeClausalCore h.inv ⟨hs, h.ant⟩).2.2 ∧
      (k.kittenComputeClausalCore h.inv ⟨hs, h.ant⟩).2.2.status = 21 ∧
      (k.kittenComputeClausalCore h.inv ⟨hs, h.ant⟩).2.2.inconsistent ≠ INVALID := by
  have hf : k.outOfResources = false := h.inv.1.status_flag (by rw [hs]; decide)
  obtain ⟨c1, c2, -, c4, -⟩ := kittenComputeClausalCore_sem k h.inv h.sem ⟨hs, h.ant⟩
  have Fr := computeClausalCore_frame h.inv (h.sem hf) ⟨hs, h.ant⟩ (h.inv.accCore ⟨hs, h.ant⟩)
  obtain ⟨-, f2, -, -, f5, -, -, -, -, -, -, f12, -⟩ := Fr
  have hinc := KSemU.inconsistent_of_20 h.inv.1 (h.sem hf) hs h.asm
  refine ⟨⟨c1, c2, ?_, ?_, OrigQ.kittenComputeClausalCore h.inv h.sem ⟨hs, h.ant⟩ h.ne⟩, c4, ?_⟩
  · show (k.computeClausalCore (h.inv.accCore ⟨hs, h.ant⟩)).2.2.antecedents = true
    rw [f12]; exact h.ant
  · show (k.computeClausalCore (h.inv.accCore ⟨hs, h.ant⟩)).2.2.assumptions = #[]
    rw [f2]; exact h.asm
  · show (k.computeClausalCore (h.inv.accCore ⟨hs, h.ant⟩)).2.2.inconsistent ≠ INVALID
    rw [f5]; exact hinc

/-- The precondition of `kitten_shrink_to_clausal_core` after a core computation: the
  inconsistent clause is learned or not empty (the original clauses are not empty). -/
theorem DK.shrinkPre {k : Kitten} (h : DK k) (hs : k.status = 21) (hinc : k.inconsistent ≠ INVALID) :
    k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0) := by
  refine ⟨hs, hinc, ?_⟩
  have hcl : IsClK k k.inconsistent.toNat := h.inv.1.inc.resolve_left hinc
  cases e : LBit k.klauses k.inconsistent.toNat
  · right; left
    obtain ⟨x, i, hi, -⟩ := h.ne _ hcl e
    intro hz
    have : csize k.klauses k.inconsistent.toNat = 0 := by
      unfold csize; unfold ksize at hz; rw [hz]; rfl
    omega
  · left; rw [isLearned_eq]; exact e

theorem DK.shrink {k : Kitten} (h : DK k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0)) :
    DK (k.kittenShrinkToClausalCore hs) ∧ (k.kittenShrinkToClausalCore hs).status = 0 := by
  have hf : k.outOfResources = false := h.inv.1.status_flag (by rw [hs.1]; decide)
  obtain ⟨i1, s1, st, -⟩ := kittenShrinkToClausalCore_sem' k h.inv h.sem hs
  have K := kittenShrinkToClausalCore_keeps h.inv (h.sem hf) hs
  obtain ⟨-, -, k3, -, -, k6⟩ := K
  exact ⟨⟨i1, s1, k3.trans h.ant, k6.trans h.asm, OrigQ.kittenShrinkToClausalCore h.inv (h.sem hf) hs h.ne⟩, st⟩

theorem DK.shuffle {k : Kitten} (h : DK k) (hs : k.status = 0) :
    DK (k.kittenShuffleClauses hs) ∧ (k.kittenShuffleClauses hs).status = 0 := by
  obtain ⟨-, a2, -, a4, a5, -⟩ := kittenShuffleClauses_arena k hs
  exact ⟨⟨KInv.kittenShuffleClauses h.inv hs, (KSem.kittenShuffleClauses h.inv h.sem hs).1, a2.trans h.ant,
    a4.trans h.asm, OrigQ.kittenShuffleClauses hs h.ne⟩, a5.trans hs⟩

/-- After a core computation: shrinking, shuffling and setting a ticks limit, `kitten_solve`
  answers 0 or 20 (`definition.c` asserts `!tmp || tmp == 20`). -/
theorem DK.round20 {k : Kitten} (h : DK k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0))
    (hs0 : (k.kittenShrinkToClausalCore hs).status = 0) (d : UInt64)
    (hi : KInv (((k.kittenShrinkToClausalCore hs).kittenShuffleClauses hs0).kittenSetTicksLimit d))
    (hn : ((((k.kittenShrinkToClausalCore hs).kittenShuffleClauses hs0).kittenSetTicksLimit d).kittenSolve
      hi).1 ≠ 0) :
    ((((k.kittenShrinkToClausalCore hs).kittenShuffleClauses hs0).kittenSetTicksLimit d).kittenSolve
      hi).1 = 20 := by
  have h10 := definition_resolve_ne_10 k h.inv h.sem hs hs0 d hi
  rcases kittenSolve_range _ hi with e | e | e
  · exact absurd e hn
  · exact absurd e h10
  · exact e

end Kitten
end LeanKissat
