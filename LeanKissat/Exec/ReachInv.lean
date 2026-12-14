import LeanKissat.Exec.ReachStep

/-!
# The search invariant of every state the API can produce

`appReach_inv`: every `AppReach` state has no previous search and, if it has no incomplete clause,
is not flagged and is consistent, satisfies `SearchInv (fun _ => False)`. For the empty model set
every model-dependent part of the invariant is trivial, so only its structural part remains.

The invariant `RI` along the API calls: flagged, inconsistent, or a literal phase (`LitPhase`) over a
base state with `ImpBase` and the structural facts `GStr` (`Stage`).
-/

namespace LeanKissat
namespace Solver
open Std.Sat

/-- The empty model set. -/
abbrev NoModel : (Nat → Bool) → Prop := fun _ => False

/-! ### One literal -/

theorem extLit_of_int (elit : Int) (h : elit ≠ 0) :
    elit.natAbs - 1 + 1 = elit.natAbs ∧ (Decidable.decide (0 < elit) = true ↔ ¬ elit < 0) := by
  refine ⟨by omega, ?_⟩
  simp only [decide_eq_true_eq]; omega

/-- `kissat_add` of a literal in range keeps the literal phase. -/
theorem add_stage {Φ : (Nat → Bool) → Prop} {base s : Solver} {P : List (Literal Nat)} (hst : Stage Φ base s P)
    (hs0 : s.nSearches = 0) (elit : Int) (h0 : elit ≠ 0) (hv : elit.natAbs ≤ EXTERNAL_MAX_VAR) :
    ∃ base1 P1, Stage Φ base1 (s.addP elit) P1 := by
  have hv' : elit.natAbs ≤ 2 ^ 30 - 1 := by rw [EXTERNAL_MAX_VAR_eq] at hv; exact hv
  obtain ⟨base1, e1, ⟨b1, g1, h1⟩, i1, -⟩ := importLiteral_stage hst elit (by omega) hv'
  rw [add_eq s elit hs0 h0 hv]
  let l : Literal Nat := (elit.natAbs - 1, Decidable.decide (0 < elit))
  obtain ⟨k1, k2⟩ := extLit_of_int elit h0
  have hi : base1.Imported (l.1 + 1) := by show base1.Imported (elit.natAbs - 1 + 1); rw [k1]; exact i1
  have hc : (s.importLiteral elit).1 = base1.cnfLit l := by
    rw [e1]
    show _ = if Decidable.decide (0 < elit) = true then base1.importLit.get! (elit.natAbs - 1 + 1)
      else NOT (base1.importLit.get! (elit.natAbs - 1 + 1))
    rw [k1]
    by_cases hn : elit < 0
    · rw [ite_eq_left hn, ite_eq_right (fun h => k2.mp h hn)]
    · rw [ite_eq_right hn, ite_eq_left (k2.mpr hn)]
  rw [hc]
  exact ⟨base1, l :: P, b1, g1, h1.markStepG b1 g1.imp g1.marksSize l hi⟩

/-- The implication hypothesis of `addClauseEnd_specG` is trivial for the empty model set. -/
theorem implied_noModel (c : List Lit) : Implied NoModel c := fun _ h => absurd h id

/-- `kissat_add (solver, 0)`: the clause is added, or the state becomes inconsistent or flagged. -/
theorem addEnd_stage {base s : Solver} {P : List (Literal Nat)} (hst : Stage NoModel base s P) :
    s.addClauseEndP.inconsistent = true ∨ Flagged s.addClauseEndP ∨ Stage NoModel s.addClauseEndP s.addClauseEndP [] := by
  obtain ⟨hb, hs, hP⟩ := hst
  have hP' : LitPhase base s (CNF.Clause.ofLiterals P.reverse).literals.reverse := by
    rw [CNF.Clause.literals_ofLiterals, List.reverse_reverse]; exact hP
  obtain ⟨-, -, o⟩ := addClauseEnd_specG hb hs.as hP' (fun _ _ => implied_noModel _)
  rcases o with ⟨hi, -⟩ | ⟨hf, -⟩ | ⟨g1, -, -, g4, g5⟩
  · exact Or.inl hi
  · exact Or.inr (Or.inl hf)
  · have hk : HK s.addClauseEndP = HK base := by
      rw [addClauseEnd_hk]; rw [hP.cfr]; rfl
    exact Or.inr (Or.inr ⟨g1, hs.of_flg g5 (g4.trans hP.sz) hk, LitPhase.init g1⟩)

/-! ### Limits -/

theorem stage_limits {Φ : (Nat → Bool) → Prop} {base s : Solver} {P : List (Literal Nat)} (hst : Stage Φ base s P)
    (L1 : Limited) (L2 : Limits) :
    Stage Φ { base with limited := L1, limits := L2 } { s with limited := L1, limits := L2 } P := by
  obtain ⟨hb, hs, hP⟩ := hst
  obtain ⟨M, C, a, b, c, rfl⟩ : ∃ M C a b c, s = cfrU base M C a b c := ⟨_, _, _, _, _, hP.cfr⟩
  have hA : AFr ({ base with limited := L1, limits := L2 } : Solver) base := by afr_rfl
  have hact : ActInv ({ base with limited := L1, limits := L2 } : Solver) := ActInv.of_key (s := base) rfl hb.search.act
  refine ⟨hb.of_afr hA rfl hact (by sz_rfl), hs.of_flg rfl (by sz_rfl) rfl, ?_⟩
  exact hP.rebase (MapExt.of_eq rfl rfl) rfl rfl rfl rfl

/-! ### The initial states -/

theorem increaseSize_keys (s : Solver) (ns : UInt32) :
    (s.increaseSize ns).importLit = s.importLit ∧ (s.increaseSize ns).importBits = s.importBits ∧
    (s.increaseSize ns).exportMap = s.exportMap ∧ (s.increaseSize ns).vars = s.vars ∧
    (s.increaseSize ns).options = s.options := by
  unfold increaseSize; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem reserveActivate_hk (n : Nat) : ∀ (s : Solver) (idx : Nat), HK (s.reserveActivateP idx n) = HK s := by
  intro s idx
  fun_induction reserveActivateP s idx n with
  | case1 s idx h ih => rw [ih, activateLiteral_hk]
  | case2 s idx h => rfl

/-- The size and the heap capacity after `kissat_init` and `kissat_reserve (n)`. -/
theorem init_reserve_size (o : Options) (n : Nat) (hn : n < 2 ^ 30) :
    ((Solver.init o).reserveP n).size.toNat = n ∧ HK ((Solver.init o).reserveP n) ≤ n := by
  rw [reserve_ok _ n hn]
  generalize hs0 : Solver.init o = s0
  have hn' : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have h1 : (s0.increaseSize (UInt32.ofNat n)).size.toNat = n ∧ HK (s0.increaseSize (UInt32.ofNat n)) ≤ n := by
    by_cases h0 : n = 0
    · subst h0
      have e : s0.increaseSize (UInt32.ofNat 0) = s0 := by
        unfold increaseSize; rw [ite_eq_left (by rw [← hs0]; exact UInt32.zero_le)]
      rw [e, ← hs0]; exact ⟨rfl, Nat.le_refl _⟩
    · rw [increaseSize_grown _ _ (by rw [hn', ← hs0]; show 0 < n; omega)]
      have hh : s0.scores = {} := by rw [← hs0]; rfl
      obtain ⟨r1, -⟩ := Heap.resize_grow s0.scores (UInt32.ofNat n).toNat (by rw [hh, hn']; show 0 < n; omega)
        (by rw [hh]; exact Nat.le_refl _)
      refine ⟨hn', ?_⟩
      show (s0.scores.resize (UInt32.ofNat n).toNat).size ≤ n
      rw [r1, hn']; exact Nat.le_refl _
  obtain ⟨k1, k2, k3, k4, k5⟩ := increaseSize_keys s0 (UInt32.ofNat n)
  dsimp only
  generalize s0.increaseSize (UInt32.ofNat n) = s1 at h1 k1 k2 k3 k4 k5
  split
  · rename_i ht
    have ht' : s1.options.tumble = 0 := by simpa using ht
    obtain ⟨-, -, m3⟩ := reserveImport_spec n hn s1 1 (by omega) (by omega)
      ⟨fun _ => ⟨by rw [k1, ← hs0]; rfl, by rw [k2, ← hs0]; rfl⟩, fun h => by omega, fun e h1 h2 => by omega,
        fun v h => by omega, by rw [k3, ← hs0]; rfl⟩
      (by rw [k4, ← hs0]; rfl) (by omega) ht'
    have hsz3 := reserveActivate_sz n (s1.reserveImport 1 n) 0
    refine ⟨by rw [hsz3.size, m3.size]; exact h1.1, ?_⟩
    rw [reserveActivate_hk]
    show (s1.reserveImport 1 n).scores.size ≤ n
    rw [m3.scores]; exact h1.2
  · exact h1

theorem init_reserve_zero (o : Options) : (Solver.init o).reserveP 0 = Solver.init o := by
  rw [reserve_ok _ 0 (by decide)]
  have e : (Solver.init o).increaseSize (UInt32.ofNat 0) = Solver.init o := by
    unfold increaseSize; rw [ite_eq_left (by exact UInt32.zero_le)]
  dsimp only
  rw [e]
  split
  · rw [reserveImport, ite_eq_right (by omega), reserveActivateP, ite_eq_right (by omega)]
  · rfl

theorem reserved_gstr {opts : Options} {k n : Nat} {s : Solver} (hr : Reserved s opts k) (hcap : CapOK n s)
    (hsz : s.size.toNat = n) (hk : HK s ≤ n) (hkn : k ≤ n) : GStr s := by
  have hn := hcap.small
  have hcnt : s.nImp (2 ^ 30 - 1) = k := by
    unfold nImp
    rw [← countP_interval k (2 ^ 30 - 1) (by omega)]
    apply List.countP_congr
    intro e _
    have : s.impB e = true ↔ 1 ≤ e ∧ e ≤ k := by
      rw [impB_iff]; exact ⟨hr.range e, fun ⟨h1, h2⟩ => hr.all e h1 h2⟩
    simp [this]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hr.vars, hsz]; exact hkn, hr.imp, hr.bsize,
    fun e he => ⟨(hr.range e he).1, by have := (hr.range e he).2; omega⟩, hr.bits, by rw [hr.vars, hcnt]⟩ <;>
    rw [hsz]
  · exact hcap.values
  · exact hcap.aLevel
  · exact hcap.aReason
  · exact hcap.aBits
  · exact hcap.watches
  · exact hcap.marks
  · exact hcap.flags
  · exact hcap.qprev
  · exact hcap.qnext
  · exact hcap.hpos
  · exact hk

/-- The literal phase starts after `kissat_init` and `kissat_reserve (n)`. -/
theorem init_reserve_stage (o : Options) (n : Nat) (hn : n < 2 ^ 30) :
    Stage NoModel ((Solver.init o.clamp).reserveP n) ((Solver.init o.clamp).reserveP n) [] := by
  have hu0 : ((Solver.init o.clamp).reserveP n).units.size = 0 := by rw [reserve_units]; rfl
  obtain ⟨hsz, hk⟩ := init_reserve_size o.clamp n hn
  have key : ∀ k, Reserved ((Solver.init o.clamp).reserveP n) o.clamp k → CapOK n ((Solver.init o.clamp).reserveP n) →
      k ≤ n → Stage NoModel ((Solver.init o.clamp).reserveP n) ((Solver.init o.clamp).reserveP n) [] := by
    intro k hr hcap hkn
    have hb : ImpBase NoModel ((Solver.init o.clamp).reserveP n) :=
      reserved_impBase hr hu0 ⟨o, rfl⟩ (hcap.capS hsz (by rw [hr.vars]; exact hkn) hk)
    exact ⟨hb, reserved_gstr hr hcap hsz hk hkn, LitPhase.init hb⟩
  by_cases ht : o.clamp.tumble = 0
  · obtain ⟨hr, hcap, -, -⟩ := init_reserve_spec o.clamp n hn ht
    exact key n hr hcap (Nat.le_refl _)
  · obtain ⟨hr, hcap, -, -⟩ := init_reserve_lazy o.clamp n hn ht
    exact key 0 hr hcap (Nat.zero_le _)

/-! ### The invariant along the API calls -/

/-- The invariant of the states reachable through the API. -/
def RI (s : Solver) : Prop :=
  s.nSearches = 0 ∧ (Flagged s ∨ s.inconsistent = true ∨ ∃ base P, Stage NoModel base s P)

theorem RI.initReserve (o : Options) (n : Nat) : RI ((Solver.init o.clamp).reserveP n) := by
  refine ⟨by rw [PKey.searches (reserve_pk _ _)]; rfl, ?_⟩
  by_cases hbig : n > EXTERNAL_MAX_VAR
  · left
    have e : (Solver.init o.clamp).reserveP n = { Solver.init o.clamp with outOfResources := true } := by
      unfold reserveP; rw [ite_eq_left hbig]
    rw [e]; exact Or.inr (Or.inl rfl)
  · have hn : n < 2 ^ 30 := by rw [EXTERNAL_MAX_VAR_eq] at hbig; omega
    exact Or.inr (Or.inr ⟨_, [], init_reserve_stage o n hn⟩)

theorem RI.init (o : Options) : RI (Solver.init o.clamp) := by
  have := RI.initReserve o 0
  rw [init_reserve_zero] at this
  exact this

theorem RI.add {s : Solver} (h : RI s) (elit : Int) : RI (s.addP elit) := by
  refine ⟨by rw [PKey.searches (add_pk s elit)]; exact h.1, ?_⟩
  rcases h.2 with hf | hi | ⟨base, P, hst⟩
  · exact Or.inl ((add_bad s elit (Or.inr hf)).2 hf)
  · exact Or.inr (Or.inl ((add_bad s elit (Or.inl hi)).1.trans hi))
  by_cases h0 : elit = 0
  · subst h0
    rw [add_zero s h.1]
    rcases addEnd_stage hst with hi | hf | hst'
    · exact Or.inr (Or.inl hi)
    · exact Or.inl hf
    · exact Or.inr (Or.inr ⟨_, _, hst'⟩)
  by_cases hbig : elit.natAbs > EXTERNAL_MAX_VAR
  · left
    have e : s.addP elit = { s with outOfResources := true } := by
      unfold Solver.addP
      rw [ite_eq_right (by simp [h.1]), ite_eq_right (by simpa using h0), ite_eq_left hbig]
    rw [e]; exact Or.inr (Or.inl rfl)
  obtain ⟨base1, P1, hst1⟩ := add_stage hst h.1 elit h0 (by omega)
  exact Or.inr (Or.inr ⟨base1, P1, hst1⟩)

theorem RI.limits {s : Solver} (h : RI s) (L1 : Limited) (L2 : Limits) :
    RI { s with limited := L1, limits := L2 } := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hf | hi | ⟨base, P, hst⟩
  · exact Or.inl hf
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨_, P, stage_limits hst L1 L2⟩)

/-- A literal phase with an empty clause buffer satisfies the search invariant. -/
theorem Stage.searchInv {base s : Solver} {P : List (Literal Nat)} (hst : Stage NoModel base s P)
    (hc : s.clause.size = 0) : SearchInv NoModel s := by
  obtain ⟨hb, -, hP⟩ := hst
  have hS := hP.same
  have hv : s.clause.view = [] := by apply List.eq_nil_of_length_eq_zero; simp [hc]
  refine ⟨hS.sinv hb.search.inv, fun d hd => ?_, fun i b hb' => ?_, hc, fun _ h => h.elim (fun _ hβ => hβ),
    ?_, hb.search.imp.flg hP.flg, ⟨fun j => ?_, ?_⟩, ?_, hP.act hb.search.act, hP.xinv hb.search.x,
    by rw [hS.levels]; exact hb.search.levelsEmpty, by rw [hS.shrinkable]; exact hb.search.shrinkEmpty, by rw [hS.analyzed]; exact hb.search.anaEmpty,
    hP.cap hb⟩
  · unfold InvS; rw [hS.invSAt, hS.propagate]; exact hb.search.invS d ((hS.inDB d).mp hd)
  · unfold abit abits; rw [hS.asg]; exact hb.search.clean i b hb'
  · rw [Flg.watching hP.flg]; exact hb.search.watching
  · exact Classical.byContradiction fun hj => by
      obtain ⟨x, hx, -⟩ := hP.m2 j hj
      rw [hv] at hx; simp at hx
  · rw [Flg.vars hP.flg, hP.msize]; exact hb.search.marks.2
  · have e := hP.cfr
    exact hb.search.ll.congr (by rw [e]) (by unfold refsL; rw [hS.arena])

/-- A literal phase is on the root level with a propagated trail. -/
theorem Stage.root {Φ : (Nat → Bool) → Prop} {base s : Solver} {P : List (Literal Nat)} (hst : Stage Φ base s P) :
    s.level = 0 ∧ s.propagate = s.trailL.length ∧ s.firstReducible = INVALID_REF := by
  obtain ⟨hb, -, hP⟩ := hst
  have hS := hP.same
  exact ⟨by rw [hS.level]; exact hb.level, by rw [hS.propagate, hb.prop]; unfold trailL; rw [hS.asg],
    by rw [hP.cfr]; exact hb.fr⟩

theorem RI.final {s : Solver} (h : RI s) :
    s.nSearches = 0 ∧ (s.clause.size = 0 → ¬ Flagged s → s.inconsistent = false →
      SearchInv NoModel s ∧ s.level = 0 ∧ s.propagate = s.trailL.length ∧ s.firstReducible = INVALID_REF) := by
  refine ⟨h.1, fun hc hnf hni => ?_⟩
  rcases h.2 with hf | hi | ⟨base, P, hst⟩
  · exact absurd hf hnf
  · rw [hni] at hi; exact absurd hi (by decide)
  · exact ⟨hst.searchInv hc, hst.root⟩

end Solver

theorem appReach_ri {s : Solver} (h : AppReach s) : Solver.RI s := by
  induction h with
  | init o => exact Solver.RI.init o
  | initReserve o n => exact Solver.RI.initReserve o n
  | add lit _ ih => exact ih.add lit
  | conflictLimit n _ ih => exact ih.limits _ _
  | decisionLimit n _ ih => exact ih.limits _ _

/-- Every state the API can produce has no previous search and, without an incomplete clause, if
  it is neither flagged nor inconsistent, satisfies the search invariant for the empty model set and
  is on the root level with a propagated trail. -/
theorem appReach_inv {s : Solver} (h : AppReach s) :
    s.nSearches = 0 ∧
    (s.clause.size = 0 → ¬ Solver.Flagged s → s.inconsistent = false → Solver.SearchInv (fun _ => False) s ∧
      s.level = 0 ∧ s.propagate = s.trailL.length ∧ s.firstReducible = INVALID_REF) :=
  (appReach_ri h).final

namespace Solver
open Std.Sat

/-! ### The preconditions of the API calls -/

/-- `kissat_reserve` on the initial state: no variable is active, so the queue invariant holds
  for the activation loop. -/
theorem init_reservePre (opts : Options) (n : Nat) : ReservePre (Solver.init opts) n := by
  intro hm ht
  have hn : n < 2 ^ 30 := by rw [EXTERNAL_MAX_VAR_eq] at hm; omega
  have G := increaseSize_empty (Solver.init opts) n hn rfl rfl rfl rfl rfl rfl rfl
  have hEM1 : ((Solver.init opts).increaseSize (UInt32.ofNat n)).exportMap = (Solver.init opts).exportMap := by
    unfold increaseSize; dsimp only; split <;> rfl
  generalize (Solver.init opts).increaseSize (UInt32.ofNat n) = s1 at G hEM1 ht ⊢
  obtain ⟨-, m2, m3⟩ := reserveImport_spec n hn s1 1 (by omega) (by omega)
    ⟨fun _ => ⟨by rw [G.importLit]; rfl, by rw [G.importBits]; rfl⟩, fun h => by omega, fun e h1 h2 => by omega,
      fun v h => by omega, by rw [hEM1]; rfl⟩
    (by rw [G.vars]; rfl) G.size ht
  generalize s1.reserveImport 1 n = s2 at m2 m3 ⊢
  have hna : ∀ v, actF s2.flags v = false := by
    intro v; unfold actF; rw [m3.flags, G.flags]; rfl
  have hna' : ∀ v, ((s2.flags.get! v &&& VarFlags.active) != 0) = false := hna
  refine ⟨⟨⟨?_, fun v hv => absurd hv (by rw [hna']; simp)⟩, by omega, by rw [m2, m3.flags]; exact G.flagsSize⟩,
    by omega⟩
  rw [m2, m3.queue]; exact G.ql _ (fun i _ => hna i)

/-- The clause activation of `kissat_add (solver, 0)` in a literal phase gets the queue invariant
  and the imported literals of the clause. -/
theorem Stage.bodyPre {base s : Solver} {P : List (Literal Nat)} (hst : Stage NoModel base s P) : BodyPre s := by
  obtain ⟨hb, hs, hP⟩ := hst
  intro _ _ _ _
  obtain ⟨-, hv, -, -, -, -⟩ := hP.eqs
  have ha : ActInv s := hP.act hb.search.act
  refine ⟨⟨⟨ha.dec.ql, ha.core.bound⟩, by rw [hv]; have := hs.vars_le; omega, ha.core.fsize⟩, fun x hx => ?_,
    fun ha' hc h1 _ => ?_⟩
  rotate_left
  · rw [activateLiterals_eqP] at h1 ⊢
    exact activated_unit_pre hb hs.as hP (implied_noModel _) h1
  have hx' : x ∈ s.clause.view := by
    rw [← U32Vec.toList_eq_view]; unfold U32Vec.toList; exact Array.mem_toList_iff.mpr hx
  obtain ⟨l, hl, rfl⟩ := hP.buf x hx'
  have := cnfLit_valid hb.search.imp (hP.imp l hl)
  unfold ValidLit at this; rw [hv]; exact this

theorem addPre_reach {s : Solver} (h : AppReach s) (elit : Int) : elit = 0 → s.nSearches = 0 → BodyPre s := by
  intro _ _ hi hf hs ht
  rcases (appReach_ri h).2 with hfl | hinc | ⟨base, P, hst⟩
  · exfalso; rcases hfl with e | e | e <;> simp [e] at hf
  · rw [hi] at hinc; exact absurd hinc (by decide)
  · exact hst.bodyPre hi hf hs ht

end Solver

end LeanKissat
