import LeanKissat.Proofs.ProbeSpec
import LeanKissat.Proofs.PropCert
import LeanKissat.Proofs.CallGEq

/-!
# The certificates of substitution (B13)

The code hooks `SubstHooks` of `Search/Substitute.lean`. The propagations of the units of
substitution (`assign_and_propagate_units`) run on states with the search invariant, either the
state itself (the first round, with large watches) or the state without its large clauses
(`sh`, binary watches only, where propagation does not read the arena: `propPre_arena`). The
reachable states of the units loop (`UnitsReach`) carry the invariants of
`substituteUnitsLoop_spec` (`unitsReachG_inv`), which bound the trail (`propPre_of_sinv`).
The first round always runs (`substituterounds ≥ 1`, `ksC_rounds`), so `Ke` only holds after a
round (`krC_last`).
-/

namespace LeanKissat
namespace Solver

section Units
variable {Φ : (Nat → Bool) → Prop}

/-- The states of the units loop on the model (`UnitsReach` without certificates). -/
inductive UnitsReachG (units : Array Lit) : Nat → Solver → Nat → Solver → Prop
  | here (i : Nat) (s : Solver) : UnitsReachG units i s i s
  | skip {i : Nat} {s : Solver} {j : Nat} {t : Solver} (hc : s.inconsistent = false)
      (hv : vPos (s.value units[i]!) = true) :
      UnitsReachG units i s j t → UnitsReachG units (i + 1) s j t
  | prop {i : Nat} {s : Solver} {j : Nat} {t : Solver} (hc : s.inconsistent = false)
      (hp : vPos (s.value units[i]!) = false) (hn : vNeg (s.value units[i]!) = false) :
      UnitsReachG units i ((s.learnedUnit units[i]!).probingPropagateG none false).1 j t →
      UnitsReachG units (i + 1) s j t

theorem UnitsReach.toG {units : Array Lit} {i : Nat} {s : Solver} {j : Nat} {t : Solver}
    (r : UnitsReach units i s j t) : UnitsReachG units i s j t := by
  induction r with
  | here i s => exact .here i s
  | skip hc hv _ ih => exact .skip hc hv ih
  | prop hc hp hn h _ ih =>
    rw [probingPropagate_eqG _ _ _ h] at ih
    exact .prop hc hp hn ih

theorem UnitsReachG.incons {units : Array Lit} {i : Nat} {s : Solver} {j : Nat} {t : Solver}
    (r : UnitsReachG units i s j t) (h : s.inconsistent = true) : t = s := by
  cases r with
  | here => rfl
  | skip hc => rw [hc] at h; cases h
  | prop hc => rw [hc] at h; cases h

theorem UnitsReachG.le {units : Array Lit} {i : Nat} {s : Solver} {j : Nat} {t : Solver}
    (r : UnitsReachG units i s j t) : j ≤ i := by
  induction r with
  | here => exact Nat.le_refl _
  | skip _ _ _ ih => omega
  | prop _ _ _ _ ih => omega

theorem unassigned_of_vals {s : Solver} (hc : s.Core) {x : Lit} (hp : vPos (s.value x) = false)
    (hn : vNeg (s.value x) = false) : ¬ s.IsTrue x ∧ ¬ s.IsFalse x :=
  ⟨fun h => by (rw [(vpos_val hc x).mpr h] at hp; cases hp), fun h => by (rw [(vneg_val hc x).mpr h] at hn; cases hn)⟩

/-- The consistent states of the units loop keep the invariants of `substituteUnitsLoop_spec`. -/
theorem unitsReachG_inv {units : Array Lit} {i : Nat} {s : Solver} {j : Nat} {t : Solver}
    (r : UnitsReachG units i s j t) : SearchInv Φ s → s.level = 0 → s.propagate = s.trailL.length →
    UnitsOK' Φ s units i → t.inconsistent = false →
    SearchInv Φ t ∧ t.level = 0 ∧ t.propagate = t.trailL.length ∧ UnitsOK' Φ t units j := by
  induction r with
  | here => intro hS hl hp hU _; exact ⟨hS, hl, hp, hU⟩
  | skip _ _ _ ih => intro hS hl hp hU ht; exact ih hS hl hp (fun k hk => hU k (by omega)) ht
  | @prop i s j t _ hpos hneg r ih =>
    intro hS hl hp hU ht
    obtain ⟨u1, u2, u3⟩ := hU i (Nat.lt_succ_self _)
    have hc := hS.inv.core
    have hun := unassigned_of_vals hc hpos hneg
    obtain ⟨l1, -⟩ := learnedUnit_spec hS u2 hun u3 u1
    obtain ⟨f1, f2, -, -⟩ := learnedUnit_frame (s := s) units[i]!
    obtain ⟨p1, p2⟩ := ppNF_spec l1 (by rw [f1, hl])
    have hN1 : NSame s.flags s.asg (s.learnedUnit units[i]!).flags (s.learnedUnit units[i]!).asg s.vars.toNat :=
      (actF_solverAssign hS.act.core hc u2 hun u3 s.probing 0 false UNIT_REASON).2
    generalize hR : (s.learnedUnit units[i]!).probingPropagateG none false = R at p1 p2 r ih
    obtain ⟨q, c⟩ := R
    simp only at p1 p2 r ih
    cases c with
    | some c =>
      have hq := (p2 (by simp)).1
      rw [r.incons hq, hq] at ht; cases ht
    | none =>
      obtain ⟨q1, q2, -, q4, q5, -, -, q8, -, -⟩ := p1 rfl
      have hvr : q.vars = s.vars := by rw [q5, f2]
      refine ih q1 q4 q2 (fun k hk => ?_) ht
      obtain ⟨a1, a2, a3⟩ := hU k (by omega)
      refine ⟨a1, ?_, ?_⟩
      · unfold ValidLit at a2 ⊢; rw [hvr]; exact a2
      · have hv : (IDX units[k]!).toNat < s.vars.toNat := a2
        rw [q8 _ (by rw [f2]; exact hv), hN1 _ hv]; exact a3

/-- The certificate of the units loop from a state with the search invariant. -/
theorem unitsPre_of_sinv {units : Array Lit} {i : Nat} {s : Solver} (hS : SearchInv Φ s) (hl : s.level = 0)
    (hp : s.propagate = s.trailL.length) (hU : UnitsOK' Φ s units i) : UnitsPre units i s := by
  intro j t r hc hpos hneg
  obtain ⟨t1, -, -, t4⟩ := unitsReachG_inv r.toG hS hl hp hU hc
  obtain ⟨u1, u2, u3⟩ := t4 j (Nat.lt_succ_self _)
  obtain ⟨l1, -⟩ := learnedUnit_spec t1 u2 (unassigned_of_vals t1.inv.core hpos hneg) u3 u1
  exact propPre_of_sinv l1.inv l1.invS

theorem unitsPre_incons {units : Array Lit} {i : Nat} {s : Solver} (h : s.inconsistent = true) :
    UnitsPre units i s := by
  intro j t r hc
  rw [r.toG.incons h, h] at hc; cases hc

/-! ### Binary watches only -/

/-- With binary watches only, the propagation loop visits the same states for any arena. -/
theorem propReach_arena {n : Nat} (hn : n % 2 = 0) (ig : Option Ref) (A' : Arena) {s : Solver} {i : Nat}
    {t : Solver} {j : Nat} (r : PropReach ig s i t j) :
    AllBin s n → TrailV s.asg n → s.delayed.size = 0 →
    PropReach ig { s with arena := A' } i { t with arena := A' } j := by
  induction r with
  | here s i => intro _ _ _; exact .here _ _
  | @step s i t j hi hnone r ih =>
    intro hb ht hd
    have hl : (NOT (s.asg.trail.get! i)).toNat < n := not_lt_even hn (trail_get_lt ht hi)
    obtain ⟨e1, e2, e3, e4, e5⟩ := propagateLiteral_arena s hb ht hd ig false (s.asg.trail.get! i) hl A'
    have ha : ({ s with arena := A' }.propagateLiteral ig false (s.asg.trail.get! i)).1.arena = A' := by
      have := (propagateLiteral_arena { s with arena := A' } hb ht hd ig false (s.asg.trail.get! i) hl A').2.1
      rw [this]
    have ih' := ih e3 e4 e5
    rw [e2, upd_arena_twice, upd_arena_self ha] at ih'
    exact .step (s := { s with arena := A' }) hi (by rw [← e1]; exact hnone) ih'

/-- The certificate of the propagation with binary watches only does not depend on the arena. -/
theorem propPre_arena {n : Nat} (hn : n % 2 = 0) {ig : Option Ref} {s : Solver} (hb : AllBin s n)
    (ht : TrailV s.asg n) (hd : s.delayed.size = 0) (A' : Arena) (h : PropPre ig { s with arena := A' }) :
    PropPre ig s := by
  intro t j r
  have r' : PropReach ig { ({ s with arena := A' } : Solver) with ticks := 0 } ({ s with arena := A' } : Solver).propagate
      { t with arena := A' } j := propReach_arena hn ig A' r hb ht hd
  have := h _ _ r'
  exact ⟨this.1, this.2⟩

theorem learnedUnit_bin {s : Solver} {n : Nat} (hb : AllBin s n) (ht : TrailV s.asg n) (hd : s.delayed.size = 0)
    {x : Lit} (hx : x.toNat < n) :
    AllBin (s.learnedUnit x) n ∧ TrailV (s.learnedUnit x).asg n ∧ (s.learnedUnit x).delayed.size = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj; show WAllBin (s.assign s.probing 0 false x UNIT_REASON).watches[j]! n
    rw [assign_watches]; exact hb j hj
  · show TrailV (s.assign s.probing 0 false x UNIT_REASON).asg n
    rw [assign_asg_eq]; exact ht.assign _ _ _ hx _
  · show (s.assign s.probing 0 false x UNIT_REASON).delayed.size = 0
    unfold Solver.assign; split
    · rw [show (s.markFixedLiteral x).delayed = s.delayed from (markFixedLiteral_same s _).delayed]; exact hd
    · exact hd

/-- With binary watches only, the units loop visits the same states for any arena. -/
theorem unitsReachG_arena {units : Array Lit} {n : Nat} (hn : n % 2 = 0) (A' : Arena) {i : Nat} {s : Solver}
    {j : Nat} {t : Solver} (r : UnitsReachG units i s j t) :
    AllBin s n → TrailV s.asg n → s.delayed.size = 0 → (∀ k < i, units[k]!.toNat < n) →
    UnitsReachG units i { s with arena := A' } j { t with arena := A' } ∧ t.arena = s.arena ∧ AllBin t n ∧
      TrailV t.asg n ∧ t.delayed.size = 0 := by
  induction r with
  | here i s => intro hb ht hd _; exact ⟨.here _ _, rfl, hb, ht, hd⟩
  | skip hc hv _ ih =>
    intro hb ht hd hu
    obtain ⟨r', e⟩ := ih hb ht hd (fun k hk => hu k (by omega))
    exact ⟨.skip hc hv r', e⟩
  | @prop i s j t hc hpos hneg _ ih =>
    intro hb ht hd hu
    obtain ⟨hbL, htL, hdL⟩ := learnedUnit_bin hb ht hd (hu i (Nat.lt_succ_self _))
    obtain ⟨-, q2, q3, q4, q5⟩ := probingPropagate_arena (s.learnedUnit units[i]!) hn hbL htL hdL none false A'
    have har : ({ s.learnedUnit units[i]! with arena := A' }.probingPropagateG none false).1.arena = A' := by
      have := (probingPropagate_arena { s.learnedUnit units[i]! with arena := A' } hn hbL htL hdL none false A').2.1
      rw [this]
    have hLa : (s.learnedUnit units[i]!).arena = s.arena := assign_arena _ _ _ _ _ _
    obtain ⟨r', e1, e2⟩ := ih q3 q4 q5 (fun k hk => hu k (by omega))
    refine ⟨.prop hc hpos hneg ?_, ?_, e2⟩
    · rw [learnedUnit_arena s units[i]! A']
      rw [q2, upd_arena_twice, upd_arena_self har] at r'
      exact r'
    · rw [e1, q2, ← hLa]

/-- The certificate of the units loop with binary watches only, from the search invariant of the
  state without its large clauses (the hypotheses of `units_B`). -/
theorem unitsPre_of_sh {s : Solver} (hY : SearchInv Φ (sh s)) (hb : AllBin s (2 * s.vars.toNat)) (hl : s.level = 0)
    (hp : s.propagate = s.trailL.length) (units : Array Lit) (k : Nat) (hU : UnitsOK' Φ (sh s) units k)
    (hk : ∀ j < k, units[j]!.toNat < 2 * s.vars.toNat) : UnitsPre units k s := by
  intro j t r hc hpos hneg
  have hn : (2 * s.vars.toNat) % 2 = 0 := by omega
  have ht : TrailV s.asg (2 * s.vars.toNat) := trailV_of (Y := sh s) hY.inv
  have hd : s.delayed.size = 0 := hY.inv.ws.delayed
  have rG := r.toG
  have hjk := rG.le
  obtain ⟨r', ea, hbt, htt, hdt⟩ := unitsReachG_arena hn (gAll s.arena) rG hb ht hd hk
  have hsh : ({ t with arena := gAll s.arena } : Solver) = sh t := by unfold sh; rw [ea]
  rw [hsh] at r'
  obtain ⟨t1, -, -, t4⟩ := unitsReachG_inv r' hY hl hp hU hc
  obtain ⟨u1, u2, u3⟩ := t4 j (Nat.lt_succ_self _)
  obtain ⟨l1, -⟩ := learnedUnit_spec t1 u2 (unassigned_of_vals t1.inv.core hpos hneg) u3 u1
  have hP := propPre_of_sinv l1.inv l1.invS
  rw [show sh t = { t with arena := gAll t.arena } from rfl, learnedUnit_arena] at hP
  obtain ⟨hbL, htL, hdL⟩ := learnedUnit_bin hbt htt hdt (hk j (by omega))
  exact propPre_arena hn hbL htL hdL _ hP

end Units

section Round
variable {Φ : (Nat → Bool) → Prop}

theorem drSearch_eq (s : Solver) : s.drSearch = drRoots s (4 * (2 * s.vars.toNat) +
    2 * s.watches.foldl (fun n ws => n + ws.size) 0 + 2) 0 (dInit (2 * s.vars.toNat)) := by
  unfold drSearch; dsimp only; rw [dInit_eq]

/-- The certificate of `determine_representatives` with large watches (as `dr_W`). -/
theorem drPre_W {s : Solver} (hS : SearchInv Φ s) (hl : s.level = 0) (hp : s.propagate = s.trailL.length) :
    DRPre s := by
  have hG := gHyp_of hS.inv.ws hS.act.core
  have hdb : ∀ x y, s.BinWatched x y → Implied Φ [x, y] := fun x y h => hS.inv.db [x, y] (Or.inr ⟨x, y, h, rfl⟩)
  obtain ⟨u1, -, -⟩ := drRoots_res hG hdb (4 * (2 * s.vars.toNat) + 2 * s.watches.foldl (fun n ws => n + ws.size) 0 + 2)
  unfold DRPre
  rw [drSearch_eq]
  generalize drRoots s (4 * (2 * s.vars.toNat) + 2 * s.watches.foldl (fun n ws => n + ws.size) 0 + 2) 0
    (dInit (2 * s.vars.toNat)) = d at u1 ⊢
  intro _
  have hfr : SFr (ADD! s substitute_ticks d.ticks) s := by sf_rfl
  exact unitsPre_of_sinv (hfr.searchInv hS) hl hp (uok_units u1 rfl (fun _ _ => rfl))

/-- The certificate of `determine_representatives` with binary watches only (as `dr_B`). -/
theorem drPre_B {s : Solver} (hB : BSt Φ s) : DRPre s := by
  have hY := hB.shd
  have hG' := gHyp_of hY.inv.ws hY.act.core
  have hG : GHyp s (2 * s.vars.toNat) := ⟨hG'.words, hG'.sym, hG'.lt, hG'.act, hG'.small, hG'.even⟩
  have hdb : ∀ x y, s.BinWatched x y → Implied Φ [x, y] := fun x y h => hY.inv.db [x, y] (Or.inr ⟨x, y, h, rfl⟩)
  obtain ⟨u1, -, -⟩ := drRoots_res hG hdb (4 * (2 * s.vars.toNat) + 2 * s.watches.foldl (fun n ws => n + ws.size) 0 + 2)
  unfold DRPre
  rw [drSearch_eq]
  generalize drRoots s (4 * (2 * s.vars.toNat) + 2 * s.watches.foldl (fun n ws => n + ws.size) 0 + 2) 0
    (dInit (2 * s.vars.toNat)) = d at u1 ⊢
  intro _
  have hfr : SFr (sh (ADD! s substitute_ticks d.ticks)) (sh s) := by sf_rfl
  have hS1 : SearchInv Φ (sh (ADD! s substitute_ticks d.ticks)) := hfr.searchInv hY
  have hU : UnitsOK' Φ (sh (ADD! s substitute_ticks d.ticks)) d.units d.units.size :=
    uok_units u1 rfl (fun _ _ => rfl)
  have hk : ∀ j < d.units.size, d.units[j]!.toNat < 2 * (ADD! s substitute_ticks d.ticks).vars.toNat := by
    intro j hj
    have hm : d.units[j]! ∈ d.units.toList := by
      rw [getElem!_pos d.units j hj]; exact Array.getElem_mem_toList hj
    exact (u1 _ hm).2.1
  exact unitsPre_of_sh hS1 hB.allBin hB.level hB.prop d.units d.units.size hU hk

/-- The certificate of the units of `substitute_binaries` (the first part of `sb_spec`). -/
theorem sbPre_core {s1 : Solver} {A : Arena} {repr : Array UInt32} (hP : S1Pre Φ s1 A)
    (hR : RepOK Φ s1 (2 * s1.vars.toNat) repr) :
    UnitsPre (sbLoop repr (2 * s1.vars.toNat) 0 s1 #[] #[]).2.1 (sbLoop repr (2 * s1.vars.toNat) 0 s1 #[] #[]).2.1.size
      (sbLoop repr (2 * s1.vars.toNat) 0 s1 #[] #[]).1 := by
  have hY := hP.shd
  have hws := hY.inv.ws
  have hn31 : 2 * s1.vars.toNat < 2 ^ 31 := by have := hws.varsBound; simp only at this; omega
  have hW : ∀ l, WordsOK (s1.watchesOf l).data.toList := hws.words
  have hBY : ∀ a b, s1.BinWatched a b → s1.BinWatched b a ∧ a.toNat < 2 * s1.vars.toNat ∧
      b.toNat < 2 * s1.vars.toNat := by
    intro a b hab
    obtain ⟨h1, h2, h3, -⟩ := hws.bin a b hab
    exact ⟨h1, validLit_lt h2, validLit_lt h3⟩
  have hB : ∀ a b, s1.BinWatched a b → a.toNat < 2 * s1.vars.toNat ∧ b.toNat < 2 * s1.vars.toNat :=
    fun a b h => (hBY a b h).2
  obtain ⟨L1, L2, L3, L4⟩ := sbLoop_spec repr (2 * s1.vars.toNat) hn31 s1 hR.lt hR.le hws.watchesSize 0 s1 #[] #[]
    (Nat.zero_le _) rfl rfl (fun m => (sbW_zero repr (fun l => (s1.watchesOf l).data.toList) m).symm)
  generalize sbLoop repr (2 * s1.vars.toNat) 0 s1 #[] #[] = L at L1 L2 L3 L4 ⊢
  obtain ⟨X, units, deleted⟩ := L
  simp only at L1 L2 L3 L4 ⊢
  obtain ⟨W, rfl⟩ : ∃ W, X = { s1 with watches := W } := ⟨_, L1⟩
  have hSBW : SBW repr (2 * s1.vars.toNat) s1 { s1 with watches := W } := L3
  have hsz : W.size = s1.watches.size := L2
  have hSI := sb_searchInv hY hP.level hP.prop hP.lay hP.refs rfl hR hsz hSBW
  have hunits : ∀ u ∈ units.toList, ∃ l o, s1.BinWatched l o ∧ rpA repr o = rpA repr l ∧ l < o ∧
      u = rpA repr l := by
    intro u hu
    rw [L4] at hu
    simp only [List.nil_append, List.mem_flatMap] at hu
    obtain ⟨l, -, hu⟩ := hu
    obtain ⟨o, ho, h1, h2, rfl⟩ := mem_kun.mp hu
    refine ⟨UInt32.ofNat l, o, ?_, h1, h2, rfl⟩
    rw [← binOthers_parse _ (hW _), mem_binOthers] at ho; exact ho
  have hUP : ∀ u ∈ units.toList, Implied Φ [u] ∧ u.toNat < 2 * s1.vars.toNat ∧
      nvF s1.flags s1.asg (IDX u).toNat = false ∧ rpA repr u = u := by
    intro u hu
    obtain ⟨l, o, hlo, he, -, rfl⟩ := hunits u hu
    obtain ⟨hl, ho⟩ := hB l o hlo
    have hI := hY.inv.db [l, o] (Or.inr ⟨l, o, hlo, rfl⟩)
    have h2 := implied_equiv hI (hR.equiv l hl) (show Equiv Φ o (rpA repr l) by rw [← he]; exact hR.equiv o ho)
    refine ⟨fun β hβ => ?_, hR.lt l hl, ?_, hR.idem l hl⟩
    · obtain ⟨x, hx, hv⟩ := h2 β hβ
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
      subst hx; exact ⟨_, by simp, hv⟩
    · by_cases e : rpA repr l = l
      · rw [e]; exact hY.act.db [l, o] (Or.inr ⟨l, o, hlo, rfl⟩) l (by simp) (hws.bin l o hlo).2.1
      · exact hR.nv l hl e
  have hU : UnitsOK' Φ (sh { s1 with watches := W }) units units.size := by
    intro j hj
    have hm : units[j]! ∈ units.toList := by rw [getElem!_pos units j hj]; exact Array.getElem_mem_toList hj
    obtain ⟨u1, u2, u3, -⟩ := hUP _ hm
    exact ⟨u1, by unfold ValidLit; rw [IDX_toNat]; simp only [sh]; omega, u3⟩
  have hk : ∀ j < units.size, units[j]!.toNat < 2 * s1.vars.toNat := by
    intro j hj
    have hm : units[j]! ∈ units.toList := by rw [getElem!_pos units j hj]; exact Array.getElem_mem_toList hj
    exact (hUP _ hm).2.1
  have hb : AllBin ({ s1 with watches := W } : Solver) (2 * s1.vars.toNat) := sb_allBin hSBW hn31 hW hB hR.lt
  exact unitsPre_of_sh (s := { s1 with watches := W }) hSI hb hP.level hP.prop units units.size hU hk

/-- The certificate of the units of `substitute_clauses` (the first part of `sC_spec`). -/
theorem scPre_core {u0 : Solver} {repr : Array UInt32} (hB : BSt Φ u0) (hRB : RepB Φ u0 (2 * u0.vars.toNat) repr)
    (hinc : u0.inconsistent = false) :
    UnitsPre (scLoop repr (u0.arena.clauseRefsFrom 0).toList u0 #[] #[]).2.1
      (scLoop repr (u0.arena.clauseRefsFrom 0).toList u0 #[] #[]).2.1.size
      (scLoop repr (u0.arena.clauseRefsFrom 0).toList u0 #[] #[]).1 := by
  rw [show (u0.arena.clauseRefsFrom 0).toList = u0.refsL by rw [Arena.clauseRefsFrom_eq0 hB.lay]; rfl]
  have L := scLoop_spec hB hRB rfl hinc u0.refsL [] u0 #[] #[] (sci_init hB rfl)
  generalize scLoop repr u0.refsL u0 #[] #[] = R at L ⊢
  obtain ⟨t, units, gl⟩ := R
  simp only at L ⊢
  cases ht : t.inconsistent
  case true => exact unitsPre_incons ht
  case false =>
    have hI := L.2 ht
    have hBt := sci_bst hB hRB rfl hI
    have hv : t.vars = u0.vars := by have := congrArg Solver.vars hI.frame; exact this
    have hU : UnitsOK' Φ (sh t) units units.size := by
      intro j hj
      have hm : units[j]! ∈ units.toList := by rw [getElem!_pos units j hj]; exact Array.getElem_mem_toList hj
      obtain ⟨u1, u2, u3, -⟩ := hI.uok _ hm
      refine ⟨u1, by unfold ValidLit; rw [IDX_toNat]; show _ < t.vars.toNat; rw [hv]; omega, ?_⟩
      show nvF t.flags t.asg _ = false; rw [hI.nvF_eq]; exact u3
    have hk : ∀ j < units.size, units[j]!.toNat < 2 * t.vars.toNat := by
      intro j hj
      have hm : units[j]! ∈ units.toList := by rw [getElem!_pos units j hj]; exact Array.getElem_mem_toList hj
      rw [hv]; exact (hI.uok _ hm).2.1
    exact unitsPre_of_sh hBt.shd hBt.allBin hBt.level hBt.prop units units.size hU hk

/-- The certificates of `substitute_binaries` and `substitute_clauses` after
  `determine_representatives` (the hypotheses of `round_after`). -/
theorem sbPre_of {s s1 : Solver} {repr : Array UInt32} {A : Arena} (hP : S1Pre Φ s1 A)
    (hD : DRes s (2 * s.vars.toNat) (rpA repr)) (hv : s1.vars = s.vars)
    (hdb : ∀ a b, s.BinWatched a b → Implied Φ [a, b]) (hsym : ∀ a b, s.BinWatched a b → s.BinWatched b a)
    (hbins : ∀ a b, s1.BinWatched a b ↔ s.BinWatched a b) (hN : NSame s.flags s.asg s1.flags s1.asg s.vars.toNat) :
    SBPre s1 repr ∧ ∀ h2 : SBPre s1 repr, SCPre (s1.substituteBinaries repr h2) repr := by
  have hY := hP.shd
  have hc1 : s1.Core := core_congr (t := s1) (v := { s1 with arena := A }) rfl rfl hY.inv.core
  have hBC : ∀ a b, s1.BinWatched a b → s1.IsFalse b → s1.IsTrue a := fun a b hab hf =>
    binComp_of (Y := { s1 with arena := A }) hY hP.level hP.prop hab hf
  have hR : RepOK Φ s1 (2 * s1.vars.toNat) repr := by
    rw [hv]; exact repOK_of rfl hD hdb hsym hbins hc1 hBC hN
  refine ⟨fun _ => sbPre_core hP hR, fun h2 hinc2 => ?_⟩
  rw [substituteBinaries_eqG] at hinc2 ⊢
  have hinc1 : s1.inconsistent = false := by
    cases h : s1.inconsistent
    · rfl
    · rw [sb_incons _ _ h, h] at hinc2; cases hinc2
  obtain ⟨-, B2⟩ := sb_spec hY hP.refs hP.lay hP.level hP.prop hR hinc1 hP.hi hP.large
  obtain ⟨b1, -, b3, -, -, -, -, -, b9, -, -⟩ := B2 hinc2
  have hRB : RepB Φ (s1.substituteBinariesG repr) (2 * (s1.substituteBinariesG repr).vars.toNat) repr := by
    rw [b3]
    refine ⟨hR.lt, hR.idem, hR.equiv, fun l hl hne => ?_⟩
    have hlt := hR.lt l hl
    rw [b9 _ (by rw [IDX_toNat]; omega)]; exact hR.nv l hl hne
  exact scPre_core b1 hRB hinc2

theorem incons_pre {s1 : Solver} {repr : Array UInt32} (h : s1.inconsistent = true) :
    SBPre s1 repr ∧ ∀ h2 : SBPre s1 repr, SCPre (s1.substituteBinaries repr h2) repr := by
  refine ⟨fun hc => by (rw [h] at hc; cases hc), fun h2 hc => ?_⟩
  exfalso
  rw [substituteBinaries_eqG, sb_incons _ _ h, h] at hc; cases hc

/-- The certificates of the first round (with large watches, as `round_W`). -/
theorem roundPre_W {s : Solver} (hS : SearchInv Φ s) (hl : s.level = 0) (hp : s.propagate = s.trailL.length) :
    RoundPre s := by
  refine ⟨drPre_W hS hl hp, fun h1 hnp => ?_⟩
  rw [determineRepresentatives_eqG] at hnp ⊢
  have D := dr_W hS hl hp
  have hdb : ∀ a b, s.BinWatched a b → Implied Φ [a, b] := fun a b h => hS.inv.db [a, b] (Or.inr ⟨a, b, h, rfl⟩)
  have hsym : ∀ a b, s.BinWatched a b → s.BinWatched b a := fun a b h => (hS.inv.ws.bin a b h).1
  generalize s.determineRepresentativesG = DR at D hnp ⊢
  obtain ⟨repr, s1⟩ := DR
  dsimp only at D hnp ⊢
  rcases D with D | ⟨d1, -, -⟩ | ⟨-, -, d3, d4, d5, d6, -, d8, d9, d10⟩
  · rw [hnp] at D; cases D
  · exact incons_pre d1
  · have hP : S1Pre Φ s1 s1.arena :=
      ⟨by rw [upd_arena_self rfl]; exact d4, rfl, d4.inv.layout, d5, d6, searchInv_hi d4, LargeOK.of_searchInv d4⟩
    exact sbPre_of hP d3 d8 hdb hsym d10 d9

/-- The certificates of the later rounds (binary watches only, as `round_B`). -/
theorem roundPre_B {s : Solver} (hB : BSt Φ s) : RoundPre s := by
  refine ⟨drPre_B hB, fun h1 hnp => ?_⟩
  rw [determineRepresentatives_eqG] at hnp ⊢
  have D := dr_B hB
  have hdb : ∀ a b, s.BinWatched a b → Implied Φ [a, b] := fun a b h => hB.shd.inv.db [a, b] (Or.inr ⟨a, b, h, rfl⟩)
  have hsym : ∀ a b, s.BinWatched a b → s.BinWatched b a := fun a b h => (hB.shd.inv.ws.bin a b h).1
  generalize s.determineRepresentativesG = DR at D hnp ⊢
  obtain ⟨repr, s1⟩ := DR
  dsimp only at D hnp ⊢
  rcases D with D | ⟨d1, -, -⟩ | ⟨-, -, d3, d4, -, -, d7, d8, d9⟩
  · rw [hnp] at D; cases D
  · exact incons_pre d1
  · have hP : S1Pre Φ s1 (gAll s1.arena) :=
      ⟨d4.shd, sh_refsL d4.lay, d4.lay, d4.level, d4.prop, fun l b r hm _ => d4.large l b r hm, LargeOK.of_bst d4⟩
    exact sbPre_of hP d3 d7 hdb hsym d9 d8

end Round

section Hooks

/-- The start of the first round: a search state at the root, propagated (large watches). -/
def KrW (s : Solver) : Prop :=
  ∃ Φ, s.notPorted = false ∧ SearchInv Φ s ∧ s.level = 0 ∧ s.propagate = s.trailL.length

/-- The start of a later round: binary watches only (`BSt`), no unflushed false literal. -/
def KrB (s : Solver) : Prop := ∃ Φ, s.notPorted = false ∧ BSt Φ s ∧ NoFF s

/-- The invariant at the start of a round. -/
def KrC (s : Solver) : Prop := KrW s ∨ KrB s

/-- The invariant when the rounds end: stopped, refuted, or binary watches only (`SLOut`). -/
def KeC (s : Solver) : Prop := s.notPorted = true ∨ s.inconsistent = true ∨ ∃ Φ, BSt Φ s ∧ NoFF s

/-- The invariant at the start of `kissat_substitute` (the facts used by `substitute_ok'`). -/
def KsC (s : Solver) : Prop :=
  s.notPorted = false ∧ (s.inconsistent = false → ∃ Φ, SearchInv Φ s ∧ s.level = 0 ∧ s.propagate = s.trailL.length)

theorem subPreC (t : Solver) (ht : JI t) (hn : t.notPorted = false) : KsC t := by
  refine ⟨hn, fun hi => ?_⟩
  obtain ⟨Φ, s0, h | h⟩ := ht
  · rw [hn] at h; cases h
  · obtain ⟨a, -, c, d, -⟩ := h.2 hi; exact ⟨Φ, a, c, d⟩

theorem krC_pre (s : Solver) (h : KrC s) : RoundPre s := by
  rcases h with ⟨Φ, -, hS, hl, hp⟩ | ⟨Φ, -, hB, -⟩
  · exact roundPre_W hS hl hp
  · exact roundPre_B hB

theorem krC_out (s : Solver) (h : KrC s) : ∃ Φ, RoundOut Φ s s.substituteRoundG := by
  rcases h with ⟨Φ, hn, hS, hl, hp⟩ | ⟨Φ, hn, hB, -⟩
  · exact ⟨Φ, round_W hS hl hp hn⟩
  · exact ⟨Φ, round_B hB hn⟩

theorem krC_next (s : Solver) (h : RoundPre s) (hk : KrC s) (hm : (s.substituteRound h).1 = true) :
    KrC (s.substituteRound h).2 := by
  rw [substituteRound_eqG] at hm ⊢
  obtain ⟨Φ, RO⟩ := krC_out s hk
  rcases RO with ⟨-, h1⟩ | ⟨h1, -, -⟩ | ⟨-, h2, h3, h4, -⟩
  · rw [hm] at h1; cases h1
  · rw [substituteRound_more s hm] at h1; cases h1
  · exact Or.inr ⟨Φ, h2, h3, h4⟩

theorem krC_last (s : Solver) (h : RoundPre s) (hk : KrC s) : KeC (s.substituteRound h).2 := by
  rw [substituteRound_eqG]
  obtain ⟨Φ, RO⟩ := krC_out s hk
  rcases RO with ⟨h1, -⟩ | ⟨h1, -, -⟩ | ⟨-, -, h3, h4, -⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨Φ, h3, h4⟩)

theorem keC_fin (s : Solver) (h : KeC s) (hi : s.inconsistent = false) (hn : s.notPorted = false) :
    PropPre none s.substPropState := by
  rcases h with h | h | ⟨Φ, hB, hN⟩
  · rw [hn] at h; cases h
  · rw [hi] at h; cases h
  · have hF := bst_final hB hN
    unfold substPropState
    exact propPre_of_sinv hF.inv hF.invS

theorem ksC_start (s : Solver) (h : KsC s) (hi : s.inconsistent = false) :
    KrC { s with largeClausesWatchedAfterBinaryClauses := false } := by
  obtain ⟨Φ, hS, hl, hp⟩ := h.2 hi
  have hfr : SFr ({ s with largeClausesWatchedAfterBinaryClauses := false } : Solver) s := by sf_rfl
  exact Or.inl ⟨Φ, h.1, hfr.searchInv hS, hl, hp⟩

/-- The rounds run at least once (`substituterounds ≥ 1`, from the option bounds of `ImportOK`). -/
theorem ksC_rounds (s : Solver) (h : KsC s) (hi : s.inconsistent = false) : 1 ≤ s.options.substituterounds := by
  obtain ⟨Φ, hS, -, -⟩ := h.2 hi; exact hS.imp.2.2.2.2.substituterounds

/-- The certificates of substitution. -/
theorem substHooksC : SubstHooks KsC KrC KeC where
  pre := krC_pre
  next := krC_next
  last := krC_last
  fin := keC_fin
  start s h hi := ⟨ksC_start s h hi, ksC_rounds s h hi⟩

end Hooks



end Solver
end LeanKissat
