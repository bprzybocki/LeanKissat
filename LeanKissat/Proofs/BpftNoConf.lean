import LeanKissat.Proofs.SearchStep

/-!
# No conflict in `kissat_backtrack_propagate_and_flush_trail`

C asserts that the propagation after backtracking to the root level finds no conflict
(backtrack.c). With the watch invariant at each watch (`InvSAt`) and full propagation, every clause
is closed under unit propagation (`upc_of_invS`). Backtracking keeps a part of the assignment, and
propagating it only assigns literals that were true before backtracking (`run_subT`). A conflict
would be a clause all false before backtracking, which unit closure rules out (`bpft_noConflict`).
-/

namespace LeanKissat
namespace Solver
open Arena

/-- In a fully propagated state, a clause of at least three distinct literals whose literals other
  than `x` are all false: `x` is true, with a level at most the push level of a watch other than
  `x`. -/
theorem true_of_others {u : Solver} (hc : u.Core) (hprop : u.propagate = u.trailL.length)
    {d : List Lit} (hinv : u.InvS d) (hnd : d.Nodup) (h3 : 3 ≤ d.length) {x : Lit}
    (hF : ∀ y ∈ d, y ≠ x → u.IsFalse y) :
    u.IsTrue x ∧ ∃ ow ∈ d, ow ≠ x ∧ ∃ k, u.PropFalse ow k ∧ u.lvl x ≤ k := by
  rcases d with _ | ⟨w0, _ | ⟨w1, _ | ⟨z, rest⟩⟩⟩
  · simp at h3
  · simp at h3
  · simp at h3
  have hne : w0 ≠ w1 := by
    intro e; subst e; simp at hnd
  obtain ⟨ow, how, hox⟩ : ∃ ow, (ow = w0 ∨ ow = w1) ∧ ow ≠ x := by
    by_cases e : w0 = x
    · exact ⟨w1, Or.inr rfl, fun e' => hne (e.trans e'.symm)⟩
    · exact ⟨w0, Or.inl rfl, e⟩
  have hom : ow ∈ w0 :: w1 :: z :: rest := by rcases how with rfl | rfl <;> simp
  obtain ⟨k, hk⟩ := propFalse_of_complete hc.valCons hc.trueOnTrail hc.lvlVar hprop (hF ow hom hox)
  obtain ⟨t, ht, htt, hlt⟩ := hinv.watch rfl how hk
  have htx : t = x := by
    apply Classical.byContradiction; intro hn
    have := hF t ht hn
    unfold IsTrue at htt; unfold IsFalse at this; rw [htt] at this; exact absurd this (by decide)
  subst htx
  exact ⟨htt, ow, hom, hox, k, hk, hlt⟩

/-- With the watch invariant and full propagation, every clause is closed under unit
  propagation. -/
theorem upc_of_invS {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hp : s.propagate = s.trailL.length) (hinv : ∀ c, s.InDB c → s.InvS c) :
    ∀ d, s.InDB d → UPc s d := by
  intro d hd x hx hF
  have hc := hs.core
  rcases hd with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
  · obtain ⟨h3, hnd, _⟩ := hs.ws.live r hr
    have hlen : 3 ≤ (s.clauseL r).length := by unfold clauseL; simp; omega
    exact (true_of_others hc hp (hinv _ (Or.inl ⟨r, hr, rfl⟩)) hnd hlen hF).1
  · obtain ⟨hba, _, _, hne⟩ := hs.ws.bin a b hab
    have key : ∀ a b, s.BinWatched a b → s.IsFalse b → s.IsTrue a := by
      intro a b hab hbf
      obtain ⟨k, hk⟩ := propFalse_of_complete hc.valCons hc.trueOnTrail hc.lvlVar hp hbf
      obtain ⟨t, ht, htt, _⟩ := (hinv _ (Or.inr ⟨_, _, hab, rfl⟩)).second rfl hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact htt
      · unfold IsTrue at htt; unfold IsFalse at hbf; rw [htt] at hbf; exact absurd hbf (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact key _ _ hab (hF _ (by simp) (Ne.symm hne))
    · exact key _ _ hba (hF _ (by simp) hne)

/-- Unit closure in `S` carries over to the clauses after propagating a literal. -/
theorem upc_transfer {Φ : (Nat → Bool) → Prop} {s s1 : Solver} {i : Nat} {res : Option CRef}
    (po : PropOut Φ s i s1 res) {S : Solver} (hU : ∀ d, s.InDB d → UPc S d) :
    ∀ d, s1.InDB d → UPc S d := by
  rintro d (⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩)
  · have hr0 := (po.live r).mp hr
    exact (hU _ (Or.inl ⟨r, hr0, rfl⟩)).perm (po.perm r hr0)
  · exact hU _ (Or.inr ⟨a, b, (po.bins a b).mp hab, rfl⟩)

/-- A conflict in a state below `S` contradicts unit closure in `S`. -/
theorem conflict_absurd {S t : Solver} (hc : t.Core) (hSc : S.Core) (hT : SubT S t)
    (hU : ∀ d, t.InDB d → UPc S d) (hws : t.WatchStruct) {c : CRef} (hC : ConflictOK t t c) : False := by
  cases c with
  | binConflict =>
    obtain ⟨hb, h0, h1⟩ := hC
    exact hT.not_allFalse hc hSc (hU _ (Or.inr ⟨_, _, hb, rfl⟩)) (x := t.conflictLit0) (by simp) (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact h0
      · exact h1)
  | large r =>
    obtain ⟨hl, hf⟩ := hC
    have h3 := (hws.live r hl).1
    exact hT.not_allFalse hc hSc (hU _ (Or.inl ⟨r, hl, rfl⟩)) (x := t.arena.lit r 0)
      (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩) hf

/-- Propagating the trail of a state below a unit-closed `S` finds no conflict. -/
theorem searchPropagateLoop_noConf {Φ : (Nat → Bool) → Prop} (bound : Nat) (s : Solver) (i : Nat)
    {S : Solver} (hSc : S.Core) :
    SInv Φ s → bound = s.vars.toNat → s.propagate ≤ i → i ≤ s.trailL.length →
    (∀ c, s.InDB c → s.InvSAt i c) → (∀ d, s.InDB d → UPc S d) → SubT S s →
    (searchPropagateLoopG bound s i).2.1 = none := by
  fun_induction searchPropagateLoopG bound s i with
  | case1 s i hi lit s' res hpl hres =>
    intro hs hb hp hil hinv hU hT
    obtain ⟨po, hs'⟩ := propLit_step hs hi.1 hp hinv
    simp only [lit, hpl] at po hs'
    exfalso
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hres
    exact conflict_absurd hs'.core hSc (po.sub S hSc hU hT) (upc_transfer po hU) hs'.ws (po.conflict c hc)
  | case2 s i hi lit s' res hpl hres ih =>
    intro hs hb hp hil hinv hU hT
    obtain ⟨po, hs'⟩ := propLit_step hs hi.1 hp hinv
    simp only [lit, hpl] at po hs'
    have hres' : res = none := by simpa using hres
    obtain ⟨ext, hext⟩ := po.trail
    exact ih hs' (by rw [po.frame.vars]; exact hb) (by rw [po.frame.propagate]; omega)
      (by rw [hext]; simp; have := length_trailL s; omega) (po.invN hres') (upc_transfer po hU)
      (po.sub S hSc hU hT)
  | case3 s i hi => intro _ _ _ _ _ _ _; rfl

/-- `kissat_search_propagate` on a state below a unit-closed `S` finds no conflict. -/
theorem searchPropagate_noConf {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hinv : ∀ c, s.InDB c → s.InvS c) {S : Solver} (hSc : S.Core) (hU : ∀ d, s.InDB d → UPc S d)
    (hT : SubT S s) : s.searchPropagateG.2 = none := by
  have hs1 : SInv Φ { s with ticks := 0 } :=
    Same.sinv (t := { s with ticks := 0 }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs
  have L := searchPropagateLoop_noConf (Φ := Φ) s.vars.toNat { s with ticks := 0 } s.propagate hSc hs1 rfl
    (Nat.le_refl _) hs.levelOK.propLe hinv hU hT
  rw [searchPropagate_eq]
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at L
  obtain ⟨t, c, i⟩ := R
  exact L

/-- The propagation of `kissat_backtrack_propagate_and_flush_trail` (backtrack.c) after
  backtracking a propagated state to the root level finds no conflict, as C asserts. -/
theorem bpft_noConflict {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s)
    (hp : s.propagate = s.trailL.length) (hl : s.level ≠ 0) :
    (s.backtrackInConsistentState 0).searchPropagateG.2 = none := by
  unfold backtrackInConsistentState
  have h1 := updateTargetAndBestPhases_sf s
  have hS1 := h1.searchInv hS
  have hl1 : s.updateTargetAndBestPhases.level ≠ 0 := by rw [h1.same.level]; exact hl
  have hp1 : s.updateTargetAndBestPhases.propagate = s.updateTargetAndBestPhases.trailL.length := by
    rw [h1.same.propagate]; unfold trailL; rw [h1.same.asg]; exact hp
  generalize s.updateTargetAndBestPhases = u at hS1 hl1 hp1
  have hlt : (0 : UInt32) < u.level := by
    rw [UInt32.lt_iff_toNat_lt]
    have : u.level.toNat ≠ 0 := fun e => hl1 (UInt32.toNat_inj.mp (by simpa using e))
    simp; omega
  have hfl : 0 < u.framesL.length := by rw [hS1.inv.levelOK.len]; exact UInt32.lt_iff_toNat_lt.mp hlt
  obtain ⟨b1, -, -, b4, b5⟩ := backtrack_spec hS1.inv hlt (P := u.framesL[0]'hfl)
    (fun c hc => invSAt_mono (hS1.invS c hc) (hS1.inv.levelOK.framesLe _ (List.getElem_mem _))) (Nat.le_refl _)
  have hU := upc_of_invS hS1.inv hp1 hS1.invS
  exact searchPropagate_noConf b1 b4 hS1.inv.core
    (fun d hd => hU d ((inDB_congr b5.watches b5.arena d).mp hd)) b5.trueTo

/-- The propagation of `kissat_backtrack_propagate_and_flush_trail` (search or probing) finds no
  conflict. -/
theorem bpft_prop_none {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s)
    (hp : s.propagate = s.trailL.length) (hl : s.level ≠ 0) :
    (if (s.backtrackInConsistentState 0).probing then (s.backtrackInConsistentState 0).probingPropagateG none true
      else (s.backtrackInConsistentState 0).searchPropagateG).2 = none := by
  have h := bpft_noConflict hS hp hl
  split
  · rw [(probingPropagate_sf _).1]; exact h
  · exact h

/-- `kissat_backtrack_propagate_and_flush_trail` keeps `inconsistent`. -/
theorem bpft_incons {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s)
    (hp : s.propagate = s.trailL.length) :
    s.backtrackPropagateAndFlushTrailG.inconsistent = s.inconsistent := by
  unfold backtrackPropagateAndFlushTrailG
  split
  · rename_i hlv
    have hl0 : s.level ≠ 0 := by simpa using hlv
    have hn := bpft_prop_none hS hp hl0
    unfold backtrackInConsistentState at hn ⊢
    have h1 := updateTargetAndBestPhases_sf s
    have hl1 : s.updateTargetAndBestPhases.level ≠ 0 := by rw [h1.same.level]; exact hl0
    obtain ⟨b1, _, _⟩ := backtrack0_spec (h1.searchInv hS) hl1
    have bi : (s.updateTargetAndBestPhases.backtrackWithoutUpdatingPhases 0).inconsistent = s.inconsistent := by
      rw [backtrack_incons, Flg.inconsistent h1.flg]
    dsimp only
    generalize s.updateTargetAndBestPhases.backtrackWithoutUpdatingPhases 0 = b at b1 bi hn ⊢
    by_cases hpb : b.probing = true
    · simp only [hpb, ↓reduceIte] at hn ⊢
      obtain ⟨e1, e2, _, _⟩ := probingPropagate_sf b
      rw [Flg.inconsistent e2.flg, searchProp_incons b1 (by rw [← e1]; exact hn), bi]
    · simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hn ⊢
      rw [searchProp_incons b1 hn, bi]
  · rfl

/-- `kissat_backtrack_propagate_and_flush_trail` flushes the trail. -/
theorem bpft_unflushed {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s)
    (hp : s.propagate = s.trailL.length) (hu : s.level = 0 → s.asg.unflushed = 0) :
    s.backtrackPropagateAndFlushTrailG.level = 0 → s.backtrackPropagateAndFlushTrailG.asg.unflushed = 0 := by
  unfold backtrackPropagateAndFlushTrailG
  split
  · rename_i hlv
    have hn := bpft_prop_none hS hp (by simpa using hlv)
    dsimp only
    by_cases hpb : (s.backtrackInConsistentState 0).probing = true
    · simp only [hpb, ↓reduceIte] at hn ⊢; exact probingPropagate_unflushed _ none hn
    · simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hn ⊢; exact searchPropagate_unflushed _ hn
  · exact hu

end Solver
end LeanKissat
