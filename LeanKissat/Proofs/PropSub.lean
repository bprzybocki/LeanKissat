import LeanKissat.Proofs.PropJust

/-!
# Propagation inside a unit-closed assignment

Let `S` be a state in which every clause is closed under unit propagation (`UPc`): a literal whose
other literals are all false in `S` is true in `S`. If the true literals of a state are true in `S`
(`SubT`), propagating it only assigns literals that are true in `S` (`run_subT`). This is the step
of the proof that the propagation of `kissat_backtrack_propagate_and_flush_trail` (backtrack.c)
finds no conflict.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- Unit closure of a clause in `S`: a literal whose other literals are all false in `S` is true
  in `S`. -/
def UPc (S : Solver) (d : List Lit) : Prop := ∀ x ∈ d, (∀ y ∈ d, y ≠ x → S.IsFalse y) → S.IsTrue x

theorem UPc.perm {S : Solver} {d e : List Lit} (h : UPc S d) (hp : e.Perm d) : UPc S e :=
  fun x hx hF => h x (hp.subset hx) (fun y hy hne => hF y (hp.symm.subset hy) hne)

/-- The true literals of `t` are true in `S`. -/
def SubT (S t : Solver) : Prop := ∀ l, t.IsTrue l → S.IsTrue l

theorem SubT.false {S t : Solver} (h : SubT S t) (hc : t.Core) (hS : S.Core) {y : Lit}
    (hy : t.IsFalse y) : S.IsFalse y := by
  have h1 : t.IsTrue (NOT y) := by
    have := (hc.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hy
  have := (hS.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mp (h _ h1)

/-- A clause that is closed under unit propagation in `S` is not false in a state below `S`. -/
theorem SubT.not_allFalse {S t : Solver} (h : SubT S t) (hc : t.Core) (hS : S.Core) {d : List Lit}
    (hU : UPc S d) {x : Lit} (hx : x ∈ d) (hF : ∀ y ∈ d, t.IsFalse y) : False := by
  have h1 := hU x hx (fun y hy _ => h.false hc hS (hF y hy))
  have h2 := h.false hc hS (hF x hx)
  unfold IsTrue at h1; unfold IsFalse at h2; rw [h1] at h2; exact absurd h2 (by decide)

theorem subT_sameA {S s0 : Solver} {st st' : PS} (h : SubT S (V s0 st)) (ha : st'.a = st.a) :
    SubT S (V s0 st') := by
  intro l hl; apply h l; unfold IsTrue at *; simp only [V] at *; rw [ha] at hl; exact hl

theorem subT_assign {S s0 : Solver} {st : PS} (h : SubT S (V s0 st)) (hc : (V s0 st).Core)
    {probing : Bool} {k : UInt32} {bb : Bool} {x : Lit} {rr : UInt32} (hx : (V s0 st).ValidLit x)
    (hxS : S.IsTrue x) : SubT S (V s0 { st with a := st.a.assign probing k bb x rr }) := by
  intro l hl
  rw [V_withAssign, assign_isTrue hc.sizes hx] at hl
  rcases hl with rfl | ⟨_, hl⟩
  · exact hxS
  · exact h l hl

/-- One step of the propagation of a literal assigns a literal true in `S`. -/
theorem subT_step {s0 : Solver} {i : Nat} {lit : Lit} {st : PS} {done rest : List WEntry} {e : WEntry}
    (H : StepHyp s0 i lit st done rest e false) {S : Solver} (hSc : S.Core)
    (hU : ∀ d, s0.InDB d → UPc S d) (hl : SubT S (V s0 st)) (probing jump : Bool) (lv : UInt32) :
    SubT S (V s0 (PS.step probing jump lv (NOT lit) st e)) := by
  have hc := H.run.core
  cases e with
  | bin b =>
    have hbw : s0.BinWatched (NOT lit) b := H.mem
    obtain ⟨_, _, hvb, _⟩ := H.ctx.ws.bin _ _ hbw
    unfold PS.step
    simp only
    split
    · exact subT_sameA hl rfl
    split
    · exact subT_sameA hl rfl
    have hbS : S.IsTrue b := by
      refine hU _ ((inDB_iff _ _).mpr (Or.inr ⟨_, _, hbw, rfl⟩)) b (by simp) (fun y hy hne => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hl.false hc hSc H.notLitFalse
      · exact absurd rfl hne
    exact subT_sameA (st := { st with a := st.a.assign probing lv true b _ }) (subT_assign hl hc hvb hbS) rfl
  | large b r =>
    unfold PS.step
    simp only
    by_cases hbt : vTrue (st.a.values.get! b.toNat) = true
    · rw [ite_eq_left hbt]; exact subT_sameA hl rfl
    rw [ite_eq_right hbt]
    have hr0 := (H.ctx.ws.refOK _ _ _ H.mem).1
    have hgeq : st.arena.garbage r = s0.arena.garbage r := by
      unfold garbage flag; rw [H.run.arena.word0 r hr0]
    by_cases hg : st.arena.garbage r = true
    · rw [ite_eq_left hg]; exact hl
    rw [ite_eq_right hg]
    have F := H.largeFacts (by rw [← hgeq]; simpa using hg)
    by_cases hot : vTrue (st.a.values.get! (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit).toNat) = true
    · rw [ite_eq_left hot]; exact subT_sameA hl rfl
    rw [ite_eq_right hot]
    have SS := search_spec st.arena st.a.values r _ _ F.searched2 F.searchedLt
    simp only at SS
    generalize (if findReplacement st.arena st.a.values r (st.arena.searched r).toNat
        (st.arena.size r).toNat < (st.arena.size r).toNat then
        findReplacement st.arena st.a.values r (st.arena.searched r).toNat (st.arena.size r).toNat
      else if findReplacement st.arena st.a.values r 2 (st.arena.searched r).toNat <
        (st.arena.searched r).toNat then findReplacement st.arena st.a.values r 2 (st.arena.searched r).toNat
      else (st.arena.size r).toNat) = R at SS ⊢
    by_cases hRs : R < (st.arena.size r).toNat
    · rw [ite_eq_left hRs]; exact subT_sameA hl rfl
    rw [ite_eq_right hRs]
    have hall := SS.2 hRs
    by_cases h1 : (st.a.values.get! (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit).toNat != 0) = true
    · rw [ite_eq_left h1]; exact subT_sameA hl rfl
    rw [ite_eq_right h1]
    have hfe := F.false_except H hall
    generalize hother : st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit = other at h1 hfe ⊢
    have hw := F.watch
    rw [hother] at hw
    have hmem : other ∈ st.arena.litsL r := by
      rcases hw with ⟨_, h⟩ | ⟨_, h⟩
      · rw [← h]; exact lit_mem_litsL _ _ _ (by have := F.size3; omega)
      · rw [← h]; exact lit_mem_litsL _ _ _ (by have := F.size3; omega)
    have hvalid := F.valid other hmem
    generalize asgAssignmentLevel st.arena st.a.aLevel other r 0 (st.arena.size r).toNat 0 = al
    -- the clause is closed under unit propagation in `S`
    have hUc : UPc S (st.arena.litsL r) :=
      (hU _ ((inDB_iff _ _).mpr (Or.inl ⟨r, F.live0, rfl⟩))).perm (H.run.arena.perm r hr0)
    have hoS : S.IsTrue other := hUc other hmem (fun y hy hne => by
      obtain ⟨k, hk, rfl⟩ := mem_litsL_iff.mp hy
      exact hl.false hc hSc (hfe k hk hne))
    exact subT_sameA (st := { st with a := st.a.assign probing al false other r })
      (subT_assign hl hc hvalid hoS) rfl

/-- The propagation of a literal assigns literals true in `S`. -/
theorem run_subT {s0 : Solver} {i : Nat} {lit : Lit} (hctx : Ctx s0 i lit) {S : Solver} (hSc : S.Core)
    (hU : ∀ d, s0.InDB d → UPc S d) (probing jump : Bool) {lv : UInt32} (hlv : lv.toNat = s0.lvl lit) :
    ∀ (es : List WEntry) (st : PS) (done : List WEntry), RunInv s0 i (NOT lit) st done false →
    SubT S (V s0 st) → s0.entries (NOT lit) = done ++ es →
    SubT S (V s0 (PS.run probing jump lv (NOT lit) st es)) := by
  have hlv' : lv.toNat ≤ s0.level.toNat := by
    rw [hlv]; exact hctx.levelOK.trueLe lit hctx.litTrue
  intro es
  induction es with
  | nil => intro st done _ hl _; simpa [PS.run] using hl
  | cons e es ih =>
    intro st done h hl hsplit
    by_cases hres : st.res.isSome
    · rw [PS.run_of_res st hres]; exact subT_sameA hl rfl
    · have hres' : st.res = none := by simpa using hres
      rw [PS.run_cons_none st hres']
      have H : StepHyp s0 i lit st done es e false := ⟨hctx.toS, h, fun _ => hres', hsplit⟩
      have hstep : RunInv s0 i (NOT lit) (PS.step probing jump lv (NOT lit) st e) (done ++ [e]) false := by
        cases e with
        | bin b => exact step_bin H probing jump hlv'
        | large b r => exact step_large H probing jump lv
      exact ih _ _ hstep (subT_step H hSc hU hl probing jump lv) (by rw [hsplit]; simp)

end Solver
end LeanKissat
