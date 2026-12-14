import LeanKissat.Proofs.ProbeInv
import LeanKissat.Proofs.ProbeBF
import LeanKissat.Proofs.FactorRound
import LeanKissat.Proofs.FactorQuot
import LeanKissat.Proofs.FactorFresh
import LeanKissat.Proofs.FactorAdjust
import LeanKissat.Proofs.FactorStart
import LeanKissat.Proofs.FactorAdd
import LeanKissat.Proofs.FactorDel

/-!
# Factorization (`kissat_factor`)

`factor_res`: factorization keeps the invariant of probing for a formula over the extension
variables that continues the formula before it (`PResX`).

The scheduling loop keeps `FJ`: the invariant `FI` of the dense state for the formula of the rounds
so far, cleared marks, the factoring record between the rounds (`FP`, once there is a variable)
and the fresh variables (`FreshOK`). A round without a quotient to apply only changes the marks, the `quotient` bits of the
clauses and the statistics (`quotients_spec`, `releaseMarks_spec`). A round that applies the
quotient `q` changes the formula to `roundF` (`fi_reformula`), imports the fresh variable
(`fresh_spec`), adds the dividers and the factored quotient (`addClauses_dk`) and deletes the matrix
(`del_hooks`).
-/

namespace LeanKissat
namespace Solver

/-! ### The factoring record -/

theorem doubleUntilAbove_pos (idx n : Nat) (hn : 0 < n) : 0 < Heap.doubleUntilAbove idx n hn := by
  fun_induction Heap.doubleUntilAbove idx n hn with
  | case1 n hn h ih => exact ih
  | case2 n hn h => exact hn

theorem resizeFactoring_fields (f : Factoring) (lit : Lit) (h : 0 < f.allocated) :
    (f.resizeFactoring lit h).quotients = f.quotients ∧ (f.resizeFactoring lit h).counted = f.counted ∧
    (f.resizeFactoring lit h).nounted = f.nounted ∧ (f.resizeFactoring lit h).qlauses = f.qlauses ∧
    (f.resizeFactoring lit h).initial = f.initial ∧ (f.resizeFactoring lit h).fresh = f.fresh ∧
    0 < (f.resizeFactoring lit h).allocated := by
  unfold Factoring.resizeFactoring
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, doubleUntilAbove_pos _ _ _⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h⟩

/-! ### The fresh variables -/

theorem FreshOK.congr {s t : Solver} {fresh : Array Lit} (h : FreshOK s fresh) (hv : t.vars = s.vars)
    (hf : t.flags = s.flags) (ha : t.asg = s.asg) : FreshOK t fresh := by
  unfold FreshOK at h ⊢
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, fun l hl => by rw [hv, hf, ha]; exact h2 l hl⟩

/-- The fresh variables after a round that imported `fresh` in `u1` from `u`, in a state `t` with the
  assignment, the variables and the activity of `u1`. -/
theorem freshOK_round {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {u u1 t : Solver}
    {fresh : Lit} {F : Array Lit} (hF : FreshOK u F) (hO : FrOut Φ0 E Φ u u1 fresh) (hv : t.vars = u1.vars)
    (ha : actF t.flags = actF u1.flags) (hs : t.asg = u1.asg) : FreshOK t (F.push fresh) := by
  have hvb := hO.fi.di.shd.inv.ws.varsBound
  simp only [dsh] at hvb
  have hub : u.vars.toNat < 2 ^ 31 := by rw [hO.vars] at hvb; omega
  have hid : IDX fresh = u.vars := by rw [hO.lit]; exact IDX_LIT' u.vars hub
  unfold FreshOK at hF ⊢
  obtain ⟨h1, h2⟩ := hF
  refine ⟨?_, fun l hl => ?_⟩
  · rw [Array.toList_push, List.map_append, List.nodup_append]
    refine ⟨h1, by simp, ?_⟩
    intro x hx y hy
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    rw [hy, hid]
    have := (h2 l hl).2.1; omega
  · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hl
    rw [hv, ha, hs]
    rcases hl with hl | rfl
    · obtain ⟨e1, e2, e3, e4⟩ := h2 l hl
      refine ⟨e1, by rw [hO.vars]; omega, by rw [hO.act _ e2]; exact e3, ?_⟩
      have hval := hO.val l e2
      have hl2 : l.toNat = 2 * (IDX l).toNat := by
        conv => lhs; rw [e1]
        exact LIT_toNat' _ (by omega)
      unfold asgF at e4 ⊢
      rw [← hl2, hval, hl2]; exact e4
    · rw [hid]
      exact ⟨hO.lit, by rw [hO.vars]; omega, hO.actNew, hO.asgNew⟩

/-! ### The invariants of the scheduling loop -/

section Hooks
variable (Φ0 : (Nat → Bool) → Prop) (E : Solver)

/-- The invariant of the scheduling loop. Without variables, `init_factoring` allocates nothing,
  and no round runs. -/
def FJ (s : Solver) (_sched : Heap) (f : Factoring) : Prop :=
  ∃ Φ, FI Φ0 E Φ s ∧ (∀ j, s.marks.get! j = 0) ∧ (0 < s.vars.toNat → FP f) ∧ f.counted = #[] ∧
    INVALID_LIT > f.initial ∧ FreshOK s f.fresh

/-- The invariant at the start of the scheduling loop. -/
def FK (s : Solver) : Prop := ∃ Φ, FI Φ0 E Φ s ∧ (∀ j, s.marks.get! j = 0)

variable {Φ0 E}

/-- The candidate of a round is an active variable. -/
theorem fi_vars {Φ : (Nat → Bool) → Prop} {s : Solver} (hI : FI Φ0 E Φ s) {first : Lit}
    (hA : s.isActive (IDX first) = true) : 0 < s.vars.toNat := by
  have : (IDX first).toNat < s.vars.toNat := hI.di.shd.act.core.bound _ hA
  omega

theorem QOut.freshOK {Φ : (Nat → Bool) → Prop} {s : Solver} {f : Factoring} {first : Lit}
    {r : Factoring × Solver × Option Nat} (Q : QOut Φ0 E Φ s f first r) (h : FreshOK s f.fresh) :
    FreshOK r.2.1 r.1.fresh := by
  rw [Q.fresh]; exact h.congr (by rw [Q.shape]) (by rw [Q.shape]) (by rw [Q.shape])

/-- The end of a round: `release_quotients` on a state with the invariant whose marks are cleared
  except at the factors. -/
theorem fj_release {Φ : (Nat → Bool) → Prop} {t : Solver} {f : Factoring} (hI : FI Φ0 E Φ t)
    (hm : ∀ j, t.marks.get! j ≠ 0 → ∃ p < f.quotients.size, (f.quotients[p]!).factor.toNat = j)
    (hc : f.counted = #[]) (hn : f.nounted = #[]) (hq : f.qlauses = #[]) (hi : INVALID_LIT > f.initial)
    (ha : 0 < f.allocated) (hF : FreshOK t f.fresh) (sched : Heap) :
    FJ Φ0 E (t.releaseMarks f).2 sched (t.releaseMarks f).1 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := releaseMarks_spec t f hm
  refine ⟨Φ, ?_, r3, fun _ => ⟨r4, by rw [r5, hc], by rw [r6, hn], by rw [r7, hq], by rw [r8]; exact hi,
    by rw [r9]; exact ha⟩, by rw [r5, hc], by rw [r8]; exact hi, ?_⟩
  · rw [r1]; exact fi_marks hI _ r2
  · rw [r10, r1]; exact hF.congr rfl rfl rfl

theorem fj_pre {s : Solver} {sched : Heap} {f : Factoring} (h : FJ Φ0 E s sched f) : FacRoundPre s f := by
  obtain ⟨_, hI, _, -, hc, hi, _⟩ := h
  refine ⟨fun v hv => ?_, hc, hi⟩
  have h1 : v.toNat < s.vars.toNat := hI.di.shd.act.core.bound v.toNat hv
  have h2 : 2 * s.vars.toNat ≤ (zm s.marks).size := hI.di.shd.marks.2
  rw [zm_size] at h2
  omega

/-- The invariant of the loop before a round with an active candidate. -/
theorem FJ.round {s : Solver} {sched : Heap} {f : Factoring} (h : FJ Φ0 E s sched f) {first : Lit}
    (hA : s.isActive (IDX first) = true) :
    ∃ Φ, FI Φ0 E Φ s ∧ (∀ j, s.marks.get! j = 0) ∧ FP f ∧ FreshOK s f.fresh := by
  obtain ⟨Φ, hI, hm, hF, -, -, hfr⟩ := h
  exact ⟨Φ, hI, hm, hF (fi_vars hI hA), hfr⟩

theorem fj_skip {s : Solver} {sched : Heap} {f : Factoring} (h : FJ Φ0 E s sched f) (first : Lit) :
    FJ Φ0 E (s.clearFactorBit first) sched f := by
  obtain ⟨Φ, hI, hm, hF, hc, hi, hfr⟩ := h
  exact ⟨Φ, fi_clearFactorBit hI first, hm, hF, hc, hi, freshOK_clearFactorBit hfr first⟩

theorem fj_none {s : Solver} {sched : Heap} {f : Factoring} (hP : FacRoundPre s f) {first : Lit}
    (hA : s.isActive (IDX first) = true) (h : FJ Φ0 E s sched f) :
    FJ Φ0 E (noneRound (s.quotients f first hP).2.1 (s.quotients f first hP).1).1 sched
      (noneRound (s.quotients f first hP).2.1 (s.quotients f first hP).1).2 := by
  obtain ⟨Φ, hI, hm, hF, hfr⟩ := h.round hA
  have Q := quotients_spec hP hI hm hF hA
  exact fj_release Q.fi Q.mfac Q.counted Q.nounted Q.qlauses (by rw [Q.initial]; exact hF.initial)
    (by rw [Q.allocated]; exact hF.allocated) (Q.freshOK hfr) sched

theorem fj_fresh {s : Solver} {sched : Heap} {f : Factoring} (hP : FacRoundPre s f) {first : Lit}
    (hA : s.isActive (IDX first) = true) (h : FJ Φ0 E s sched f) :
    FreshPre (s.quotients f first hP).2.1 ∧ 0 < (s.quotients f first hP).1.allocated := by
  obtain ⟨Φ, hI, hm, hF, -⟩ := h.round hA
  have Q := quotients_spec hP hI hm hF hA
  exact ⟨fresh_pre Q.fi, by rw [Q.allocated]; exact hF.allocated⟩

/-- The quotient literals of the matrix are not on the fresh variable. -/
theorem mx_qR {Φ : (Nat → Bool) → Prop} {u : Solver} {qs : Array Quotient} {q : Nat} (hI : FI Φ0 E Φ u)
    (hM : Mx u qs q) : ∀ k < (qs[q]!).clauses.size, ∀ y ∈ qR u qs q k, (IDX y).toNat ≠ u.vars.toNat := by
  intro k hk y hy
  have hw := hM.mem q (Nat.le_refl _) _ (get!_mem_toList _ hk)
  have h1 : (IDX y).toNat < u.vars.toNat := (fi_qcl hI hw).2.1 y (mem_qrest.mp hy).1
  omega

/-- The formula after the round continues the formula before it. -/
theorem round_fi {Φ : (Nat → Bool) → Prop} {u : Solver} {qs : Array Quotient} {q : Nat} (hI : FI Φ0 E Φ u)
    (hM : Mx u qs q) : FI Φ0 E (roundF Φ u qs q) u :=
  fi_reformula hI (fun _ hβ => facF_proj hβ) (facF_unsat (mx_qR hI hM))

/-- The round that applies the quotient `q`: from the state `u` after the quotients, with the fresh
  literal `fresh` imported in `u1`, the state after the new clauses. -/
theorem round_apply {Φ : (Nat → Bool) → Prop} {u u1 : Solver} {fq : Factoring} {q : Nat} {fresh : Lit}
    (hI : FI Φ0 E Φ u) (hq : QM u fq.quotients) (hlt : q < fq.quotients.size)
    (hO : FrOut Φ0 E (roundF Φ u (({ fq with fresh := fq.fresh.push fresh } : Factoring).flushAll q).quotients q)
      u u1 fresh) :
    RC u u1 (({ fq with fresh := fq.fresh.push fresh } : Factoring).flushAll q).quotients q fresh ∧
    DK E (roundF Φ u (({ fq with fresh := fq.fresh.push fresh } : Factoring).flushAll q).quotients q) u u1
      (({ fq with fresh := fq.fresh.push fresh } : Factoring).flushAll q).quotients q fresh
      ((INC! u1 factored).addClauses (({ fq with fresh := fq.fresh.push fresh } : Factoring).flushAll q).quotients
        q fresh) q 0 := by
  have M := (flushAll_mx (f := { fq with fresh := fq.fresh.push fresh }) hq hlt).1
  have hR := rc_of (u1 := u1) (fresh := fresh) hI M hO.lit hO.vars
  exact ⟨hR, addClauses_dk hO hR (Mx.factor_valid hI.di hR.mx) (round_div hI hR) (round_quo hI hR)⟩

theorem fj_del {s : Solver} {sched : Heap} {f : Factoring} (hP : FacRoundPre s f) {first : Lit} {q : Nat}
    (hA : s.isActive (IDX first) = true) (h : FJ Φ0 E s sched f) (hq : (s.quotients f first hP).2.2 = some q) :
    ApplyPre (s.quotients f first hP).2.1 (s.quotients f first hP).1 q := by
  obtain ⟨Φ, hI, hm, hF, -⟩ := h.round hA
  have Q := quotients_spec hP hI hm hF hA
  generalize s.quotients f first hP = r at Q hq ⊢
  obtain ⟨fq, u, best⟩ := r
  dsimp only at Q hq ⊢
  intro hf fresh u1 hr hne
  have hlt := Q.best q hq
  have M := (flushAll_mx (f := { fq with fresh := fq.fresh.push fresh }) Q.qm hlt).1
  have hO := fresh_spec (round_fi Q.fi M) hf (by rw [hr]; exact hne) (Q.fi.imports_pos_of_active (Q.qm.act 0 Q.qm.ne))
  rw [hr] at hO
  obtain ⟨hR, hK⟩ := round_apply Q.fi Q.qm hlt hO
  exact ⟨_, del_hooks hR, hK⟩

/-- The two outcomes of `apply_factoring`. -/
theorem applyFactoring_cases (P : Solver → Factoring → Prop) {u : Solver} {fq : Factoring} {sched : Heap} {q : Nat}
    (hf : FreshPre u) (ha : 0 < fq.allocated) (hd : ApplyPre u fq q)
    (H0 : ∀ u1, u.freshLiteral hf = (INVALID_LIT, u1) → P u1 fq)
    (H : ∀ fresh u1 (hr : u.freshLiteral hf = (fresh, u1)) (hne : fresh ≠ INVALID_LIT),
      P (deleteDown (({ fq with fresh := fq.fresh.push fresh } : Factoring).flushAll q).quotients q
          ((INC! u1 factored).addClauses (({ fq with fresh := fq.fresh.push fresh } : Factoring).flushAll q).quotients
            q fresh) (hd hf fresh u1 hr hne))
        ((({ fq with fresh := fq.fresh.push fresh } : Factoring).flushAll q).resizeFactoring (NOT fresh)
          (by rw [Factoring.flushAll_allocated]; exact ha))) :
    P (u.applyFactoring fq sched q hf ha hd).2.1 (u.applyFactoring fq sched q hf ha hd).2.2.1 := by
  unfold applyFactoring
  split
  rename_i fresh s1 hr
  dsimp only
  split
  · rename_i hi
    have e : fresh = INVALID_LIT := by simpa using hi
    subst e
    exact H0 s1 hr
  · rename_i hi
    exact H fresh s1 hr (by simpa using hi)

theorem fj_apply {s : Solver} {sched : Heap} {f : Factoring} (hP : FacRoundPre s f) {first : Lit} {q : Nat}
    (hf : FreshPre (s.quotients f first hP).2.1) (ha : 0 < (s.quotients f first hP).1.allocated)
    (hd : ApplyPre (s.quotients f first hP).2.1 (s.quotients f first hP).1 q)
    (hA : s.isActive (IDX first) = true) (h : FJ Φ0 E s sched f) (hq : (s.quotients f first hP).2.2 = some q) :
    FJ Φ0 E (applyRound (s.quotients f first hP).2.1 (s.quotients f first hP).1 sched q hf ha hd).2.1
      (applyRound (s.quotients f first hP).2.1 (s.quotients f first hP).1 sched q hf ha hd).2.2.1
      (applyRound (s.quotients f first hP).2.1 (s.quotients f first hP).1 sched q hf ha hd).2.2.2 := by
  obtain ⟨Φ, hI, hm, hF, hfr⟩ := h.round hA
  have Q := quotients_spec hP hI hm hF hA
  have hfr' := Q.freshOK hfr
  generalize s.quotients f first hP = r at Q hq hf ha hd hfr' ⊢
  obtain ⟨fq, u, best⟩ := r
  dsimp only at Q hq hf ha hd hfr' ⊢
  have hlt := Q.best q hq
  unfold applyRound
  dsimp only
  refine applyFactoring_cases (fun s' f' => FJ Φ0 E (s'.releaseMarks f').2 _ (s'.releaseMarks f').1) hf ha hd ?_ ?_
  · intro u1 hr
    have e := fresh_invalid Q.fi hf (by rw [hr])
    rw [hr] at e
    have e' : u1 = u := e
    rw [e']
    exact fj_release Q.fi Q.mfac Q.counted Q.nounted Q.qlauses (by rw [Q.initial]; exact hF.initial)
      (by rw [Q.allocated]; exact hF.allocated) hfr' _
  intro fresh u1 hr hne
  have M := flushAll_mx (f := { fq with fresh := fq.fresh.push fresh }) Q.qm hlt
  have hO := fresh_spec (round_fi Q.fi M.1) hf (by rw [hr]; exact hne)
    (Q.fi.imports_pos_of_active (Q.qm.act 0 Q.qm.ne))
  rw [hr] at hO
  dsimp only at hO
  obtain ⟨hR, hK⟩ := round_apply Q.fi Q.qm hlt hO
  have hD := deleteDown_K (del_hooks hR) q _ (hd hf fresh u1 hr hne) hK
  generalize deleteDown _ q _ (hd hf fresh u1 hr hne) = t at hD ⊢
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := resizeFactoring_fields
    (({ fq with fresh := fq.fresh.push fresh } : Factoring).flushAll q) (NOT fresh)
    (by rw [Factoring.flushAll_allocated]; exact ha)
  obtain ⟨-, m2, m3, m4, m5, m6, m7, m8⟩ := M
  have hIt : FI Φ0 E (roundF Φ u (({ fq with fresh := fq.fresh.push fresh } : Factoring).flushAll q).quotients q) t :=
    ⟨hD.di, hD.wl, hD.nv, hD.trail, fun hn => Q.fi.unsat (facF_unsat (mx_qR Q.fi hR.mx) hn), hD.cov⟩
  refine fj_release hIt ?_ (by rw [z2, m4]; exact Q.counted) (by rw [z3, m5]; exact Q.nounted)
    (by rw [z4, m6]; exact Q.qlauses) (by rw [z5, m7]; show INVALID_LIT > fq.initial; rw [Q.initial]; exact hF.initial)
    z7 ?_ _
  · intro j hj
    rw [hD.marks, hO.marks] at hj
    obtain ⟨p, hp, hpj⟩ := Q.mfac j hj
    refine ⟨p, by rw [z1, m2]; exact hp, ?_⟩
    rw [z1, m3 p hp]; exact hpj
  · rw [z6, m8]
    exact freshOK_round hfr' hO hD.vars hD.act hD.asg

theorem fk_start {s : Solver} (h : FK Φ0 E s) (limit : UInt64) :
    FJ Φ0 E s s.scheduleFactorization (s.initFactoring limit) := by
  obtain ⟨Φ, hI, hm⟩ := h
  have hvb := hI.di.shd.inv.ws.varsBound
  simp only [dsh] at hvb
  have hi : INVALID_LIT > (s.initFactoring limit).initial := by
    show UInt32.ofNat (2 * s.vars.toNat) < INVALID_LIT
    have h1 : (UInt32.ofNat (2 * s.vars.toNat)).toNat = 2 * s.vars.toNat :=
      UInt32.toNat_ofNat_of_lt' (by show 2 * s.vars.toNat < 4294967296; omega)
    have h2 : INVALID_LIT.toNat = 4294967295 := rfl
    rw [UInt32.lt_iff_toNat_lt, h1, h2]; omega
  refine ⟨Φ, hI, hm, fun hv => ⟨rfl, rfl, rfl, rfl, hi, ?_⟩, rfl, hi, ?_⟩
  · show 0 < 2 * s.vars.toNat; omega
  · show FreshOK s #[]
    unfold FreshOK; simp

/-- The hooks of factorization. -/
theorem factorHooks (Φ0 : (Nat → Bool) → Prop) (E : Solver) : FactorHooks (FK Φ0 E) (FJ Φ0 E) where
  loop := {
    pre := fun _ _ _ h => fj_pre h
    pop := fun _ _ _ h _ => h
    skip := fun _ _ _ h first => fj_skip h first
    none := fun _ _ _ hP _ hA h => fj_none hP hA h
    fresh := fun _ _ _ hP _ hA h => fj_fresh hP hA h
    del := fun _ _ _ hP _ _ hA h hq => fj_del hP hA h hq
    apply := fun _ _ _ hP _ _ hf ha hd hA h hq => fj_apply hP hf ha hd hA h hq }
  start := fun _ limit h => fk_start h limit
  adjust := fun _ _ _ h => by obtain ⟨_, hI, _, _, _, _, hF⟩ := h; exact adjust_pre hI hF
  resume := fun _ _ _ ha h => by
    obtain ⟨_, hI, hm, _, _, _, hF⟩ := h; exact factor_resumePre (adjust_fi hI hF ha) hm

/-! ### The end of factorization -/

/-- The state after `run_factorization`. -/
structure RunRes (P0 : (Nat → Bool) → Prop) (E0 : Solver) (v : Solver) : Prop where
  unsat : v.inconsistent = true → ¬ ∃ β, P0 β
  good : v.inconsistent = false → ∃ Φ, SearchInv Φ v ∧ ((¬ ∃ β, Φ β) → ¬ ∃ β, P0 β) ∧
    (v.outOfResources = false → CovRel E0 v) ∧ v.propagate = v.trailL.length ∧ v.asg.unflushed = 0 ∧
    AllBF (2 * v.vars.toNat) v.watches
  level : v.level = 0

theorem resume_res (r : Solver × Heap × Factoring) (hJ : FJ Φ0 E r.1 r.2.1 r.2.2)
    (ha : AdjustPre r.1 r.2.2.fresh) (hr : ResumePre (r.1.adjustFresh r.2.2.fresh ha) .empty) :
    RunRes Φ0 E ((r.1.adjustFresh r.2.2.fresh ha).resumeSparseMode .empty hr) := by
  obtain ⟨Φ, hI, hm, -, -, -, hF⟩ := hJ
  have hI' := adjust_fi hI hF ha
  obtain ⟨a, b, c, d, -⟩ := factor_resume hI' hm hr
  refine ⟨fun e => hI'.unsat (a e), fun e => ?_, c⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := b e
  exact ⟨Φ, b1, hI'.unsat, fun ho => (hI'.cov (by rw [← d]; exact ho)).trans b4, b2, b3, b5⟩

theorem runFactorization_res {s : Solver} (limit : UInt64) (h : RunOK s) (hK : FK Φ0 E s) :
    RunRes Φ0 E (s.runFactorization limit h).2 := by
  unfold runFactorization
  dsimp only
  exact resume_res _ (runLoop_rec (FJ Φ0 E) (fun _ _ _ _ _ h => h) (fun _ _ _ first _ h => fj_skip h first)
    (fun _ _ _ hP _ hA _ _ h => fj_none hP hA h)
    (fun _ _ _ hP _ _ hf ha hd hA _ hq h => fj_apply hP hf ha hd hA h hq)
    s _ _ (h.start limit) (fk_start hK limit)) _ _

theorem RunRes.limits {v : Solver} (R : RunRes Φ0 E v) (L : Limits) : RunRes Φ0 E { v with limits := L } := by
  have hs : SFr { v with limits := L } v := by sf_rfl
  refine ⟨R.unsat, fun e => ?_, R.level⟩
  obtain ⟨Φ, a, b, c, d, g, k⟩ := R.good e
  exact ⟨Φ, hs.searchInv a, b, fun ho => (c ho).trans (hs.imono.cov (hs.searchInv a).inv.core), d, g, k⟩

end Hooks

variable {Φ : (Nat → Bool) → Prop}

theorem factorStart_K {s0 t : Solver} (h : PGood Φ s0 t) (hc : t.inconsistent = false) :
    FK Φ t t.factorStart := by
  obtain ⟨a, b, -⟩ := factorStart_spec h hc
  exact ⟨Φ, a, b⟩

/-- The certificate of `kissat_factor` from the invariant of probing. -/
theorem factorPre_of {s0 t : Solver} (h : PGood Φ s0 t) (_hn : t.notPorted = false) : FactorPre t :=
  fun hc _ _ => ⟨FK Φ t, FJ Φ t, factorHooks Φ t, factorStart_K h hc⟩

theorem factor_end {s0 t v : Solver} (h : PGood Φ s0 t) (hc : t.inconsistent = false) (R : RunRes Φ t v) :
    PResX Φ s0 (if v.outOfResources then { v with notPorted := true } else v) := by
  split
  · exact Or.inl rfl
  · rename_i ho
    have ho' : v.outOfResources = false := by simpa using ho
    obtain ⟨-, hC, -⟩ := h.2 hc
    refine Or.inr ⟨fun e => ⟨R.unsat e, R.level⟩, fun e => ?_⟩
    obtain ⟨Φ', a, b, c, d, g, -⟩ := R.good e
    exact ⟨Φ', a, ⟨fun x => hC.unsat (b x), hC.cov.trans (c ho')⟩, R.level, d, g⟩

theorem factor_endLcw {Φ0 : (Nat → Bool) → Prop} {E v : Solver} (R : RunRes Φ0 E v) :
    (if v.outOfResources then { v with notPorted := true } else v).inconsistent = false →
      LcwOK (if v.outOfResources then { v with notPorted := true } else v) := by
  have k : v.inconsistent = false → AllBF (2 * v.vars.toNat) v.watches := fun e => by
    obtain ⟨_, -, -, -, -, -, g⟩ := R.good e; exact g
  split
  · exact fun e _ => k e
  · exact fun e _ => k e

/-- The state after `run_factorization` in `kissat_factor`. -/
theorem factor_run {s0 t : Solver} (h : PGood Φ s0 t) (hc : FactorPre t) (hi : t.inconsistent = false)
    (hf : t.factoring = true) (hm : t.limits.factorMarked < t.stats.literals_factor) :
    RunRes Φ t (t.factorStart.runFactorization (INC! t factorizations).factorLimit (hc hi hf hm)).2 :=
  runFactorization_res _ _ (factorStart_K h hi)

/-- Factorization keeps the invariant of probing. -/
theorem factor_res {s0 t : Solver} (h : PGood Φ s0 t) (_hn : t.notPorted = false) (hc : FactorPre t) :
    PResX Φ s0 (t.factor hc) := by
  unfold factor
  split
  · exact Or.inr h.x
  split
  · exact Or.inr h.x
  split
  · exact Or.inr h.x
  rename_i hi hf hm
  have hi' : t.inconsistent = false := by simpa using hi
  have hf' : t.factoring = true := by simpa using hf
  have hm' : t.limits.factorMarked < t.stats.literals_factor := by simpa using hm
  have R := factor_run h hc hi' hf' hm'
  dsimp only
  obtain ⟨X, hX⟩ : ∃ X, t.factorStart.runFactorization (INC! t factorizations).factorLimit (hc hi' hf' hm') = X :=
    ⟨_, rfl⟩
  rw [hX] at R ⊢
  obtain ⟨c, v⟩ := X
  dsimp only at R ⊢
  refine factor_end h hi' ?_
  split
  · exact R.limits _
  · exact R

/-- Factorization keeps binaries-first watch lists. -/
theorem factor_lcw {s0 t : Solver} (h : PGood Φ s0 t) (_hn : t.notPorted = false) (hc : FactorPre t)
    (hl : t.inconsistent = false → LcwOK t) : (t.factor hc).inconsistent = false → LcwOK (t.factor hc) := by
  unfold factor
  split
  · exact hl
  split
  · exact hl
  split
  · exact hl
  rename_i hi hf hm
  have hi' : t.inconsistent = false := by simpa using hi
  have hf' : t.factoring = true := by simpa using hf
  have hm' : t.limits.factorMarked < t.stats.literals_factor := by simpa using hm
  have R := factor_run h hc hi' hf' hm'
  dsimp only
  obtain ⟨X, hX⟩ : ∃ X, t.factorStart.runFactorization (INC! t factorizations).factorLimit (hc hi' hf' hm') = X :=
    ⟨_, rfl⟩
  rw [hX] at R ⊢
  obtain ⟨c, v⟩ := X
  dsimp only at R ⊢
  refine factor_endLcw (Φ0 := Φ) (E := t) ?_
  split
  · exact R.limits _
  · exact R

theorem facStep_resX {s0 t : Solver} (h : PResX Φ s0 t) (hc : t.notPorted = false → FactorPre t) :
    PResX Φ s0 (facStep t hc) := by
  refine h.bind fun Φ' s q => ?_
  unfold facStep
  split
  · exact Or.inl (by assumption)
  · rename_i hn
    have hn' : t.notPorted = false := by simpa using hn
    rcases q with q | q
    · rw [hn'] at q; exact absurd q (by decide)
    · exact factor_res q hn' _

end Solver
end LeanKissat
