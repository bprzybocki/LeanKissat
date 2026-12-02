import LeanKissat.Proofs.ElimFrame

/-!
# Generating the resolvents (`resolve.c`)

The literal scans of `generate_resolvents`: the first antecedent (`satLit`), the second
antecedent (`resolveSecond`, with the literals of the first one marked) and the literals of the
first antecedent in the resolvent (`pushFirst`).
-/

namespace LeanKissat
namespace Solver

section Scan
variable {Φ : (Nat → Bool) → Prop}

theorem arr_get!_mem {cs : Array Lit} {i : Nat} (h : i < cs.size) : cs[i]! ∈ cs.toList := by
  rw [getElem!_pos cs i h]; exact Array.getElem_mem_toList h

theorem satLit_spec {s : Solver} (hc : s.Core) (lit : Lit) (cs : Array Lit) :
    ∀ m i, cs.size - i = m →
      (∀ o, s.satLit lit cs i = some o → o ∈ cs.toList ∧ o ≠ lit ∧ s.IsTrue o) ∧
      (s.satLit lit cs i = none → ∀ k, i ≤ k → k < cs.size → cs[k]! ≠ lit → ¬ s.IsTrue cs[k]!) := by
  intro m
  induction m with
  | zero =>
    intro i hm
    rw [satLit, ite_eq_right (by omega)]
    exact ⟨fun o h => absurd h (by simp), fun _ k hk hk' => absurd hk' (by omega)⟩
  | succ m ih =>
    intro i hm
    have hi : i < cs.size := by omega
    obtain ⟨a1, a2⟩ := ih (i + 1) (by omega)
    rw [satLit, ite_eq_left hi]
    dsimp only
    by_cases e1 : (cs[i]! == lit) = true
    · rw [ite_eq_left e1]
      have e1' : cs[i]! = lit := by simpa using e1
      refine ⟨a1, fun h k hk hk' hne => ?_⟩
      by_cases e : k = i
      · subst e; exact absurd e1' hne
      · exact a2 h k (by omega) hk' hne
    rw [ite_eq_right e1]
    have e1' : cs[i]! ≠ lit := by simpa using e1
    by_cases e2 : vPos (s.value cs[i]!) = true
    · rw [ite_eq_left e2]
      exact ⟨fun o h => by cases h; exact ⟨arr_get!_mem hi, e1', (vpos_val hc _).mp e2⟩,
        fun h => absurd h (by simp)⟩
    rw [ite_eq_right e2]
    refine ⟨a1, fun h k hk hk' hne => ?_⟩
    by_cases e : k = i
    · subst e; exact fun ht => e2 ((vpos_val hc _).mpr ht)
    · exact a2 h k (by omega) hk' hne

/-- The outcome of the scan of the second antecedent: the pushed literals `R`. -/
def RSOut (s : Solver) (notLit : Lit) (ds : Array Lit) (C' : List Lit) (i : Nat) (res : Array Lit)
    (r : Bool × Option Lit × Array Lit) : Prop :=
  (r.1 = true → ∃ R, r.2.2.toList = res.toList ++ R ∧ R.Sublist (ds.toList.drop i) ∧
    (∀ x ∈ R, x ≠ notLit ∧ ¬ s.IsTrue x ∧ ¬ s.IsFalse x ∧ x ∉ C' ∧ NOT x ∉ C') ∧
    ∀ k, i ≤ k → k < ds.size → ds[k]! ≠ notLit → s.IsFalse ds[k]! ∨ ds[k]! ∈ C' ∨ ds[k]! ∈ R) ∧
  (r.1 = false → (∃ o, r.2.1 = some o ∧ o ∈ ds.toList ∧ o ≠ notLit ∧ s.IsTrue o) ∨
    (r.2.1 = none ∧ ∃ y ∈ ds.toList, y ≠ notLit ∧ NOT y ∈ C')) ∧
  ∃ L, r.2.2.toList = res.toList ++ L

theorem resolveSecond_spec {s : Solver} (hc : s.Core) (notLit : Lit) (ds : Array Lit) (C' : List Lit)
    (hm : ∀ x ∈ ds.toList, x ≠ notLit → (s.marks.get! x.toNat ≠ 0 ↔ x ∈ C') ∧
      (s.marks.get! (NOT x).toNat ≠ 0 ↔ NOT x ∈ C')) :
    ∀ m i res, ds.size - i = m → RSOut s notLit ds C' i res (s.resolveSecond notLit ds i res) := by
  intro m
  induction m with
  | zero =>
    intro i res hm0
    rw [resolveSecond, ite_eq_right (by omega)]
    refine ⟨fun _ => ⟨[], by simp, by simp, by simp, fun k hk hk' => absurd hk' (by omega)⟩,
      fun h => absurd h (by simp), ⟨[], by simp⟩⟩
  | succ m ih =>
    intro i res hm0
    have hi : i < ds.size := by omega
    have hmem := arr_get!_mem hi
    have hdrop : ds.toList.drop i = ds[i]! :: ds.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]
      congr 1
      rw [getElem!_pos ds i hi]; simp
    rw [resolveSecond, ite_eq_left hi]
    dsimp only
    -- skipping the current literal
    have skip : ∀ res', (ds[i]! ≠ notLit → ¬ (s.IsFalse ds[i]! ∨ ds[i]! ∈ C') → False) →
        RSOut s notLit ds C' (i + 1) res' (s.resolveSecond notLit ds (i + 1) res') →
        res' = res → RSOut s notLit ds C' i res (s.resolveSecond notLit ds (i + 1) res') := by
      intro res' hcur R e
      subst e
      refine ⟨fun h => ?_, R.2.1, R.2.2⟩
      obtain ⟨L, h1, h2, h3, h4⟩ := R.1 h
      refine ⟨L, h1, by rw [hdrop]; exact h2.cons _, h3, fun k hk hk' hne => ?_⟩
      by_cases e : k = i
      · subst e
        by_cases hh : s.IsFalse ds[k]! ∨ ds[k]! ∈ C'
        · rcases hh with hh | hh
          · exact Or.inl hh
          · exact Or.inr (Or.inl hh)
        · exact (hcur hne hh).elim
      · exact h4 k (by omega) hk' hne
    by_cases e1 : (ds[i]! == notLit) = true
    · rw [ite_eq_left e1]
      have e1' : ds[i]! = notLit := by simpa using e1
      exact skip res (fun hne => absurd e1' hne) (ih (i + 1) res (by omega)) rfl
    rw [ite_eq_right e1]
    have e1' : ds[i]! ≠ notLit := by simpa using e1
    obtain ⟨mk1, mk2⟩ := hm _ hmem e1'
    by_cases e2 : vNeg (s.value ds[i]!) = true
    · rw [ite_eq_left e2]
      exact skip res (fun _ hh => hh (Or.inl ((vneg_val hc _).mp e2))) (ih (i + 1) res (by omega)) rfl
    rw [ite_eq_right e2]
    have hnf : ¬ s.IsFalse ds[i]! := fun h => e2 ((vneg_val hc _).mpr h)
    by_cases e3 : vPos (s.value ds[i]!) = true
    · rw [ite_eq_left e3]
      exact ⟨fun h => absurd h (by simp), fun _ => Or.inl ⟨_, rfl, hmem, e1', (vpos_val hc _).mp e3⟩, ⟨[], by simp⟩⟩
    rw [ite_eq_right e3]
    have hnt : ¬ s.IsTrue ds[i]! := fun h => e3 ((vpos_val hc _).mpr h)
    by_cases e4 : (s.marks.get! ds[i]!.toNat != 0) = true
    · rw [ite_eq_left e4]
      have hin : ds[i]! ∈ C' := mk1.mp (by simpa using e4)
      exact skip res (fun _ hh => hh (Or.inr hin)) (ih (i + 1) res (by omega)) rfl
    rw [ite_eq_right e4]
    have hnin : ds[i]! ∉ C' := fun h => e4 (by simpa using mk1.mpr h)
    by_cases e5 : (s.marks.get! (NOT ds[i]!).toNat != 0) = true
    · rw [ite_eq_left e5]
      exact ⟨fun h => absurd h (by simp), fun _ => Or.inr ⟨rfl, _, hmem, e1', mk2.mp (by simpa using e5)⟩,
        ⟨[], by simp⟩⟩
    rw [ite_eq_right e5]
    have hnn : NOT ds[i]! ∉ C' := fun h => e5 (by simpa using mk2.mpr h)
    have R := ih (i + 1) (res.push ds[i]!) (by omega)
    obtain ⟨L0, hL0⟩ := R.2.2
    refine ⟨fun h => ?_, R.2.1, ⟨ds[i]! :: L0, by rw [hL0, Array.toList_push]; simp⟩⟩
    obtain ⟨L, h1, h2, h3, h4⟩ := R.1 h
    refine ⟨ds[i]! :: L, by rw [h1, Array.toList_push]; simp, by rw [hdrop]; exact h2.cons_cons _,
      fun x hx => ?_, fun k hk hk' hne => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨e1', hnt, hnf, hnin, hnn⟩
      · exact h3 x hx
    · by_cases e : k = i
      · subst e; exact Or.inr (Or.inr (List.mem_cons_self))
      · rcases h4 k (by omega) hk' hne with a | a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ a))

theorem pushFirst_toList (s : Solver) (lit : Lit) (cs : Array Lit) (res : Array Lit) :
    (s.pushFirst lit cs res).toList = res.toList ++ cs.toList.filter (fun o => !(o == lit || vNeg (s.value o))) := by
  unfold pushFirst
  rw [← Array.foldl_toList]
  generalize cs.toList = L
  induction L generalizing res with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases h : (x == lit || vNeg (s.value x)) = true
    · rw [ite_eq_left h, ih]; simp [h]
    · rw [ite_eq_right h, ih, Array.toList_push]
      have h' : (!(x == lit || vNeg (s.value x))) = true := by simpa using h
      rw [ite_eq_left h']; simp

end Scan

/-! ### Resolvents and covered pairs -/

section Res
variable {Φ : (Nat → Bool) → Prop}

/-- The resolvents `Rs`, each followed by `INVALID_LIT`, form the stack `res`. -/
def ResList (res : Array Lit) (Rs : List (List Lit)) : Prop := res.toList = (Rs.map (· ++ [INVALID_LIT])).flatten

/-- The clauses `C` of `lit` and `D` of `NOT lit` are covered: every consistent assignment satisfying
  the true literals of `t` and the resolvents `Rs` satisfies `C` or `D` without the pivot. -/
def Cov2 (t : Solver) (Rs : List (List Lit)) (lit : Lit) (C D : List Lit) : Prop :=
  ∀ τ : Lit → Bool, (∀ x, τ (NOT x) = !τ x) → (∀ x, t.IsTrue x → τ x = true) → (∀ R ∈ Rs, ∃ x ∈ R, τ x = true) →
    (∃ x ∈ C, x ≠ lit ∧ τ x = true) ∨ (∃ y ∈ D, y ≠ NOT lit ∧ τ y = true)

theorem Cov2.mono {t t' : Solver} {Rs Rs' : List (List Lit)} {lit : Lit} {C D : List Lit} (h : Cov2 t Rs lit C D)
    (hT : ∀ x, t.IsTrue x → t'.IsTrue x) (hR : ∀ R ∈ Rs, R ∈ Rs') : Cov2 t' Rs' lit C D :=
  fun τ hn ht hr => h τ hn (fun x hx => ht x (hT x hx)) (fun R hR' => hr R (hR R hR'))

theorem cov2_left {t : Solver} {Rs : List (List Lit)} {lit : Lit} {C D : List Lit} {x : Lit} (hx : x ∈ C)
    (hne : x ≠ lit) (ht : t.IsTrue x) : Cov2 t Rs lit C D :=
  fun _ _ hT _ => Or.inl ⟨x, hx, hne, hT x ht⟩

theorem cov2_right {t : Solver} {Rs : List (List Lit)} {lit : Lit} {C D : List Lit} {y : Lit} (hy : y ∈ D)
    (hne : y ≠ NOT lit) (ht : t.IsTrue y) : Cov2 t Rs lit C D :=
  fun _ _ hT _ => Or.inr ⟨y, hy, hne, hT y ht⟩

/-- A valid resolvent for the elimination of the variable of `lit`. -/
structure ResV (Φ : (Nat → Bool) → Prop) (t : Solver) (lit : Lit) (R : List Lit) : Prop where
  imp : Implied Φ R
  nodup : R.Nodup
  taut : NoTaut R
  valid : ∀ x ∈ R, t.ValidLit x
  act : ∀ x ∈ R, nvF t.flags t.asg (IDX x).toNat = false
  var : ∀ x ∈ R, IDX x ≠ IDX lit

theorem ResV.congr {t t' : Solver} {lit : Lit} {R : List Lit} (h : ResV Φ t lit R) (hv : t'.vars = t.vars)
    (hn : ∀ x ∈ R, nvF t'.flags t'.asg (IDX x).toNat = nvF t.flags t.asg (IDX x).toNat) : ResV Φ t' lit R :=
  ⟨h.imp, h.nodup, h.taut, fun x hx => by unfold ValidLit; rw [hv]; exact h.valid x hx,
    fun x hx => by rw [hn x hx]; exact h.act x hx, h.var⟩

/-- Resolution of two implied clauses on `lit`. -/
theorem implied_resolve {C D : List Lit} {lit : Lit} (hC : Implied Φ C) (hD : Implied Φ D) :
    Implied Φ (C.filter (· ≠ lit) ++ D.filter (· ≠ NOT lit)) := by
  intro β hβ
  obtain ⟨x, hx, hv⟩ := hC β hβ
  by_cases e : x = lit
  · obtain ⟨y, hy, hv'⟩ := hD β hβ
    by_cases e' : y = NOT lit
    · subst e e'; rw [litVal_NOT, hv] at hv'; simp at hv'
    · exact ⟨y, List.mem_append_right _ (List.mem_filter.mpr ⟨hy, by simpa using e'⟩), hv'⟩
  · exact ⟨x, List.mem_append_left _ (List.mem_filter.mpr ⟨hx, by simpa using e⟩), hv⟩

/-- An implied clause keeps being implied without its false literals. -/
theorem DI.implied_sub {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {c c' : List Lit}
    (hi : Implied Φ c) (hs : ∀ y ∈ c, y ∉ c' → t.IsFalse y) : Implied Φ c' := by
  intro β hβ
  obtain ⟨x, hx, hv⟩ := hi β hβ
  by_cases e : x ∈ c'
  · exact ⟨x, e, hv⟩
  · exfalso
    obtain ⟨z, hz, hv'⟩ := h.notImplied (hs x hx e) β hβ
    simp at hz; subst hz; rw [litVal_NOT, hv] at hv'; simp at hv'

end Res

/-! ### Antecedents -/

section AnteC
variable {Φ : (Nat → Bool) → Prop}

/-- An antecedent clause of the literal `l` of the database. -/
structure AnteC (Φ : (Nat → Bool) → Prop) (t : Solver) (l : Lit) (C : List Lit) : Prop where
  imp : Implied Φ C
  nodup : C.Nodup
  taut : NoTaut C
  mem : l ∈ C
  valid : ∀ x ∈ C, t.ValidLit x
  act : ∀ x ∈ C, nvF t.flags t.asg (IDX x).toNat = false

theorem AnteC.congr {t t' : Solver} {l : Lit} {C : List Lit} (h : AnteC Φ t l C) (hv : t'.vars = t.vars)
    (hn : ∀ x, t.ValidLit x → nvF t'.flags t'.asg (IDX x).toNat = nvF t.flags t.asg (IDX x).toNat) :
    AnteC Φ t' l C :=
  ⟨h.imp, h.nodup, h.taut, h.mem, fun x hx => by unfold ValidLit; rw [hv]; exact h.valid x hx,
    fun x hx => by rw [hn x (h.valid x hx)]; exact h.act x hx⟩

/-- The watch `w` of `l` stands for a binary clause or a large irredundant clause. -/
def WOf (t : Solver) (l : Lit) (w : UInt32) : Prop :=
  (watchIsBinary w = true → DBin t l (watchLit w)) ∧
  (watchIsBinary w = false → watchRef w ∈ t.refsL ∧ t.arena.redundant (watchRef w) = false ∧
    (t.arena.garbage (watchRef w) = false → l ∈ t.clauseL (watchRef w)))

/-- The clause of a watch of `l`. -/
def wcl (t : Solver) (l : Lit) (w : UInt32) : List Lit :=
  if watchIsBinary w then [l, watchLit w] else t.clauseL (watchRef w)

/-- The clause of the watch is not garbage. -/
def wlive (t : Solver) (w : UInt32) : Prop := watchIsBinary w = true ∨ t.LiveRef (watchRef w)

theorem watchLits_toList (t : Solver) (l : Lit) (w : UInt32) : (t.watchLits l w).toList = wcl t l w := by
  unfold watchLits wcl
  split
  · rfl
  · rw [lits_toList]; rfl

theorem noTaut_pair {a b : Lit} (hab : b ≠ NOT a) : NoTaut [a, b] := by
  intro x hx hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hn
  rcases hx with rfl | rfl <;> rcases hn with e | e
  · exact NOT_ne' _ e
  · exact hab e.symm
  · exact hab (by rw [← e, NOT_NOT])
  · exact NOT_ne' _ e

theorem DI.ante {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {l : Lit} {w : UInt32}
    (hw : WOf t l w) (hl : wlive t w) : AnteC Φ t l (wcl t l w) := by
  unfold wcl
  split
  · rename_i hb
    obtain ⟨-, va, vb, hne, himp, na, nb⟩ := h.dbin (hw.1 hb)
    have hbt := h.btaut _ _ (hw.1 hb)
    refine ⟨himp, by simp [hne], noTaut_pair hbt, by simp, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact va
      · exact vb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact na
      · exact nb
  · rename_i hb
    have hb' : watchIsBinary w = false := by simpa using hb
    have hr : t.LiveRef (watchRef w) := by
      rcases hl with hl | hl
      · rw [hl] at hb'; simp at hb'
      · exact hl
    obtain ⟨-, hred, hmem⟩ := hw.2 hb'
    obtain ⟨-, hnd, hv⟩ := h.live _ hr
    exact ⟨h.db _ hr, hnd, h.taut _ hr, hmem hr.2, hv, h.act _ hr hred⟩

/-- Learning a unit keeps the activity of the valid variables. -/
theorem DI.learnedUnit_nv {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {x : Lit}
    (hx : t.ValidLit x) (hun : ¬ t.IsTrue x ∧ ¬ t.IsFalse x) (hnv : nvF t.flags t.asg (IDX x).toNat = false) :
    ∀ y, t.ValidLit y → nvF (t.learnedUnit x).flags (t.learnedUnit x).asg (IDX y).toNat =
      nvF t.flags t.asg (IDX y).toNat := by
  have hA : ActF t.flags t.asg t.vars.toNat := h.shd.act.core
  have hN := (actF_solverAssign (W := t) hA h.core hx hun hnv t.probing 0 false UNIT_REASON).2
  exact fun y hy => hN _ hy

theorem mcg_nv (t : Solver) (r : Ref) (v : Nat) :
    nvF (t.markClauseAsGarbage r).flags (t.markClauseAsGarbage r).asg v = nvF t.flags t.asg v := by
  obtain ⟨-, -, -, m4⟩ := markClauseAsGarbage_lf t r
  unfold nvF; rw [mcg_asg, m4]

end AnteC

end Solver
end LeanKissat
