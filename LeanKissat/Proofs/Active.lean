import LeanKissat.Proofs.Justify
import LeanKissat.Proofs.HeapSpec
import LeanKissat.Proofs.QueueVA

/-!
# Active variables

`activate_literal` (flags.c) makes a variable active when it first occurs in an added
clause, and `kissat_mark_fixed_literal` deactivates variables assigned at the root level.
`solver->unassigned` counts the active unassigned variables. With `tumble = 0`
(`kissat_reserve`) all variables are activated before the clauses are added. Otherwise a
variable that occurs only in trivial or satisfied clauses is imported but never activated
(`nvF`: inactive and unassigned).

The invariant `ActF` (on the flags and the assignment):
* `count`: `unassigned` plus the assigned and the never-activated variables is `vars`;
* `shape`: variables assigned above the root level are active;
* `fixd`: the `fixed` flag holds exactly for the variables assigned at the root level;
* `elim`: eliminated variables are inactive, unfixed and unassigned.
-/

namespace LeanKissat
namespace Solver

/-- Variable `v` is active in `flags` (`FLAGS (v)->active`). -/
def actF (f : U32Vec) (v : Nat) : Bool := (f.get! v &&& VarFlags.active) != 0

/-- Variable `v` is fixed (`FLAGS (v)->fixed`). -/
def fixF (f : U32Vec) (v : Nat) : Bool := (f.get! v &&& VarFlags.fixed) != 0

/-- Variable `v` is eliminated (`FLAGS (v)->eliminated`). -/
def elimF (f : U32Vec) (v : Nat) : Bool := (f.get! v &&& VarFlags.eliminated) != 0

/-- The `fixed` and `eliminated` flags. -/
def fxK (f : U32Vec) (v : Nat) : Bool × Bool := (fixF f v, elimF f v)

/-- The `fixed`/`eliminated` flags and the size of the flags array. -/
def fxS (f : U32Vec) := (fxK f, f.size)

/-- Variable `v` is assigned. -/
def asgF (a : Asg) (v : Nat) : Bool := a.values.get! (2 * v) != 0

/-- Variable `v` is inactive and unassigned (never activated). -/
def nvF (f : U32Vec) (a : Asg) (v : Nat) : Bool := !actF f v && !asgF a v

/-- The number of assigned variables below `n`. -/
def cntAF (a : Asg) (n : Nat) : Nat := (List.range n).countP (asgF a)

/-- The number of never-activated variables below `n`. -/
def cntNF (f : U32Vec) (a : Asg) (n : Nat) : Nat := (List.range n).countP (nvF f a)

/-- The activity invariant on `n` variables. -/
structure ActF (f : U32Vec) (a : Asg) (n : Nat) : Prop where
  count : a.unassigned.toNat + cntAF a n + cntNF f a n = n
  shape : ∀ v, v < n → asgF a v = true → a.aLevel.get! v ≠ 0 → actF f v = true
  bound : ∀ v, actF f v = true → v < n
  fixd : ∀ v, v < n → (fixF f v = true ↔ asgF a v = true ∧ a.aLevel.get! v = 0)
  /-- eliminated variables are inactive, unfixed and unassigned -/
  elim : ∀ v, v < n → elimF f v = true → actF f v = false ∧ fixF f v = false ∧ asgF a v = false
  fsize : n ≤ f.size
  hi : ∀ v, n ≤ v → fixF f v = false ∧ elimF f v = false
  /-- fixed variables are deactivated (`kissat_mark_fixed_literal`) -/
  fna : ∀ v, fixF f v = true → actF f v = false

/-- The never-activated variables agree. -/
def NSame (f : U32Vec) (a : Asg) (f' : U32Vec) (a' : Asg) (n : Nat) : Prop :=
  ∀ v, v < n → nvF f' a' v = nvF f a v


/-- A variable that is not never-activated is not eliminated. -/
theorem ActF.elim_of_nv {f : U32Vec} {a : Asg} {n : Nat} (h : ActF f a n) {v : Nat} (hv : v < n)
    (hN : nvF f a v = false) : elimF f v = false := by
  cases e : elimF f v
  · rfl
  · obtain ⟨h1, -, h3⟩ := h.elim v hv e
    unfold nvF at hN; rw [h1, h3] at hN; simp at hN

theorem NSame.refl (f : U32Vec) (a : Asg) (n : Nat) : NSame f a f a n := fun _ _ => rfl

theorem NSame.trans {f a f' a' f'' a'' n} (h1 : NSame f a f' a' n) (h2 : NSame f' a' f'' a'' n) :
    NSame f a f'' a'' n := fun v hv => (h2 v hv).trans (h1 v hv)

theorem fxK_fix {f f' : U32Vec} (h : fxK f' = fxK f) (v : Nat) : fixF f' v = fixF f v :=
  congrArg Prod.fst (congrFun h v)

theorem fxK_elim {f f' : U32Vec} (h : fxK f' = fxK f) (v : Nat) : elimF f' v = elimF f v :=
  congrArg Prod.snd (congrFun h v)

theorem fxK_fixP {f f' : U32Vec} {v : Nat} (h : fxK f' v = fxK f v) : fixF f' v = fixF f v :=
  congrArg Prod.fst h

theorem fxK_elimP {f f' : U32Vec} {v : Nat} (h : fxK f' v = fxK f v) : elimF f' v = elimF f v :=
  congrArg Prod.snd h

theorem ActF.of_act {f f' : U32Vec} {a : Asg} {n : Nat} (he : actF f' = actF f) (hx : fxK f' = fxK f)
    (hs : f'.size = f.size) (h : ActF f a n) : ActF f' a n := by
  have hN : nvF f' a = nvF f a := by funext v; unfold nvF; rw [he]
  refine ⟨?_, fun v hv h1 h2 => ?_, fun v hv => h.bound v (by rw [← he]; exact hv),
    fun v hv => by rw [fxK_fix hx]; exact h.fixd v hv,
    fun v hv he' => by rw [fxK_elim hx] at he'; rw [he, fxK_fix hx]; exact h.elim v hv he',
    by rw [hs]; exact h.fsize, fun v hv => by rw [fxK_fix hx, fxK_elim hx]; exact h.hi v hv,
    fun v hv => by rw [he]; exact h.fna v (by rw [← fxK_fix hx]; exact hv)⟩
  · unfold cntNF; rw [hN]; exact h.count
  · rw [he]; exact h.shape v hv h1 h2

/-! ### Counting over `List.range` -/

theorem countP_disj_le (p q : Nat → Bool) (hd : ∀ w, ¬ (p w = true ∧ q w = true)) :
    ∀ n, (List.range n).countP p + (List.range n).countP q ≤ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    have := hd n
    cases hp : p n <;> cases hq : q n <;> simp_all <;> omega

theorem countP_disj_lt (p q : Nat → Bool) (hd : ∀ w, ¬ (p w = true ∧ q w = true)) (v : Nat)
    (hp : p v = false) (hq : q v = false) :
    ∀ n, v < n → (List.range n).countP p + (List.range n).countP q + 1 ≤ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hv
    rw [List.range_succ, List.countP_append, List.countP_append]
    by_cases e : v = n
    · subst e
      have := countP_disj_le p q hd v
      simp [hp, hq]; omega
    · have := ih (by omega)
      have := hd n
      cases hp' : p n <;> cases hq' : q n <;> simp_all <;> omega

theorem exists_of_countP_lt (p q : Nat → Bool) :
    ∀ n, (List.range n).countP p + (List.range n).countP q < n → ∃ v, v < n ∧ p v = false ∧ q v = false := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [List.range_succ, List.countP_append, List.countP_append] at h
    by_cases hb : p n = false ∧ q n = false
    · exact ⟨n, by omega, hb.1, hb.2⟩
    · have h' : (List.range n).countP p + (List.range n).countP q < n := by
        cases hp : p n <;> cases hq : q n <;> simp_all <;> omega
      obtain ⟨v, hv, h1, h2⟩ := ih h'
      exact ⟨v, by omega, h1, h2⟩

theorem countP_add_le (p q : Nat → Bool) (hd : ∀ v, ¬ (p v = true ∧ q v = true)) :
    ∀ n, (List.range n).countP p + (List.range n).countP q ≤ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    have := hd n
    cases hp : p n <;> cases hq : q n <;> simp_all <;> omega

theorem countP_add_lt (p q : Nat → Bool) (hd : ∀ v, ¬ (p v = true ∧ q v = true)) :
    ∀ n, (∃ v, v < n ∧ p v = false ∧ q v = false) → (List.range n).countP p + (List.range n).countP q < n := by
  intro n
  induction n with
  | zero => intro ⟨v, hv, _⟩; omega
  | succ n ih =>
    intro ⟨v, hv, hp, hq⟩
    rw [List.range_succ, List.countP_append, List.countP_append]
    by_cases e : v = n
    · subst e
      have := countP_add_le p q hd v
      simp [hp, hq]; omega
    · have := ih ⟨v, by omega, hp, hq⟩
      have := hd n
      cases hp' : p n <;> cases hq' : q n <;> simp_all <;> omega

/-- Without unassigned variables, every active variable is assigned. -/
theorem ActF.all_assigned {f : U32Vec} {a : Asg} {n : Nat} (h : ActF f a n) (hu : a.unassigned = 0) :
    ∀ v, v < n → actF f v = true → asgF a v = true := by
  intro v hv ha
  cases e : asgF a v
  · exfalso
    have hc := h.count
    rw [hu] at hc
    have hlt := countP_add_lt (asgF a) (nvF f a) (fun w hw => by
      unfold nvF at hw; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
      rw [hw.1] at hw; exact absurd hw.2.2 (by decide)) n
      ⟨v, hv, e, by unfold nvF; rw [ha]; rfl⟩
    unfold cntAF cntNF at hc
    simp at hc; omega
  · rfl

/-- With unassigned variables left, some active variable is unassigned. -/
theorem ActF.exists_active {f : U32Vec} {a : Asg} {n : Nat} (h : ActF f a n) (hu : a.unassigned ≠ 0) :
    ∃ v, v < n ∧ actF f v = true ∧ asgF a v = false := by
  have hc := h.count
  have hu' : a.unassigned.toNat ≠ 0 := fun e => hu (UInt32.toNat_inj.mp (by simpa using e))
  unfold cntAF cntNF at hc
  obtain ⟨v, hv, h1, h2⟩ := exists_of_countP_lt (asgF a) (nvF f a) n (by omega)
  refine ⟨v, hv, ?_, h1⟩
  unfold nvF at h2; rw [h1] at h2; simpa using h2

theorem countP_range_congr {p q : Nat → Bool} {n : Nat} (h : ∀ v, v < n → p v = q v) :
    (List.range n).countP p = (List.range n).countP q :=
  List.countP_congr (fun v hv => by rw [h v (List.mem_range.mp hv)])

theorem asgF_nvF (f : U32Vec) (a : Asg) (v : Nat) : ¬ (asgF a v = true ∧ nvF f a v = true) := by
  unfold nvF; intro ⟨h1, h2⟩; simp [h1] at h2

theorem cnt_le (f : U32Vec) (a : Asg) (n : Nat) : cntAF a n + cntNF f a n ≤ n :=
  countP_disj_le _ _ (asgF_nvF f a) n

/-! ### Assigning a variable -/

theorem asgF_assign (a : Asg) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32)
    (hb : x.toNat < a.values.size) (hnb : (NOT x).toNat < a.values.size) (v : Nat) :
    asgF (a.assign probing k bb x rr) v = (v == (IDX x).toNat || asgF a v) := by
  unfold asgF
  rw [Asg.assign_values_get! _ _ _ _ _ _ _ hnb hb]
  by_cases e : v = (IDX x).toNat
  · subst e
    rcases two_mul_idx x with h | h <;> rw [h]
    · rw [ite_eq_right (lit_toNat_ne_not x), ite_eq_left rfl]; simp only [beq_self_eq_true, Bool.true_or]; decide
    · rw [ite_eq_left rfl]; simp only [beq_self_eq_true, Bool.true_or]; decide
  · have e1 : 2 * v ≠ (NOT x).toNat := by
      intro h; apply e; have := IDX_toNat (NOT x); rw [IDX_NOT] at this; omega
    have e2 : 2 * v ≠ x.toNat := by
      intro h; apply e; have := IDX_toNat x; omega
    rw [ite_eq_right e1, ite_eq_right e2]
    simp [e]

/-- Assigning an unassigned variable that is not never-activated (with `f'` the flags after the
  optional `kissat_mark_fixed_literal`). -/
theorem actF_assign {f f' : U32Vec} {a : Asg} {n : Nat} (h : ActF f a n)
    {x : Lit} (hx : (IDX x).toNat < n) (hb : x.toNat < a.values.size) (hnb : (NOT x).toNat < a.values.size)
    (hlsz : (IDX x).toNat < a.aLevel.size)
    (hu : asgF a (IDX x).toNat = false) (hN : nvF f a (IDX x).toNat = false)
    (probing : Bool) (k : UInt32) (bb : Bool) (rr : UInt32)
    (hf : ∀ v, v ≠ (IDX x).toNat → actF f' v = actF f v)
    (hk : k ≠ 0 → actF f' (IDX x).toNat = actF f (IDX x).toNat)
    (hfx : ∀ v, v ≠ (IDX x).toNat → fxK f' v = fxK f v)
    (hk0 : k = 0 → fixF f' (IDX x).toNat = true) (hk1 : k ≠ 0 → fixF f' (IDX x).toNat = fixF f (IDX x).toNat)
    (hel : elimF f' (IDX x).toNat = elimF f (IDX x).toNat) (hfs : f'.size = f.size)
    (hka : k = 0 → actF f' (IDX x).toNat = false) :
    ActF f' (a.assign probing k bb x rr) n ∧ NSame f a f' (a.assign probing k bb x rr) n := by
  have hA := asgF_assign a probing k bb x rr hb hnb
  have hact : actF f (IDX x).toNat = true := by
    unfold nvF at hN; rw [hu] at hN; simpa using hN
  have hNS : ∀ v, nvF f' (a.assign probing k bb x rr) v = nvF f a v := by
    intro v
    unfold nvF; rw [hA]
    by_cases e : v = (IDX x).toNat
    · subst e; simp [hact]
    · have e' : (v == (IDX x).toNat) = false := by simpa using e
      rw [hf v e, e']; simp
  have hcntN : cntNF f' (a.assign probing k bb x rr) n = cntNF f a n := by
    unfold cntNF; exact countP_range_congr (fun v _ => hNS v)
  have hcntA : cntAF (a.assign probing k bb x rr) n = cntAF a n + 1 := by
    unfold cntAF
    exact countP_range_update (asgF a) (asgF (a.assign probing k bb x rr)) (IDX x).toNat
      (by rw [hA]; simp) hu (fun w hw => by rw [hA]; simp [hw]) n hx
  have hlt := countP_disj_lt (asgF a) (nvF f a) (asgF_nvF f a) (IDX x).toNat hu hN n hx
  have hc := h.count
  unfold cntAF cntNF at hc
  have hfna : ∀ v, fixF f' v = true → actF f' v = false := by
    intro v hv
    by_cases e : v = (IDX x).toNat
    · subst e
      by_cases hk' : k = 0
      · exact hka hk'
      · rw [hk1 hk'] at hv
        have := (h.fixd _ hx).mp hv; rw [hu] at this; simp at this
    · rw [hf v e]; rw [fxK_fixP (hfx v e)] at hv; exact h.fna v hv
  refine ⟨⟨?_, ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, by rw [hfs]; exact h.fsize,
    fun v hv => by
      have e : v ≠ (IDX x).toNat := by omega
      rw [fxK_fixP (hfx v e), fxK_elimP (hfx v e)]; exact h.hi v hv, hfna⟩, fun v _ => hNS v⟩
  rotate_left 2
  · by_cases e : v = (IDX x).toNat
    · rw [e]; exact hx
    · rw [hf v e] at hv; exact h.bound v hv
  · rw [Asg.assign_aLevel_get!]
    by_cases e : v = (IDX x).toNat
    · subst e
      rw [hA, ite_eq_left ⟨rfl, hlsz⟩]
      simp only [beq_self_eq_true, Bool.true_or, true_and]
      by_cases hk' : k = 0
      · rw [hk0 hk']; simp [hk']
      · rw [hk1 hk']
        have := h.fixd _ hx
        rw [hu] at this
        simp only [Bool.false_eq_true, false_and, iff_false] at this
        simp [this, hk']
    · rw [fxK_fixP (hfx v e), ite_eq_right (fun hc => e hc.1.symm)]
      have hAv : asgF (a.assign probing k bb x rr) v = asgF a v := by rw [hA]; simp [e]
      rw [hAv]; exact h.fixd v hv
  · intro he'
    by_cases e : v = (IDX x).toNat
    · subst e; rw [hel] at he'; have := (h.elim _ hx he').1; rw [hact] at this; exact absurd this (by simp)
    · rw [fxK_elimP (hfx v e)] at he'
      obtain ⟨a1, a2, a3⟩ := h.elim v hv he'
      have hAv : asgF (a.assign probing k bb x rr) v = asgF a v := by rw [hA]; simp [e]
      exact ⟨by rw [hf v e]; exact a1, by rw [fxK_fixP (hfx v e)]; exact a2, by rw [hAv]; exact a3⟩
  · rw [hcntN, hcntA]
    have eu : (a.assign probing k bb x rr).unassigned = a.unassigned - 1 := rfl
    rw [eu]
    have hu1 : 1 ≤ a.unassigned.toNat := by omega
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simpa using hu1)]
    have : (1 : UInt32).toNat = 1 := rfl
    unfold cntAF cntNF; omega
  · intro v hv h1 h2
    rw [Asg.assign_aLevel_get!] at h2
    by_cases e : v = (IDX x).toNat
    · subst e
      by_cases hk0 : k = 0
      · exfalso; apply h2; rw [ite_eq_left ⟨rfl, hlsz⟩]; exact hk0
      · rw [hk hk0]; exact hact
    · rw [hf v e]
      have hv' : asgF a v = true := by rw [hA] at h1; simpa [e] using h1
      have hl : a.aLevel.get! v ≠ 0 := by
        rw [ite_eq_right (fun hc => e hc.1.symm)] at h2; exact h2
      exact h.shape v hv hv' hl

/-! ### Unassigning variables -/

theorem countP_remove (p : Nat → Bool) (n : Nat) : ∀ (S : List Nat), S.Nodup → (∀ v ∈ S, v < n ∧ p v = true) →
    (List.range n).countP (fun v => p v && !(S.contains v)) + S.length = (List.range n).countP p := by
  intro S
  induction S with
  | nil => intro _ _; simp
  | cons v S ih =>
    intro hnd hS
    rw [List.nodup_cons] at hnd
    have h1 := ih hnd.2 (fun w hw => hS w (List.mem_cons_of_mem _ hw))
    have hv := hS v (List.mem_cons_self ..)
    have := countP_range_update (fun w => p w && !((v :: S).contains w)) (fun w => p w && !(S.contains w)) v
      (by simp [hv.2, hnd.1]) (by simp)
      (by intro w hw; simp [hw]) n hv.1
    simp only [List.length_cons]
    omega


/-- Unassigning the variables `S`, all assigned above the root level. -/
theorem actF_unassign {f : U32Vec} {a a' : Asg} {n : Nat} (h : ActF f a n) (S : List Nat) (hS : S.Nodup)
    (hSv : ∀ v ∈ S, v < n ∧ asgF a v = true ∧ a.aLevel.get! v ≠ 0)
    (hA : ∀ v, asgF a' v = (asgF a v && !S.contains v))
    (hu : a'.unassigned = a.unassigned + UInt32.ofNat S.length) (hn : n < 2 ^ 32)
    (hL : a'.aLevel = a.aLevel) :
    ActF f a' n ∧ NSame f a f a' n := by
  have hNS : ∀ v, v < n → nvF f a' v = nvF f a v := by
    intro v hv
    unfold nvF; rw [hA]
    by_cases hm : S.contains v = true
    · have hm' := List.contains_iff_mem.mp hm
      obtain ⟨_, h2, h3⟩ := hSv v hm'
      have := h.shape v hv h2 h3
      simp [this]
    · simp at hm; simp [hm]
  have hcnt := countP_remove (asgF a) n S hS (fun v hv => ⟨(hSv v hv).1, (hSv v hv).2.1⟩)
  have hcntA : cntAF a' n + S.length = cntAF a n := by
    unfold cntAF; rw [countP_range_congr (fun v _ => hA v)]; exact hcnt
  have hcntN : cntNF f a' n = cntNF f a n := by unfold cntNF; exact countP_range_congr hNS
  have hc := h.count
  have hu' : a'.unassigned.toNat = a.unassigned.toNat + S.length := by
    have hS' : S.length ≤ cntAF a n := by unfold cntAF; omega
    have e1 : (UInt32.ofNat S.length).toNat = S.length := by simp; omega
    rw [hu, UInt32.toNat_add, e1, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by rw [hu', hcntN]; omega, fun v hv h1 h2 => ?_, h.bound, fun v hv => ?_,
    fun v hv he' => by obtain ⟨a1, a2, a3⟩ := h.elim v hv he'; exact ⟨a1, a2, by rw [hA]; simp [a3]⟩,
    h.fsize, h.hi, h.fna⟩, hNS⟩
  · rw [hA] at h1; rw [hL] at h2
    simp only [Bool.and_eq_true] at h1
    exact h.shape v hv h1.1 h2
  · rw [hA, hL, h.fixd v hv]
    by_cases hm : S.contains v = true
    · have hm' := List.contains_iff_mem.mp hm
      obtain ⟨_, _, h3⟩ := hSv v hm'
      simp [h3]
    · simp at hm; simp [hm]

/-! ### Solver-level assignment -/

theorem actF_markFixed (s : Solver) (lit : Lit) (v : Nat) (hv : v ≠ (IDX lit).toNat) :
    actF (s.markFixedLiteral lit).flags v = actF s.flags v := by
  unfold actF markFixedLiteral deactivateVariable
  simp only [setVarFlag]
  split <;> simp only [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hv)]

theorem fxK_markFixed (s : Solver) (lit : Lit) (v : Nat) (hv : v ≠ (IDX lit).toNat) :
    fxK (s.markFixedLiteral lit).flags v = fxK s.flags v := by
  unfold fxK fixF elimF markFixedLiteral deactivateVariable
  simp only [setVarFlag]
  split <;> simp only [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hv)]

theorem markFixed_flag_self (s : Solver) (lit : Lit) (hl : (IDX lit).toNat < s.flags.size) :
    (s.markFixedLiteral lit).flags.get! (IDX lit).toNat =
      (s.flags.get! (IDX lit).toNat ||| VarFlags.fixed) &&& ~~~VarFlags.active := by
  unfold markFixedLiteral deactivateVariable
  simp only [setVarFlag, varFlags]
  split <;> simp [U32Vec.get!_set!, hl]

theorem fixF_markFixed_self (s : Solver) (lit : Lit) (hl : (IDX lit).toNat < s.flags.size) :
    fixF (s.markFixedLiteral lit).flags (IDX lit).toNat = true ∧
    elimF (s.markFixedLiteral lit).flags (IDX lit).toNat = elimF s.flags (IDX lit).toNat := by
  unfold fixF elimF; rw [markFixed_flag_self s lit hl]
  generalize s.flags.get! (IDX lit).toNat = w
  simp only [VarFlags.fixed, VarFlags.active, VarFlags.eliminated]
  constructor
  · have : ((w ||| 128) &&& ~~~1) &&& 128 = 128 := by bv_k
    rw [this]; decide
  · have e : ((w ||| 128) &&& ~~~1) &&& 16 = w &&& 16 := by bv_k
    rw [e]

/-- The flags after the optional `kissat_mark_fixed_literal` of an assignment. -/
theorem actF_fix (s : Solver) (x : Lit) (k : UInt32) :
    (∀ v, v ≠ (IDX x).toNat → actF (if k == 0 then s.markFixedLiteral x else s).flags v = actF s.flags v) ∧
    (k ≠ 0 → actF (if k == 0 then s.markFixedLiteral x else s).flags (IDX x).toNat = actF s.flags (IDX x).toNat) := by
  constructor
  · intro v hv; split
    · exact actF_markFixed s x v hv
    · rfl
  · intro hk; rw [ite_eq_right (by simpa using hk)]

/-- The `fixed`/`eliminated` flags after the optional `kissat_mark_fixed_literal`. -/
theorem fxK_fix' (s : Solver) (x : Lit) (k : UInt32) (hl : (IDX x).toNat < s.flags.size) :
    (if k == 0 then s.markFixedLiteral x else s).flags.size = s.flags.size ∧
    (∀ v, v ≠ (IDX x).toNat → fxK (if k == 0 then s.markFixedLiteral x else s).flags v = fxK s.flags v) ∧
    (k = 0 → fixF (if k == 0 then s.markFixedLiteral x else s).flags (IDX x).toNat = true) ∧
    (k ≠ 0 → fixF (if k == 0 then s.markFixedLiteral x else s).flags (IDX x).toNat = fixF s.flags (IDX x).toNat) ∧
    elimF (if k == 0 then s.markFixedLiteral x else s).flags (IDX x).toNat = elimF s.flags (IDX x).toNat ∧
    (k = 0 → actF (if k == 0 then s.markFixedLiteral x else s).flags (IDX x).toNat = false) := by
  refine ⟨?_, fun v hv => ?_, fun hk => ?_, fun hk => ?_, ?_, fun hk => ?_⟩
  · split
    · unfold markFixedLiteral deactivateVariable; simp only [setVarFlag]; split <;> simp
    · rfl
  · split
    · exact fxK_markFixed s x v hv
    · rfl
  · rw [ite_eq_left (by simpa using hk)]; exact (fixF_markFixed_self s x hl).1
  · rw [ite_eq_right (by simpa using hk)]
  · split
    · exact (fixF_markFixed_self s x hl).2
    · rfl
  · rw [ite_eq_left (by simpa using hk)]
    unfold actF; rw [markFixed_flag_self s x hl]
    generalize s.flags.get! (IDX x).toNat = w
    simp only [VarFlags.fixed, VarFlags.active]
    have : ((w ||| 128) &&& ~~~1) &&& 1 = 0 := by bv_k
    rw [this]; rfl

/-- An unassigned literal has an unassigned variable. -/
theorem asgF_of_unassigned {s : Solver} (hc : s.Core) {x : Lit} (hun : ¬ s.IsTrue x ∧ ¬ s.IsFalse x) :
    asgF s.asg (IDX x).toNat = false := by
  have hx0 : s.asg.values.get! x.toNat = 0 := by
    rcases hc.domain x.toNat with e | e | e
    · exact e
    · exact absurd e hun.1
    · exact absurd e hun.2
  have hnx0 : s.asg.values.get! (NOT x).toNat = 0 := by
    have hnt : ¬ s.IsTrue (NOT x) := by
      intro h; have := (hc.valCons (NOT x)).1.mp h; rw [NOT_NOT] at this; exact hun.2 this
    have hnf : ¬ s.IsFalse (NOT x) := by
      intro h; have := (hc.valCons x).1.mpr h; exact hun.1 this
    rcases hc.domain (NOT x).toNat with e | e | e
    · exact e
    · exact absurd e hnt
    · exact absurd e hnf
  unfold asgF
  rcases two_mul_idx x with e | e <;> rw [e]
  · rw [hx0]; rfl
  · rw [hnx0]; rfl

/-- A false literal has an assigned variable. -/
theorem asgF_of_false {s : Solver} (hc : s.Core) {x : Lit} (hf : s.IsFalse x) : asgF s.asg (IDX x).toNat = true := by
  have h1 : s.asg.values.get! x.toNat ≠ 0 := by unfold IsFalse at hf; rw [hf]; decide
  have h2 : s.asg.values.get! (NOT x).toNat ≠ 0 := by
    have : s.IsTrue (NOT x) := (hc.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hf)
    unfold IsTrue at this; rw [this]; decide
  unfold asgF
  rcases two_mul_idx x with e | e <;> rw [e]
  · exact bne_iff_ne.mpr h1
  · exact bne_iff_ne.mpr h2

/-- A literal false above the root level has an active variable. -/
theorem act_of_false {s : Solver} (hA : ActF s.flags s.asg s.vars.toNat) (hc : s.Core) {x : Lit}
    (hv : s.ValidLit x) (hf : s.IsFalse x) (hl : 0 < s.lvl x) : actF s.flags (IDX x).toNat = true :=
  hA.shape _ hv (asgF_of_false hc hf) (by
    intro e; unfold lvl at hl; rw [e] at hl; exact absurd hl (by decide))

/-- A false literal is not never-activated. -/
theorem nv_of_false {s : Solver} (hc : s.Core) {x : Lit} (hf : s.IsFalse x) :
    nvF s.flags s.asg (IDX x).toNat = false := by
  unfold nvF; rw [asgF_of_false hc hf]; simp

/-- Assigning an unassigned valid literal whose variable is not never-activated. -/
theorem actF_assignS {f f' : U32Vec} {s : Solver} (h : ActF f s.asg s.vars.toNat) (hc : s.Core)
    {x : Lit} (hx : s.ValidLit x) (hun : ¬ s.IsTrue x ∧ ¬ s.IsFalse x)
    (hN : nvF f s.asg (IDX x).toNat = false) (probing : Bool) (k : UInt32) (bb : Bool) (rr : UInt32)
    (hf : ∀ v, v ≠ (IDX x).toNat → actF f' v = actF f v)
    (hk : k ≠ 0 → actF f' (IDX x).toNat = actF f (IDX x).toNat)
    (hfx : ∀ v, v ≠ (IDX x).toNat → fxK f' v = fxK f v)
    (hk0 : k = 0 → fixF f' (IDX x).toNat = true) (hk1 : k ≠ 0 → fixF f' (IDX x).toNat = fixF f (IDX x).toNat)
    (hel : elimF f' (IDX x).toNat = elimF f (IDX x).toNat) (hfs : f'.size = f.size)
    (hka : k = 0 → actF f' (IDX x).toNat = false) :
    ActF f' (s.asg.assign probing k bb x rr) s.vars.toNat ∧
      NSame f s.asg f' (s.asg.assign probing k bb x rr) s.vars.toNat := by
  have h1 := validLit_lt hx
  have h2 := validLit_lt (validLit_not hx)
  have hs := hc.sizes
  exact actF_assign h hx (by unfold Sizes at hs; omega) (by unfold Sizes at hs; omega)
    (by unfold Sizes at hs; unfold ValidLit at hx; omega) (asgF_of_unassigned hc hun) hN probing k bb rr hf hk
    hfx hk0 hk1 hel hfs hka

/-! ### Flag updates that keep the active bits -/

theorem actF_set_or (f : U32Vec) (i : Nat) (b : UInt32) (hb : b &&& VarFlags.active = 0) :
    actF (f.set! i (f.get! i ||| b)) = actF f := by
  funext v
  unfold actF
  rw [U32Vec.get!_set!]
  split
  · rename_i h; rw [h.1]
    generalize f.get! v = w
    have e : (w ||| b) &&& VarFlags.active = w &&& VarFlags.active := by
      revert hb; unfold VarFlags.active; intro hb; bv_k
    rw [e]
  · rfl

theorem actF_markFlagBit (p : U32Vec × Counters) (i : Nat) (bit : UInt32) (c : Nat)
    (hb : bit &&& VarFlags.active = 0) : actF (markFlagBit p i bit c).1 = actF p.1 := by
  unfold markFlagBit; split
  · exact actF_set_or _ _ _ hb
  · rfl

theorem actF_markAddedLiteral (s : Solver) (lit : Lit) :
    actF (s.markAddedLiteral lit).flags = actF s.flags := by
  show actF (markAddedFlags s.flags s.stats lit).1 = _
  unfold markAddedFlags
  dsimp only
  rw [actF_markFlagBit _ _ _ _ (by
      cases NEGATED lit <;> decide),
    actF_markFlagBit _ _ _ _ (by decide)]

theorem actF_markRemovedLiteral (s : Solver) (lit : Lit) :
    actF (s.markRemovedLiteral lit).flags = actF s.flags := by
  unfold markRemovedLiteral
  dsimp only
  split
  · rfl
  split
  · show actF (s.setVarFlag (IDX lit) VarFlags.eliminate true).flags = _
    simp only [setVarFlag, ite_true, varFlags]
    exact actF_set_or _ _ _ (by decide)
  · rfl

theorem actF_markAddedLiterals (L : List Lit) : ∀ s : Solver,
    actF (L.foldl markAddedLiteral s).flags = actF s.flags := by
  induction L with
  | nil => intro s; rfl
  | cons x xs ih => intro s; rw [List.foldl_cons, ih, actF_markAddedLiteral]

theorem actF_markRemovedLiterals (L : List Lit) : ∀ s : Solver,
    actF (L.foldl markRemovedLiteral s).flags = actF s.flags := by
  induction L with
  | nil => intro s; rfl
  | cons x xs ih => intro s; rw [List.foldl_cons, ih, actF_markRemovedLiteral]

theorem actF_newLargeClause (s : Solver) (o red : Bool) (g : UInt32) (lits : U32Vec) (hw : s.watching = true) :
    actF (s.newLargeClause o red g lits).2.flags = actF s.flags := by
  unfold newLargeClause
  dsimp only
  split
  · rfl
  · dsimp only
    rw [hw]; simp only [ite_true]
    split
    · split <;> rfl
    · show actF (markAddedLiterals _ lits.toArray).flags = _
      unfold markAddedLiterals
      rw [← Array.foldl_toList, actF_markAddedLiterals]
      rfl

theorem actF_newBinaryClauseAux (s : Solver) (o w : Bool) (a b : Lit) :
    actF (s.newBinaryClauseAux o w a b).flags = actF s.flags := by
  unfold newBinaryClauseAux
  split
  · show actF ((((s.watchBinary a b).markAddedLiteral a).markAddedLiteral b)).flags = _
    rw [actF_markAddedLiteral, actF_markAddedLiteral]; rfl
  · show actF (((s.markAddedLiteral a).markAddedLiteral b)).flags = _
    rw [actF_markAddedLiteral, actF_markAddedLiteral]

theorem fxS_set_or (f : U32Vec) (i : Nat) (b : UInt32) (hb : b &&& (VarFlags.fixed ||| VarFlags.eliminated) = 0) :
    fxS (f.set! i (f.get! i ||| b)) = fxS f := by
  unfold fxS fxK fixF elimF
  simp only [U32Vec.size_set!, Prod.mk.injEq, and_true]
  funext v
  rw [U32Vec.get!_set!]
  split
  · rename_i h; rw [h.1]
    generalize f.get! v = w
    revert hb; simp only [VarFlags.fixed, VarFlags.eliminated]; intro hb
    have e1 : (w ||| b) &&& 128 = w &&& 128 := by bv_k
    have e2 : (w ||| b) &&& 16 = w &&& 16 := by bv_k
    rw [e1, e2]
  · rfl

theorem fxS_markFlagBit (p : U32Vec × Counters) (i : Nat) (bit : UInt32) (c : Nat)
    (hb : bit &&& (VarFlags.fixed ||| VarFlags.eliminated) = 0) : fxS (markFlagBit p i bit c).1 = fxS p.1 := by
  unfold markFlagBit; split
  · exact fxS_set_or _ _ _ hb
  · rfl

theorem fxS_markAddedLiteral (s : Solver) (lit : Lit) :
    fxS (s.markAddedLiteral lit).flags = fxS s.flags := by
  show fxS (markAddedFlags s.flags s.stats lit).1 = _
  unfold markAddedFlags
  dsimp only
  rw [fxS_markFlagBit _ _ _ _ (by
      cases NEGATED lit <;> decide),
    fxS_markFlagBit _ _ _ _ (by decide)]

theorem fxS_markRemovedLiteral (s : Solver) (lit : Lit) :
    fxS (s.markRemovedLiteral lit).flags = fxS s.flags := by
  unfold markRemovedLiteral
  dsimp only
  split
  · rfl
  split
  · show fxS (s.setVarFlag (IDX lit) VarFlags.eliminate true).flags = _
    simp only [setVarFlag, ite_true, varFlags]
    exact fxS_set_or _ _ _ (by decide)
  · rfl

theorem fxS_markAddedLiterals (L : List Lit) : ∀ s : Solver,
    fxS (L.foldl markAddedLiteral s).flags = fxS s.flags := by
  induction L with
  | nil => intro s; rfl
  | cons x xs ih => intro s; rw [List.foldl_cons, ih, fxS_markAddedLiteral]

theorem fxS_markRemovedLiterals (L : List Lit) : ∀ s : Solver,
    fxS (L.foldl markRemovedLiteral s).flags = fxS s.flags := by
  induction L with
  | nil => intro s; rfl
  | cons x xs ih => intro s; rw [List.foldl_cons, ih, fxS_markRemovedLiteral]

theorem fxS_newLargeClause (s : Solver) (o red : Bool) (g : UInt32) (lits : U32Vec) (hw : s.watching = true) :
    fxS (s.newLargeClause o red g lits).2.flags = fxS s.flags := by
  unfold newLargeClause
  dsimp only
  split
  · rfl
  · dsimp only
    rw [hw]; simp only [ite_true]
    split
    · split <;> rfl
    · show fxS (markAddedLiterals _ lits.toArray).flags = _
      unfold markAddedLiterals
      rw [← Array.foldl_toList, fxS_markAddedLiterals]
      rfl

theorem fxS_newBinaryClauseAux (s : Solver) (o w : Bool) (a b : Lit) :
    fxS (s.newBinaryClauseAux o w a b).flags = fxS s.flags := by
  unfold newBinaryClauseAux
  split
  · show fxS ((((s.watchBinary a b).markAddedLiteral a).markAddedLiteral b)).flags = _
    rw [fxS_markAddedLiteral, fxS_markAddedLiteral]; rfl
  · show fxS (((s.markAddedLiteral a).markAddedLiteral b)).flags = _
    rw [fxS_markAddedLiteral, fxS_markAddedLiteral]

theorem hq_markAddedLiterals (L : List Lit) : ∀ s : Solver,
    (L.foldl markAddedLiteral s).queue = s.queue ∧ (L.foldl markAddedLiteral s).scores = s.scores ∧
    (L.foldl markAddedLiteral s).stable = s.stable := by
  induction L with
  | nil => intro s; exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih => intro s; rw [List.foldl_cons]; exact ih _

theorem hq_newLargeClause (s : Solver) (o red : Bool) (g : UInt32) (lits : U32Vec) (hw : s.watching = true) :
    (s.newLargeClause o red g lits).2.queue = s.queue ∧ (s.newLargeClause o red g lits).2.scores = s.scores ∧
    (s.newLargeClause o red g lits).2.stable = s.stable := by
  unfold newLargeClause
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only
    rw [hw]; simp only [ite_true]
    split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · show (markAddedLiterals _ lits.toArray).queue = _ ∧ (markAddedLiterals _ lits.toArray).scores = _ ∧
        (markAddedLiterals _ lits.toArray).stable = _
      unfold markAddedLiterals
      rw [← Array.foldl_toList]
      exact hq_markAddedLiterals _ _

theorem hq_markAddedLiteral (s : Solver) (lit : Lit) :
    (s.markAddedLiteral lit).queue = s.queue ∧ (s.markAddedLiteral lit).scores = s.scores ∧
    (s.markAddedLiteral lit).stable = s.stable := ⟨rfl, rfl, rfl⟩

theorem hq_newBinaryClauseAux (s : Solver) (o w : Bool) (a b : Lit) :
    (s.newBinaryClauseAux o w a b).queue = s.queue ∧ (s.newBinaryClauseAux o w a b).scores = s.scores ∧
    (s.newBinaryClauseAux o w a b).stable = s.stable := by
  have k : ∀ u : Solver, ((u.markAddedLiteral a).markAddedLiteral b |>.incClause o false true).queue = u.queue ∧
      ((u.markAddedLiteral a).markAddedLiteral b |>.incClause o false true).scores = u.scores ∧
      ((u.markAddedLiteral a).markAddedLiteral b |>.incClause o false true).stable = u.stable := by
    intro u
    obtain ⟨a1, a2, a3⟩ := hq_markAddedLiteral u a
    obtain ⟨b1, b2, b3⟩ := hq_markAddedLiteral (u.markAddedLiteral a) b
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩
  unfold newBinaryClauseAux
  split
  · exact k (s.watchBinary a b)
  · exact k s

/-- The external units, the import and export maps and the extension stack. -/
def unitsKey (s : Solver) := (s.units, s.importLit, s.importBits, s.exportMap, s.extend)

theorem unitsKey_eq {s t : Solver} (hu : t.units = s.units) (hi : t.importLit = s.importLit)
    (hb : t.importBits = s.importBits) (he : t.exportMap = s.exportMap)
    (hx : t.extend = s.extend := by first | rfl | assumption) : unitsKey t = unitsKey s := by
  unfold unitsKey; rw [hu, hi, hb, he, hx]

theorem unitsKey_parts {s t : Solver} (h : unitsKey t = unitsKey s) :
    t.units = s.units ∧ t.importLit = s.importLit ∧ t.importBits = s.importBits ∧ t.exportMap = s.exportMap ∧
    t.extend = s.extend := by
  unfold unitsKey at h; simp only [Prod.mk.injEq] at h; exact h

theorem ukey_markAddedLiterals (L : List Lit) : ∀ s : Solver,
    unitsKey (L.foldl markAddedLiteral s) = unitsKey s := by
  induction L with
  | nil => intro s; rfl
  | cons x xs ih => intro s; rw [List.foldl_cons]; exact (ih _).trans (unitsKey_eq rfl rfl rfl rfl)

theorem ukey_newLargeClause (s : Solver) (o red : Bool) (g : UInt32) (lits : U32Vec) (hw : s.watching = true) :
    unitsKey (s.newLargeClause o red g lits).2 = unitsKey s := by
  unfold newLargeClause
  dsimp only
  split
  · exact unitsKey_eq rfl rfl rfl rfl
  · dsimp only
    rw [hw]; simp only [ite_true]
    split
    · split <;> exact unitsKey_eq rfl rfl rfl rfl
    · show unitsKey (markAddedLiterals _ lits.toArray) = _
      unfold markAddedLiterals
      rw [← Array.foldl_toList]
      exact ukey_markAddedLiterals _ _

theorem ukey_newBinaryClauseAux (s : Solver) (o w : Bool) (a b : Lit) :
    unitsKey (s.newBinaryClauseAux o w a b) = unitsKey s := by
  have k : ∀ u : Solver, unitsKey ((u.markAddedLiteral a).markAddedLiteral b |>.incClause o false true) = unitsKey u :=
    fun _ => unitsKey_eq rfl rfl rfl rfl
  unfold newBinaryClauseAux
  split
  · exact (k _).trans (unitsKey_eq rfl rfl rfl rfl)
  · exact k s

/-! ### Decisions: the queue and the score heap -/

/-- A variable index that is in range and not never-activated. -/
def goodV (f : U32Vec) (a : Asg) (n : Nat) (x : UInt32) : Prop := x.toNat < n ∧ nvF f a x.toNat = false

/-- The decision structures only hold good variables, and in stable mode the heap contains every
  active unassigned variable. -/
structure DecF (f : U32Vec) (a : Asg) (n : Nat) (q : Queue) (h : Heap) (stable : Bool) : Prop where
  queue : Queue.QOK (goodV f a n) q
  qsize : n ≤ q.prev.size ∧ n ≤ q.next.size
  wf : Heap.WF h
  hsize : n ≤ h.pos.size
  hvars : h.vars ≤ n
  sound : ∀ v, h.cont v = true → v < n ∧ nvF f a v = false
  complete : stable = true → ∀ v, v < n → actF f v = true → asgF a v = false → h.cont v = true
  /-- the queue links exactly the active variables (traversed by compaction), and in focused mode
    every active variable after the search cursor is assigned (`kissat_update_queue`) -/
  vq : Queue.QVA (actF f) n (asgF a) stable q
  /-- the stamps are allocated with the links (`links`) -/
  ssize : q.stamps.size = q.prev.size

theorem DecF.ql {f a n q h st} (hd : DecF f a n q h st) : Queue.QL (actF f) n q := hd.vq.ql

/-- Focused mode with the search condition. -/
theorem DecF.toFocused {f a n q h st} (hd : DecF f a n q h st) (hv : Queue.QVA (actF f) n (asgF a) false q) :
    DecF f a n q h false :=
  ⟨hd.queue, hd.qsize, hd.wf, hd.hsize, hd.hvars, hd.sound, fun e => absurd e (by decide), hv, hd.ssize⟩

/-- `DecF` without the completeness of the heap. -/
structure DecW (f : U32Vec) (a : Asg) (n : Nat) (q : Queue) (h : Heap) : Prop where
  queue : Queue.QOK (goodV f a n) q
  qsize : n ≤ q.prev.size ∧ n ≤ q.next.size
  wf : Heap.WF h
  hsize : n ≤ h.pos.size
  hvars : h.vars ≤ n
  sound : ∀ v, h.cont v = true → v < n ∧ nvF f a v = false
  ql : Queue.QL (actF f) n q
  ssize : q.stamps.size = q.prev.size

theorem DecF.toW {f a n q h st} (hd : DecF f a n q h st) : DecW f a n q h :=
  ⟨hd.queue, hd.qsize, hd.wf, hd.hsize, hd.hvars, hd.sound, hd.ql, hd.ssize⟩

theorem DecW.toF {f a n q h} (hw : DecW f a n q h) (st : Bool)
    (hc : st = true → ∀ v, v < n → actF f v = true → asgF a v = false → h.cont v = true)
    (hv : Queue.QVA (actF f) n (asgF a) st q) : DecF f a n q h st :=
  ⟨hw.queue, hw.qsize, hw.wf, hw.hsize, hw.hvars, hw.sound, hc, hv, hw.ssize⟩

theorem QL.congr_act {f f' : U32Vec} {n : Nat} {q : Queue} (h : Queue.QL (actF f) n q)
    (hA : ∀ v < n, actF f' v = actF f v) : Queue.QL (actF f') n q := by
  obtain ⟨L, hL, hs⟩ := h; exact ⟨L, hL.congr_A hA, hs⟩

theorem goodV_congr {f a f' a' n} (hN : NSame f a f' a' n) : ∀ x, goodV f' a' n x ↔ goodV f a n x := by
  intro x; unfold goodV
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, by rw [← hN _ h1]; exact h2⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, by rw [hN _ h1]; exact h2⟩

/-- Fewer active unassigned variables and the same never-activated ones. -/
theorem DecF.mono {f a f' a' n q h st} (hd : DecF f a n q h st) (hN : NSame f a f' a' n)
    (hm : ∀ v, v < n → actF f' v = true → asgF a' v = false → actF f v = true ∧ asgF a v = false)
    (hA : ∀ v < n, actF f' v = actF f v) : DecF f' a' n q h st :=
  ⟨hd.queue.congr (goodV_congr hN), hd.qsize, hd.wf, hd.hsize, hd.hvars,
    fun v hv => by obtain ⟨h1, h2⟩ := hd.sound v hv; exact ⟨h1, by rw [hN v h1]; exact h2⟩,
    fun hs v hv h1 h2 => by obtain ⟨g1, g2⟩ := hm v hv h1 h2; exact hd.complete hs v hv g1 g2,
    (hd.vq.mono (fun v hv ha hs => by
      cases e : asgF a' v
      · have := (hm v hv (by rw [hA v hv]; exact ha) e).2; rw [this] at hs; exact absurd hs (by decide)
      · rfl)).congr_A hA, hd.ssize⟩

theorem DecF.of_act {f f' : U32Vec} {a : Asg} {n : Nat} {q : Queue} {h : Heap} {st : Bool}
    (hd : DecF f a n q h st) (he : actF f' = actF f) : DecF f' a n q h st :=
  hd.mono (fun v _ => by unfold nvF; rw [he]) (fun v _ h1 h2 => ⟨by rw [← he]; exact h1, h2⟩)
    (fun v _ => by rw [he])

theorem DecF.of_vals {f f' : U32Vec} {a a' : Asg} {n : Nat} {q : Queue} {h : Heap} {st : Bool}
    (hd : DecF f a n q h st) (hf : actF f' = actF f) (hv : a'.values = a.values) : DecF f' a' n q h st :=
  hd.mono (fun v _ => by unfold nvF asgF; rw [hf, hv])
    (fun v _ h1 h2 => ⟨by rw [← hf]; exact h1, by unfold asgF at h2 ⊢; rw [← hv]; exact h2⟩)
    (fun v _ => by rw [hf])

theorem DecF.congr {f a n q h st q' h' st'} (hd : DecF f a n q h st) (hq : q' = q) (hh : h' = h) (hs : st' = st) :
    DecF f a n q' h' st' := by subst hq hh hs; exact hd

theorem dequeue_sizes (q : Queue) (i : UInt32) :
    (q.dequeue i).prev.size = q.prev.size ∧ (q.dequeue i).next.size = q.next.size := by
  unfold Queue.dequeue
  dsimp only
  have key : ∀ q' : Queue, q'.prev = q.prev → q'.next = q.next →
      (q'.dequeueLinks i).prev.size = q.prev.size ∧ (q'.dequeueLinks i).next.size = q.next.size := by
    intro q' h1 h2
    obtain ⟨-, -, e3, e4⟩ := Queue.dequeueLinks_fields q' i
    rw [e3, e4, h1, h2]
    constructor
    · split <;> simp
    · split <;> simp
  apply key
  · repeat' split
    all_goals rfl
  · repeat' split
    all_goals rfl

theorem markFixed_fields (s : Solver) (lit : Lit) :
    (s.markFixedLiteral lit).queue = s.queue.dequeue (IDX lit) ∧
    (s.markFixedLiteral lit).scores = (if s.scores.contains (IDX lit) then s.scores.pop (IDX lit) else s.scores) ∧
    (s.markFixedLiteral lit).stable = s.stable := by
  unfold markFixedLiteral deactivateVariable
  simp only [setVarFlag]
  refine ⟨?_, ?_, ?_⟩ <;> (split <;> rfl)

/-- Fixing (deactivating) a good variable that becomes assigned. -/
theorem DecF.fix {s : Solver} {a0 : Asg} {n : Nat} {a' : Asg} {x : Lit} (hd : DecF s.flags a0 n s.queue s.scores s.stable)
    (hx : (IDX x).toNat < n) (hgx : nvF s.flags a0 (IDX x).toNat = false)
    (hN : NSame s.flags a0 (s.markFixedLiteral x).flags a' n) (hxa : asgF a' (IDX x).toNat = true)
    (hmono : ∀ v, asgF a0 v = true → asgF a' v = true) (hxa0 : asgF a0 (IDX x).toNat = false)
    (hfs : (IDX x).toNat < s.flags.size) :
    DecF (s.markFixedLiteral x).flags a' n (s.markFixedLiteral x).queue (s.markFixedLiteral x).scores
      (s.markFixedLiteral x).stable := by
  have hxact : actF s.flags (IDX x).toNat = true := by
    unfold nvF at hgx; rw [hxa0] at hgx; simpa using hgx
  have hql : Queue.QVA (actF (s.markFixedLiteral x).flags) n (asgF a0) s.stable (s.queue.dequeue (IDX x)) := by
    refine Queue.QVA.dequeue hd.vq hx hxact ?_ (fun j hj => actF_markFixed s x j hj)
    unfold actF; rw [markFixed_flag_self s x hfs]
    generalize s.flags.get! (IDX x).toNat = w
    simp only [VarFlags.fixed, VarFlags.active]
    have : ((w ||| 128) &&& ~~~1) &&& 1 = 0 := by bv_k
    rw [this]; rfl
  have hvq := hql.mono (S' := asgF a') (fun v _ _ h => hmono v h)
  obtain ⟨e1, e2, e3⟩ := markFixed_fields s x
  rw [e1, e2, e3]
  have hG : goodV s.flags a0 n (IDX x) := ⟨hx, hgx⟩
  have hq := (Queue.dequeue_ok hd.queue hG).congr (goodV_congr hN)
  obtain ⟨sz1, sz2⟩ := dequeue_sizes s.queue (IDX x)
  have hact : ∀ v, v ≠ (IDX x).toNat → actF (s.markFixedLiteral x).flags v = actF s.flags v :=
    fun v hv => actF_markFixed s x v hv
  have hmono' : ∀ v, v < n → actF (s.markFixedLiteral x).flags v = true → asgF a' v = false →
      v ≠ (IDX x).toNat ∧ actF s.flags v = true ∧ asgF a0 v = false := by
    intro v _ h1 h2
    have hne : v ≠ (IDX x).toNat := by intro e; rw [e, hxa] at h2; exact absurd h2 (by decide)
    refine ⟨hne, by rw [← hact v hne]; exact h1, ?_⟩
    cases e : asgF a0 v
    · rfl
    · rw [hmono v e] at h2; exact absurd h2 (by decide)
  split
  · rename_i hc
    obtain ⟨p1, p2, p3, p4, p5⟩ := Heap.pop_spec s.scores hd.wf (IDX x) hc
    refine ⟨hq, by rw [sz1, sz2]; exact hd.qsize, p1, by rw [p3]; exact hd.hsize, by rw [p2]; exact hd.hvars,
      fun v hv => ?_, fun hs v hv h1 h2 => ?_, hvq, by rw [Queue.dequeue_stamps, sz1]; exact hd.ssize⟩
    · rw [p5] at hv; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hv
      obtain ⟨g1, g2⟩ := hd.sound v hv.1
      exact ⟨g1, by rw [hN v g1]; exact g2⟩
    · obtain ⟨hne, g1, g2⟩ := hmono' v hv h1 h2
      rw [p5, hd.complete hs v hv g1 g2]; simp [hne]
  · refine ⟨hq, by rw [sz1, sz2]; exact hd.qsize, hd.wf, hd.hsize, hd.hvars, fun v hv => ?_, fun hs v hv h1 h2 => ?_,
      hvq, by rw [Queue.dequeue_stamps, sz1]; exact hd.ssize⟩
    · obtain ⟨g1, g2⟩ := hd.sound v hv
      exact ⟨g1, by rw [hN v g1]; exact g2⟩
    · obtain ⟨_, g1, g2⟩ := hmono' v hv h1 h2
      exact hd.complete hs v hv g1 g2

/-- Unassigning an active variable, pushing it back to the heap (stable) or the queue search
  pointer (focused) as `backtrack.c` does. -/
theorem DecF.unassign {f : U32Vec} {a : Asg} {n : Nat} {q : Queue} {h : Heap} {st : Bool}
    (hd : DecF f a n q h st) (idx : UInt32) (hidx : idx.toNat < n) (hact : actF f idx.toNat = true)
    (a' : Asg) (hA : ∀ v, v ≠ idx.toNat → asgF a' v = asgF a v) (hn : n < 2 ^ 30) :
    DecF f a' n (if st then q else q.addUnassignedBack idx)
      (if st then (if !h.contains idx then h.push idx else h) else h) st := by
  have hN : NSame f a f a' n := by
    intro v _
    by_cases e : v = idx.toNat
    · subst e; unfold nvF; rw [hact]; rfl
    · unfold nvF; rw [hA v e]
  have hG : goodV f a n idx := ⟨hidx, by unfold nvF; rw [hact]; rfl⟩
  have hsound : ∀ v, h.cont v = true → v < n ∧ nvF f a' v = false := fun v hv => by
    obtain ⟨g1, g2⟩ := hd.sound v hv; exact ⟨g1, by rw [hN v g1]; exact g2⟩
  have hun : ∀ v, v < n → actF f v = true → asgF a' v = false → v ≠ idx.toNat → asgF a v = false :=
    fun v _ _ h2 hne => by rw [← hA v hne]; exact h2
  cases st with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hq := (Queue.addUnassignedBack_ok hd.queue hG).congr (goodV_congr hN)
    have hqs : n ≤ (q.addUnassignedBack idx).prev.size ∧ n ≤ (q.addUnassignedBack idx).next.size := by
      unfold Queue.addUnassignedBack; split
      · exact hd.qsize
      · exact hd.qsize
    exact ⟨hq, hqs, hd.wf, hd.hsize, hd.hvars, hsound, fun hs => absurd hs (by decide),
      Queue.QVA.addBack hd.vq hidx hact hA, by unfold Queue.addUnassignedBack; split <;> exact hd.ssize⟩
  | true =>
    simp only [ite_true]
    have hq := hd.queue.congr (goodV_congr hN)
    split
    · rename_i hc
      have hnc : h.contains idx = false := by simpa using hc
      have hsm : h.stack.size + 1 < 2 ^ 31 := by
        have := hd.wf.size_le; have := hd.hvars; omega
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := Heap.push_spec h hd.wf idx (by have := hd.hsize; omega) hnc hsm
      refine ⟨hq, hd.qsize, p1, by rw [p2]; exact hd.hsize, by have := hd.hvars; omega, fun v hv => ?_,
        fun _ v hv h1 h2 => ?_, hd.vq.anyS, hd.ssize⟩
      · rw [p6] at hv
        simp only [Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv with hv | hv
        · exact hsound v hv
        · subst hv; exact ⟨hidx, by unfold nvF; rw [hact]; rfl⟩
      · rw [p6]
        by_cases e : v = idx.toNat
        · simp [e]
        · rw [hd.complete rfl v hv h1 (hun v hv h1 h2 e)]; rfl
    · rename_i hc
      have hcon : h.contains idx = true := by simpa using hc
      refine ⟨hq, hd.qsize, hd.wf, hd.hsize, hd.hvars, hsound, fun _ v hv h1 h2 => ?_, hd.vq.anyS, hd.ssize⟩
      by_cases e : v = idx.toNat
      · subst e; rw [Heap.contains_eq] at hcon; exact hcon
      · exact hd.complete rfl v hv h1 (hun v hv h1 h2 e)

/-! ### The activity invariant -/

/-- The fields the activity invariant depends on. -/
def actKey (s : Solver) := (actF s.flags, s.asg.values, s.asg.unassigned, s.asg.aLevel, s.vars, s.queue,
  s.scores, s.stable, fun c => s.InDB c, fxS s.flags, unitsKey s)

theorem actKey_eq {s t : Solver} (hf : actF t.flags = actF s.flags) (hv : t.asg.values = s.asg.values)
    (hu : t.asg.unassigned = s.asg.unassigned) (hl : t.asg.aLevel = s.asg.aLevel) (hn : t.vars = s.vars)
    (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable)
    (hd : ∀ c, t.InDB c ↔ s.InDB c) (hx : fxS t.flags = fxS s.flags) (hk : unitsKey t = unitsKey s) :
    actKey t = actKey s := by
  have : (fun c => t.InDB c) = (fun c => s.InDB c) := funext fun c => propext (hd c)
  unfold actKey; rw [hf, hv, hu, hl, hn, hq, hh, hs, this, hx, hk]

theorem actKey_of_asg {s t : Solver} (hf : actF t.flags = actF s.flags) (ha : t.asg = s.asg) (hn : t.vars = s.vars)
    (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable)
    (hd : ∀ c, t.InDB c ↔ s.InDB c) (hx : fxS t.flags = fxS s.flags) (hk : unitsKey t = unitsKey s) :
    actKey t = actKey s :=
  actKey_eq hf (by rw [ha]) (by rw [ha]) (by rw [ha]) hn hq hh hs hd hx hk

/-- Same flags, VMTF queue, scores heap and mode. -/
structure FQ (t s : Solver) : Prop where
  flags : t.flags = s.flags
  queue : t.queue = s.queue
  scores : t.scores = s.scores
  stable : t.stable = s.stable
  ukey : unitsKey t = unitsKey s

theorem FQ.refl (s : Solver) : FQ s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem FQ.trans {s t u : Solver} (h1 : FQ u t) (h2 : FQ t s) : FQ u s :=
  ⟨h1.flags.trans h2.flags, h1.queue.trans h2.queue, h1.scores.trans h2.scores, h1.stable.trans h2.stable,
    h1.ukey.trans h2.ukey⟩

theorem FQ.actKey {s t : Solver} (h : FQ t s) (ha : t.asg = s.asg) (hn : t.vars = s.vars)
    (hd : ∀ c, t.InDB c ↔ s.InDB c) : actKey t = actKey s :=
  actKey_of_asg (by rw [h.flags]) ha hn h.queue h.scores h.stable hd (by rw [h.flags]) h.ukey

theorem actKey_parts {s t : Solver} (hk : actKey t = actKey s) :
    actF t.flags = actF s.flags ∧ t.asg.values = s.asg.values ∧ t.asg.unassigned = s.asg.unassigned ∧
    t.asg.aLevel = s.asg.aLevel ∧ t.vars = s.vars ∧ t.queue = s.queue ∧ t.scores = s.scores ∧
    t.stable = s.stable ∧ (∀ c, t.InDB c ↔ s.InDB c) := by
  unfold actKey at hk
  simp only [Prod.mk.injEq] at hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := hk
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c => by rw [show t.InDB c = s.InDB c from congrFun h9 c]⟩

theorem actKey_fxS {s t : Solver} (hk : actKey t = actKey s) : fxS t.flags = fxS s.flags := by
  unfold actKey at hk
  simp only [Prod.mk.injEq] at hk
  exact hk.2.2.2.2.2.2.2.2.2.1

theorem actKey_ukey {s t : Solver} (hk : actKey t = actKey s) : unitsKey t = unitsKey s := by
  unfold actKey at hk
  simp only [Prod.mk.injEq] at hk
  exact hk.2.2.2.2.2.2.2.2.2.2

theorem fxS_fxK {f f' : U32Vec} (h : fxS f' = fxS f) : fxK f' = fxK f := congrArg Prod.fst h
theorem fxS_size {f f' : U32Vec} (h : fxS f' = fxS f) : f'.size = f.size := congrArg Prod.snd h

theorem ActF.of_key {s t : Solver} (hk : actKey t = actKey s) (h : ActF s.flags s.asg s.vars.toNat) :
    ActF t.flags t.asg t.vars.toNat ∧ NSame s.flags s.asg t.flags t.asg s.vars.toNat := by
  obtain ⟨hf, hv, hu, hl, hn, -⟩ := actKey_parts hk
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [hv]
  have hN : nvF t.flags t.asg = nvF s.flags s.asg := by funext v; unfold nvF; rw [hf, hA]
  have hx := actKey_fxS hk
  refine ⟨⟨?_, fun v hv' h1 h2 => ?_, fun v hv' => by rw [hn]; exact h.bound v (by rw [← hf]; exact hv'),
    fun v hv' => ?_, fun v hv' => ?_, by rw [hn, fxS_size hx]; exact h.fsize,
    fun v hv' => by rw [hn] at hv'; rw [fxK_fix (fxS_fxK hx), fxK_elim (fxS_fxK hx)]; exact h.hi v hv',
    fun v hv' => by rw [hf]; exact h.fna v (by rw [← fxK_fix (fxS_fxK hx)]; exact hv')⟩,
    fun v _ => by rw [hN]⟩
  · unfold cntAF cntNF; rw [hA, hN, hu, hn]; exact h.count
  · rw [hn] at hv'; rw [hA] at h1; rw [hl] at h2; rw [hf]; exact h.shape v hv' h1 h2
  · rw [hn] at hv'; rw [fxK_fix (fxS_fxK hx), hA, hl]; exact h.fixd v hv'
  · intro he'
    rw [hn] at hv'; rw [fxK_elim (fxS_fxK hx)] at he'; rw [hf, fxK_fix (fxS_fxK hx), hA]; exact h.elim v hv' he'

theorem DecF.of_key {s t : Solver} (hk : actKey t = actKey s)
    (h : DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable) :
    DecF t.flags t.asg t.vars.toNat t.queue t.scores t.stable := by
  obtain ⟨hf, hv, -, -, hn, hq, hh, hs, -⟩ := actKey_parts hk
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [hv]
  have hN : nvF t.flags t.asg = nvF s.flags s.asg := by funext v; unfold nvF; rw [hf, hA]
  rw [hn, hq, hh, hs]
  exact h.mono (fun v _ => by rw [hN]) (fun v _ h1 h2 => by rw [hf] at h1; rw [hA] at h2; exact ⟨h1, h2⟩)
    (fun v _ => by rw [hf])

/-- Valid database literals are not never-activated. -/
def DBAct (s : Solver) : Prop :=
  ∀ c, s.InDB c → ∀ x ∈ c, (IDX x).toNat < s.vars.toNat → nvF s.flags s.asg (IDX x).toNat = false

theorem assign_flags_eq (W : Solver) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32) :
    (W.assign probing k bb x rr).flags = (if k == 0 then W.markFixedLiteral x else W).flags := by
  unfold assign; split <;> rfl

theorem assign_asg_eq (W : Solver) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32) :
    (W.assign probing k bb x rr).asg = W.asg.assign probing k bb x rr := by
  unfold assign; split
  · show (W.markFixedLiteral x).asg.assign probing k bb x rr = _; rw [markFixedLiteral_asg]
  · rfl

/-- `Solver.assign` of an unassigned valid literal whose variable is not never-activated. -/
theorem actF_solverAssign {W : Solver} (h : ActF W.flags W.asg W.vars.toNat) (hc : W.Core) {x : Lit}
    (hx : W.ValidLit x) (hun : ¬ W.IsTrue x ∧ ¬ W.IsFalse x) (hN : nvF W.flags W.asg (IDX x).toNat = false)
    (probing : Bool) (k : UInt32) (bb : Bool) (rr : UInt32) :
    ActF (W.assign probing k bb x rr).flags (W.assign probing k bb x rr).asg W.vars.toNat ∧
      NSame W.flags W.asg (W.assign probing k bb x rr).flags (W.assign probing k bb x rr).asg W.vars.toNat := by
  rw [assign_flags_eq, assign_asg_eq]
  obtain ⟨hf, hk⟩ := actF_fix W x k
  have hxs : (IDX x).toNat < W.flags.size := by have := h.fsize; unfold ValidLit at hx; omega
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := fxK_fix' W x k hxs
  exact actF_assignS h hc hx hun hN probing k bb rr hf hk g1 g2 g3 g4 g0 g5

/-- Assignments only assign more variables. -/
theorem asgF_mono_assign (a : Asg) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32)
    (hb : x.toNat < a.values.size) (hnb : (NOT x).toNat < a.values.size) (v : Nat) (h : asgF a v = true) :
    asgF (a.assign probing k bb x rr) v = true := by
  rw [asgF_assign a probing k bb x rr hb hnb]; simp [h]

/-- The decision structures after an assignment (with the root-level fixing). -/
theorem DecF.assign {s : Solver} {a : Asg} {n : Nat} {x : Lit} (hd : DecF s.flags a n s.queue s.scores s.stable)
    (hx : (IDX x).toNat < n) (hgx : nvF s.flags a (IDX x).toNat = false)
    (hb : x.toNat < a.values.size) (hnb : (NOT x).toNat < a.values.size)
    (hxa0 : asgF a (IDX x).toNat = false) (hfs : (IDX x).toNat < s.flags.size)
    (probing : Bool) (k : UInt32) (bb : Bool) (rr : UInt32)
    (hN : NSame s.flags a (if k == 0 then s.markFixedLiteral x else s).flags (a.assign probing k bb x rr) n) :
    DecF (if k == 0 then s.markFixedLiteral x else s).flags (a.assign probing k bb x rr) n
      (if k == 0 then s.markFixedLiteral x else s).queue (if k == 0 then s.markFixedLiteral x else s).scores
      (if k == 0 then s.markFixedLiteral x else s).stable := by
  have hxa : asgF (a.assign probing k bb x rr) (IDX x).toNat = true := by
    rw [asgF_assign _ _ _ _ _ _ hb hnb]; simp
  have hmono := asgF_mono_assign a probing k bb x rr hb hnb
  split
  · rename_i hk
    rw [ite_eq_left hk] at hN
    exact hd.fix hx hgx hN hxa hmono hxa0 hfs
  · rename_i hk
    rw [ite_eq_right hk] at hN
    refine hd.mono hN (fun v _ h1 h2 => ⟨h1, ?_⟩) (fun v _ => rfl)
    cases e : asgF a v
    · rfl
    · rw [hmono v e] at h2; exact absurd h2 (by decide)

end Solver
end LeanKissat
