import LeanKissat.Proofs.Justify
import LeanKissat.Proofs.HeapSpec
import LeanKissat.Proofs.QueueSpec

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
* `shape`: variables assigned above the root level are active.
-/

namespace LeanKissat
namespace Solver

/-- Variable `v` is active in `flags` (`FLAGS (v)->active`). -/
def actF (f : U32Vec) (v : Nat) : Bool := (f.get! v &&& VarFlags.active) != 0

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

/-- The never-activated variables agree. -/
def NSame (f : U32Vec) (a : Asg) (f' : U32Vec) (a' : Asg) (n : Nat) : Prop :=
  ∀ v, v < n → nvF f' a' v = nvF f a v

theorem NSame.refl (f : U32Vec) (a : Asg) (n : Nat) : NSame f a f a n := fun _ _ => rfl

theorem NSame.trans {f a f' a' f'' a'' n} (h1 : NSame f a f' a' n) (h2 : NSame f' a' f'' a'' n) :
    NSame f a f'' a'' n := fun v hv => (h2 v hv).trans (h1 v hv)

theorem ActF.of_act {f f' : U32Vec} {a : Asg} {n : Nat} (he : actF f' = actF f) (h : ActF f a n) :
    ActF f' a n := by
  have hN : nvF f' a = nvF f a := by funext v; unfold nvF; rw [he]
  refine ⟨?_, fun v hv h1 h2 => ?_, fun v hv => h.bound v (by rw [← he]; exact hv)⟩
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
    (hk : k ≠ 0 → actF f' (IDX x).toNat = actF f (IDX x).toNat) :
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
  refine ⟨⟨?_, ?_, fun v hv => ?_⟩, fun v _ => hNS v⟩
  rotate_left 2
  · by_cases e : v = (IDX x).toNat
    · rw [e]; exact hx
    · rw [hf v e] at hv; exact h.bound v hv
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
  refine ⟨⟨by rw [hu', hcntN]; omega, fun v hv h1 h2 => ?_, h.bound⟩, hNS⟩
  rw [hA] at h1; rw [hL] at h2
  simp only [Bool.and_eq_true] at h1
  exact h.shape v hv h1.1 h2

/-! ### Solver-level assignment -/

theorem actF_markFixed (s : Solver) (lit : Lit) (v : Nat) (hv : v ≠ (IDX lit).toNat) :
    actF (s.markFixedLiteral lit).flags v = actF s.flags v := by
  unfold actF markFixedLiteral deactivateVariable
  simp only [setVarFlag]
  split <;> simp only [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hv)]

/-- The flags after the optional `kissat_mark_fixed_literal` of an assignment. -/
theorem actF_fix (s : Solver) (x : Lit) (k : UInt32) :
    (∀ v, v ≠ (IDX x).toNat → actF (if k == 0 then s.markFixedLiteral x else s).flags v = actF s.flags v) ∧
    (k ≠ 0 → actF (if k == 0 then s.markFixedLiteral x else s).flags (IDX x).toNat = actF s.flags (IDX x).toNat) := by
  constructor
  · intro v hv; split
    · exact actF_markFixed s x v hv
    · rfl
  · intro hk; rw [ite_eq_right (by simpa using hk)]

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
    (hk : k ≠ 0 → actF f' (IDX x).toNat = actF f (IDX x).toNat) :
    ActF f' (s.asg.assign probing k bb x rr) s.vars.toNat ∧
      NSame f s.asg f' (s.asg.assign probing k bb x rr) s.vars.toNat := by
  have h1 := validLit_lt hx
  have h2 := validLit_lt (validLit_not hx)
  have hs := hc.sizes
  exact actF_assign h hx (by unfold Sizes at hs; omega) (by unfold Sizes at hs; omega)
    (by unfold Sizes at hs; unfold ValidLit at hx; omega) (asgF_of_unassigned hc hun) hN probing k bb rr hf hk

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

/-- `DecF` without the completeness of the heap. -/
structure DecW (f : U32Vec) (a : Asg) (n : Nat) (q : Queue) (h : Heap) : Prop where
  queue : Queue.QOK (goodV f a n) q
  qsize : n ≤ q.prev.size ∧ n ≤ q.next.size
  wf : Heap.WF h
  hsize : n ≤ h.pos.size
  hvars : h.vars ≤ n
  sound : ∀ v, h.cont v = true → v < n ∧ nvF f a v = false

theorem DecF.toW {f a n q h st} (hd : DecF f a n q h st) : DecW f a n q h :=
  ⟨hd.queue, hd.qsize, hd.wf, hd.hsize, hd.hvars, hd.sound⟩

theorem DecW.toF {f a n q h} (hw : DecW f a n q h) (st : Bool)
    (hc : st = true → ∀ v, v < n → actF f v = true → asgF a v = false → h.cont v = true) : DecF f a n q h st :=
  ⟨hw.queue, hw.qsize, hw.wf, hw.hsize, hw.hvars, hw.sound, hc⟩

theorem goodV_congr {f a f' a' n} (hN : NSame f a f' a' n) : ∀ x, goodV f' a' n x ↔ goodV f a n x := by
  intro x; unfold goodV
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, by rw [← hN _ h1]; exact h2⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, by rw [hN _ h1]; exact h2⟩

/-- Fewer active unassigned variables and the same never-activated ones. -/
theorem DecF.mono {f a f' a' n q h st} (hd : DecF f a n q h st) (hN : NSame f a f' a' n)
    (hm : ∀ v, v < n → actF f' v = true → asgF a' v = false → actF f v = true ∧ asgF a v = false) :
    DecF f' a' n q h st :=
  ⟨hd.queue.congr (goodV_congr hN), hd.qsize, hd.wf, hd.hsize, hd.hvars,
    fun v hv => by obtain ⟨h1, h2⟩ := hd.sound v hv; exact ⟨h1, by rw [hN v h1]; exact h2⟩,
    fun hs v hv h1 h2 => by obtain ⟨g1, g2⟩ := hm v hv h1 h2; exact hd.complete hs v hv g1 g2⟩

theorem DecF.of_act {f f' : U32Vec} {a : Asg} {n : Nat} {q : Queue} {h : Heap} {st : Bool}
    (hd : DecF f a n q h st) (he : actF f' = actF f) : DecF f' a n q h st :=
  hd.mono (fun v _ => by unfold nvF; rw [he]) (fun v _ h1 h2 => ⟨by rw [← he]; exact h1, h2⟩)

theorem DecF.of_vals {f f' : U32Vec} {a a' : Asg} {n : Nat} {q : Queue} {h : Heap} {st : Bool}
    (hd : DecF f a n q h st) (hf : actF f' = actF f) (hv : a'.values = a.values) : DecF f' a' n q h st :=
  hd.mono (fun v _ => by unfold nvF asgF; rw [hf, hv])
    (fun v _ h1 h2 => ⟨by rw [← hf]; exact h1, by unfold asgF at h2 ⊢; rw [← hv]; exact h2⟩)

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
    (hmono : ∀ v, asgF a0 v = true → asgF a' v = true) :
    DecF (s.markFixedLiteral x).flags a' n (s.markFixedLiteral x).queue (s.markFixedLiteral x).scores
      (s.markFixedLiteral x).stable := by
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
      fun v hv => ?_, fun hs v hv h1 h2 => ?_⟩
    · rw [p5] at hv; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hv
      obtain ⟨g1, g2⟩ := hd.sound v hv.1
      exact ⟨g1, by rw [hN v g1]; exact g2⟩
    · obtain ⟨hne, g1, g2⟩ := hmono' v hv h1 h2
      rw [p5, hd.complete hs v hv g1 g2]; simp [hne]
  · refine ⟨hq, by rw [sz1, sz2]; exact hd.qsize, hd.wf, hd.hsize, hd.hvars, fun v hv => ?_, fun hs v hv h1 h2 => ?_⟩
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
    exact ⟨hq, hqs, hd.wf, hd.hsize, hd.hvars, hsound, fun hs => absurd hs (by decide)⟩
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
        fun _ v hv h1 h2 => ?_⟩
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
      refine ⟨hq, hd.qsize, hd.wf, hd.hsize, hd.hvars, hsound, fun _ v hv h1 h2 => ?_⟩
      by_cases e : v = idx.toNat
      · subst e; rw [Heap.contains_eq] at hcon; exact hcon
      · exact hd.complete rfl v hv h1 (hun v hv h1 h2 e)

/-! ### The activity invariant -/

/-- The fields the activity invariant depends on. -/
def actKey (s : Solver) := (actF s.flags, s.asg.values, s.asg.unassigned, s.asg.aLevel, s.vars, s.queue,
  s.scores, s.stable, fun c => s.InDB c)

theorem actKey_eq {s t : Solver} (hf : actF t.flags = actF s.flags) (hv : t.asg.values = s.asg.values)
    (hu : t.asg.unassigned = s.asg.unassigned) (hl : t.asg.aLevel = s.asg.aLevel) (hn : t.vars = s.vars)
    (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable)
    (hd : ∀ c, t.InDB c ↔ s.InDB c) : actKey t = actKey s := by
  have : (fun c => t.InDB c) = (fun c => s.InDB c) := funext fun c => propext (hd c)
  unfold actKey; rw [hf, hv, hu, hl, hn, hq, hh, hs, this]

theorem actKey_of_asg {s t : Solver} (hf : actF t.flags = actF s.flags) (ha : t.asg = s.asg) (hn : t.vars = s.vars)
    (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable)
    (hd : ∀ c, t.InDB c ↔ s.InDB c) : actKey t = actKey s :=
  actKey_eq hf (by rw [ha]) (by rw [ha]) (by rw [ha]) hn hq hh hs hd

/-- Same flags, VMTF queue, scores heap and mode. -/
structure FQ (t s : Solver) : Prop where
  flags : t.flags = s.flags
  queue : t.queue = s.queue
  scores : t.scores = s.scores
  stable : t.stable = s.stable

theorem FQ.refl (s : Solver) : FQ s s := ⟨rfl, rfl, rfl, rfl⟩

theorem FQ.trans {s t u : Solver} (h1 : FQ u t) (h2 : FQ t s) : FQ u s :=
  ⟨h1.flags.trans h2.flags, h1.queue.trans h2.queue, h1.scores.trans h2.scores, h1.stable.trans h2.stable⟩

theorem FQ.actKey {s t : Solver} (h : FQ t s) (ha : t.asg = s.asg) (hn : t.vars = s.vars)
    (hd : ∀ c, t.InDB c ↔ s.InDB c) : actKey t = actKey s :=
  actKey_of_asg (by rw [h.flags]) ha hn h.queue h.scores h.stable hd

theorem actKey_parts {s t : Solver} (hk : actKey t = actKey s) :
    actF t.flags = actF s.flags ∧ t.asg.values = s.asg.values ∧ t.asg.unassigned = s.asg.unassigned ∧
    t.asg.aLevel = s.asg.aLevel ∧ t.vars = s.vars ∧ t.queue = s.queue ∧ t.scores = s.scores ∧
    t.stable = s.stable ∧ ∀ c, t.InDB c ↔ s.InDB c := by
  unfold actKey at hk
  simp only [Prod.mk.injEq] at hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hk
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c => by rw [show t.InDB c = s.InDB c from congrFun h9 c]⟩

theorem ActF.of_key {s t : Solver} (hk : actKey t = actKey s) (h : ActF s.flags s.asg s.vars.toNat) :
    ActF t.flags t.asg t.vars.toNat ∧ NSame s.flags s.asg t.flags t.asg s.vars.toNat := by
  obtain ⟨hf, hv, hu, hl, hn, -⟩ := actKey_parts hk
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [hv]
  have hN : nvF t.flags t.asg = nvF s.flags s.asg := by funext v; unfold nvF; rw [hf, hA]
  refine ⟨⟨?_, fun v hv' h1 h2 => ?_, fun v hv' => by rw [hn]; exact h.bound v (by rw [← hf]; exact hv')⟩,
    fun v _ => by rw [hN]⟩
  · unfold cntAF cntNF; rw [hA, hN, hu, hn]; exact h.count
  · rw [hn] at hv'; rw [hA] at h1; rw [hl] at h2; rw [hf]; exact h.shape v hv' h1 h2

theorem DecF.of_key {s t : Solver} (hk : actKey t = actKey s)
    (h : DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable) :
    DecF t.flags t.asg t.vars.toNat t.queue t.scores t.stable := by
  obtain ⟨hf, hv, -, -, hn, hq, hh, hs, -⟩ := actKey_parts hk
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [hv]
  have hN : nvF t.flags t.asg = nvF s.flags s.asg := by funext v; unfold nvF; rw [hf, hA]
  rw [hn, hq, hh, hs]
  exact h.mono (fun v _ => by rw [hN]) (fun v _ h1 h2 => by rw [hf] at h1; rw [hA] at h2; exact ⟨h1, h2⟩)

/-- Valid database literals are not never-activated. -/
def DBAct (s : Solver) : Prop :=
  ∀ c, s.InDB c → ∀ x ∈ c, (IDX x).toNat < s.vars.toNat → nvF s.flags s.asg (IDX x).toNat = false

/-- A step keeps the activity invariant, the never-activated variables and the decision
  structures, given that the database literals are not never-activated. -/
def ActStep (s t : Solver) : Prop :=
  DBAct s → ActF s.flags s.asg s.vars.toNat → DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable →
    ActF t.flags t.asg s.vars.toNat ∧ NSame s.flags s.asg t.flags t.asg s.vars.toNat ∧
    DecF t.flags t.asg s.vars.toNat t.queue t.scores t.stable

theorem ActStep.refl (s : Solver) : ActStep s s := fun _ h d => ⟨h, NSame.refl _ _ _, d⟩

theorem ActStep.of_key {s t : Solver} (hk : actKey t = actKey s) : ActStep s t := by
  intro _ h d
  have hn : t.vars = s.vars := (actKey_parts hk).2.2.2.2.1
  have h1 := ActF.of_key hk h
  have h2 := DecF.of_key hk d
  rw [hn] at h1 h2; exact ⟨h1.1, h1.2, h2⟩

theorem ActStep.key_right {a b c : Solver} (h : ActStep a b) (hk : actKey c = actKey b) : ActStep a c := by
  intro hG hA hD
  obtain ⟨h1, h2, h3⟩ := h hG hA hD
  obtain ⟨hf, hv, hu, hl, -, hq, hh, hs, -⟩ := actKey_parts hk
  have hA' : asgF c.asg = asgF b.asg := by funext v; unfold asgF; rw [hv]
  have hN : nvF c.flags c.asg = nvF b.flags b.asg := by funext v; unfold nvF; rw [hf, hA']
  refine ⟨⟨?_, fun v hv' g1 g2 => ?_, fun v hv' => h1.bound v (by rw [← hf]; exact hv')⟩,
    fun v hv' => by rw [hN]; exact h2 v hv', ?_⟩
  · unfold cntAF cntNF; rw [hA', hN, hu]; exact h1.count
  · rw [hA'] at g1; rw [hl] at g2; rw [hf]; exact h1.shape v hv' g1 g2
  · rw [hq, hh, hs]
    exact h3.mono (fun v _ => by rw [hN]) (fun v _ g1 g2 => by rw [hf] at g1; rw [hA'] at g2; exact ⟨g1, g2⟩)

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
  exact actF_assignS h hc hx hun hN probing k bb rr hf hk

/-- Assignments only assign more variables. -/
theorem asgF_mono_assign (a : Asg) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32)
    (hb : x.toNat < a.values.size) (hnb : (NOT x).toNat < a.values.size) (v : Nat) (h : asgF a v = true) :
    asgF (a.assign probing k bb x rr) v = true := by
  rw [asgF_assign a probing k bb x rr hb hnb]; simp [h]

/-- The decision structures after an assignment (with the root-level fixing). -/
theorem DecF.assign {s : Solver} {a : Asg} {n : Nat} {x : Lit} (hd : DecF s.flags a n s.queue s.scores s.stable)
    (hx : (IDX x).toNat < n) (hgx : nvF s.flags a (IDX x).toNat = false)
    (hb : x.toNat < a.values.size) (hnb : (NOT x).toNat < a.values.size)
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
    exact hd.fix hx hgx hN hxa hmono
  · rename_i hk
    rw [ite_eq_right hk] at hN
    refine hd.mono hN (fun v _ h1 h2 => ⟨h1, ?_⟩)
    cases e : asgF a v
    · rfl
    · rw [hmono v e] at h2; exact absurd h2 (by decide)

/-- The activity invariant of the solver. -/
structure ActInv (s : Solver) : Prop where
  core : ActF s.flags s.asg s.vars.toNat
  db : DBAct s
  dec : DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable

theorem DBAct.of_key {s t : Solver} (hk : actKey t = actKey s) (h : DBAct s) : DBAct t := by
  obtain ⟨hf, hv, -, -, hn, -, -, -, hd⟩ := actKey_parts hk
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [hv]
  have hN : nvF t.flags t.asg = nvF s.flags s.asg := by funext v; unfold nvF; rw [hf, hA]
  intro c hc x hx hxv
  rw [hN]; rw [hn] at hxv; exact h c ((hd c).mp hc) x hx hxv

theorem ActInv.of_key {s t : Solver} (hk : actKey t = actKey s) (h : ActInv s) : ActInv t :=
  ⟨(ActF.of_key hk h.core).1, h.db.of_key hk, DecF.of_key hk h.dec⟩

theorem ActInv.of_eq {s t : Solver} (hf : actF t.flags = actF s.flags) (ha : t.asg = s.asg)
    (hv : t.vars = s.vars) (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable)
    (hd : ∀ c, t.InDB c ↔ s.InDB c) (h : ActInv s) : ActInv t :=
  h.of_key (actKey_of_asg hf ha hv hq hh hs hd)

theorem inDB_of_eq {s t : Solver} (hw : t.watches = s.watches) (ha : t.arena = s.arena) (c : List Lit) :
    t.InDB c ↔ s.InDB c := by
  unfold InDB LiveRef refsL clauseL BinWatched entries watchesOf; rw [hw, ha]

theorem assign_parts (W : Solver) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32) :
    (W.assign probing k bb x rr).queue = (if k == 0 then W.markFixedLiteral x else W).queue ∧
    (W.assign probing k bb x rr).scores = (if k == 0 then W.markFixedLiteral x else W).scores ∧
    (W.assign probing k bb x rr).stable = (if k == 0 then W.markFixedLiteral x else W).stable := by
  unfold assign; split <;> exact ⟨rfl, rfl, rfl⟩

/-- `Solver.assign` of an unassigned valid literal whose variable is not never-activated. -/
theorem ActInv.assign {W : Solver} (h : ActInv W) (hc : W.Core) {x : Lit} (hx : W.ValidLit x)
    (hun : ¬ W.IsTrue x ∧ ¬ W.IsFalse x) (hN : nvF W.flags W.asg (IDX x).toNat = false)
    (probing : Bool) (k : UInt32) (bb : Bool) (rr : UInt32) : ActInv (W.assign probing k bb x rr) := by
  obtain ⟨c1, c2⟩ := actF_solverAssign h.core hc hx hun hN probing k bb rr
  have hv : (W.assign probing k bb x rr).vars = W.vars := assign_vars W probing k bb x rr
  have hdb : ∀ c, (W.assign probing k bb x rr).InDB c ↔ W.InDB c :=
    inDB_of_eq (assign_watches W probing k bb x rr) (assign_arena W probing k bb x rr)
  have hsz := hc.sizes
  have h1 := validLit_lt hx
  have h2 := validLit_lt (validLit_not hx)
  have hd := DecF.assign (s := W) (a := W.asg) (n := W.vars.toNat) (x := x) h.dec hx hN
    (by unfold Sizes at hsz; omega) (by unfold Sizes at hsz; omega) probing k bb rr
    (by rw [← assign_asg_eq, ← assign_flags_eq]; exact c2)
  obtain ⟨e1, e2, e3⟩ := assign_parts W probing k bb x rr
  rw [← assign_asg_eq, ← assign_flags_eq, ← e1, ← e2, ← e3] at hd
  refine ⟨by rw [hv]; exact c1, ?_, by rw [hv]; exact hd⟩
  intro c hc' y hy hyv
  rw [hv] at hyv
  rw [c2 _ hyv]; exact h.db c ((hdb c).mp hc') y hy hyv

/-- Changing the database: every clause is old or has active literals. -/
theorem ActInv.of_mem {s t : Solver} (h : ActInv s) (hf : actF t.flags = actF s.flags) (ha : t.asg = s.asg)
    (hv : t.vars = s.vars) (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable)
    (hdb : ∀ c, t.InDB c → ∀ x ∈ c, (∃ c', s.InDB c' ∧ x ∈ c') ∨ actF s.flags (IDX x).toNat = true) :
    ActInv t := by
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [ha]
  have hN : nvF t.flags t.asg = nvF s.flags s.asg := by funext v; unfold nvF; rw [hf, hA]
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, hv]; exact h.core.of_act hf
  · intro c hc x hx hxv
    rw [hN]; rw [hv] at hxv
    rcases hdb c hc x hx with ⟨c', hc', hx'⟩ | hc'
    · exact h.db c' hc' x hx' hxv
    · unfold nvF; rw [hc']; rfl
  · rw [hq, hh, hs, hv]
    exact h.dec.mono (fun v _ => by rw [hN]) (fun v _ g1 g2 => ⟨by rw [← hf]; exact g1, by rw [← hA]; exact g2⟩)

theorem ActInv.of_db {s t : Solver} (h : ActInv s) (hf : actF t.flags = actF s.flags) (ha : t.asg = s.asg)
    (hv : t.vars = s.vars) (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable)
    (hdb : ∀ c, t.InDB c → s.InDB c ∨ ∀ x ∈ c, actF s.flags (IDX x).toNat = true) : ActInv t :=
  h.of_mem hf ha hv hq hh hs (fun c hc x hx => (hdb c hc).elim (fun h' => Or.inl ⟨c, h', hx⟩)
    (fun h' => Or.inr (h' x hx)))

/-- A change of the decision heuristics (queue, scores, mode) that keeps the decision structures. -/
def DecStep (t s : Solver) : Prop :=
  ActF s.flags s.asg s.vars.toNat → DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable →
    DecF s.flags s.asg s.vars.toNat t.queue t.scores t.stable

theorem DecStep.of_eq {s t : Solver} (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable) :
    DecStep t s := fun _ h => by rw [hq, hh, hs]; exact h

theorem DecStep.trans {a b c : Solver} (h1 : DecStep a b) (h2 : DecStep b c) (hf : actF b.flags = actF c.flags)
    (ha : b.asg = c.asg) (hv : b.vars = c.vars) : DecStep a c := by
  intro hA hD
  have d2 := h2 hA hD
  rw [← ha, ← hv] at d2 hA
  have d1 := h1 (hA.of_act hf) (d2.of_act hf)
  rw [ha, hv] at d1
  exact d1.of_act hf.symm

/-- `DecStep` only depends on the activity key of the source and the heuristics of the target. -/
theorem DecStep.congr {s t s' t' : Solver} (h : DecStep t s) (hk : actKey s' = actKey s)
    (hq : t'.queue = t.queue) (hh : t'.scores = t.scores) (hs : t'.stable = t.stable) : DecStep t' s' := by
  intro hA hD
  obtain ⟨hf, hv, -, -, hn, -, -, -, -⟩ := actKey_parts hk
  have r := h (ActF.of_key hk.symm hA).1 (DecF.of_key hk.symm hD)
  rw [hq, hh, hs, hn]
  have hAs : asgF s'.asg = asgF s.asg := by funext v; unfold asgF; rw [hv]
  exact r.mono (fun v _ => by unfold nvF; rw [hf, hAs])
    (fun v _ g1 g2 => ⟨by rw [← hf]; exact g1, by rw [← hAs]; exact g2⟩)

theorem ActInv.of_dec {s t : Solver} (h : ActInv s) (hf : actF t.flags = actF s.flags) (ha : t.asg = s.asg)
    (hv : t.vars = s.vars) (hdb : ∀ c, t.InDB c ↔ s.InDB c) (hd : DecStep t s) : ActInv t := by
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [ha]
  have hN : nvF t.flags t.asg = nvF s.flags s.asg := by funext v; unfold nvF; rw [hf, hA]
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, hv]; exact h.core.of_act hf
  · intro c hc x hx hxv
    rw [hN]; rw [hv] at hxv
    exact h.db c ((hdb c).mp hc) x hx hxv
  · rw [ha, hv]; exact (hd h.core h.dec).of_act hf

theorem ActF.congr_asg {f : U32Vec} {a a' : Asg} {n : Nat} (h : ActF f a n) (hv : a'.values = a.values)
    (hu : a'.unassigned = a.unassigned) (hl : a'.aLevel = a.aLevel) : ActF f a' n := by
  have hA : asgF a' = asgF a := by funext v; unfold asgF; rw [hv]
  have hN : nvF f a' = nvF f a := by funext v; unfold nvF; rw [hA]
  refine ⟨?_, fun v hv' h1 h2 => ?_, h.bound⟩
  · unfold cntAF cntNF; rw [hA, hN, hu]; exact h.count
  · rw [hA] at h1; rw [hl] at h2; exact h.shape v hv' h1 h2

/-- The activity invariant when only reasons and analysis bits of the assignment change and every
  database literal occurs in an old database clause. -/
theorem ActInv.of_memA {s t : Solver} (h : ActInv s) (hf : actF t.flags = actF s.flags)
    (hv : t.asg.values = s.asg.values) (hu : t.asg.unassigned = s.asg.unassigned) (hl : t.asg.aLevel = s.asg.aLevel)
    (hn : t.vars = s.vars) (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable)
    (hdb : ∀ c, t.InDB c → ∀ x ∈ c, ∃ c', s.InDB c' ∧ x ∈ c') : ActInv t := by
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [hv]
  have hN : nvF t.flags t.asg = nvF s.flags s.asg := by funext v; unfold nvF; rw [hf, hA]
  refine ⟨?_, ?_, ?_⟩
  · rw [hn]; exact (h.core.of_act hf).congr_asg hv hu hl
  · intro c hc x hx hxv
    rw [hN]; rw [hn] at hxv
    obtain ⟨c', hc', hx'⟩ := hdb c hc x hx
    exact h.db c' hc' x hx' hxv
  · rw [hq, hh, hs, hn]; exact h.dec.of_vals hf hv

/-- Database literals are not never-activated. -/
theorem ActInv.nv {s : Solver} (h : ActInv s) {c : List Lit} (hc : s.InDB c) {x : Lit} (hx : x ∈ c)
    (hv : s.ValidLit x) : nvF s.flags s.asg (IDX x).toNat = false := h.db c hc x hx hv

end Solver
end LeanKissat
