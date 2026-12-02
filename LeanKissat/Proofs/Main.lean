import LeanKissat.Proofs.ImportAdd
import LeanKissat.Proofs.ExtFinal

/-!
# Main theorems

For every option setting, `solveCNF` is sound:
* result 20 (UNSAT) implies that `F` is unsatisfiable;
* result 10 (SAT) implies that the reported model satisfies `F`.
-/

namespace LeanKissat
open Std.Sat
open Solver

theorem foldl_max_ge (L : List (Literal Nat)) : ∀ m, m ≤ L.foldl (fun m l => max m (l.1 + 1)) m := by
  induction L with
  | nil => intro m; exact Nat.le_refl _
  | cons x xs ih => intro m; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_mem (L : List (Literal Nat)) : ∀ m, ∀ l ∈ L, l.1 + 1 ≤ L.foldl (fun m l => max m (l.1 + 1)) m := by
  induction L with
  | nil => intro m l hl; simp at hl
  | cons x xs ih =>
    intro m l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge _ _)
    · exact ih _ l hl

theorem foldl_max_le (L : List (Literal Nat)) (B : Nat) : ∀ m, m ≤ B → (∀ l ∈ L, l.1 + 1 ≤ B) →
    L.foldl (fun m l => max m (l.1 + 1)) m ≤ B := by
  induction L with
  | nil => intro m hm _; exact hm
  | cons x xs ih =>
    intro m hm hl
    exact ih _ (Nat.max_le.mpr ⟨hm, hl x (List.mem_cons_self ..)⟩) (fun l h => hl l (List.mem_cons_of_mem _ h))

theorem maxVar_spec (F : CNF Nat) :
    (∀ c ∈ F.clauses.toList, ∀ l ∈ c.literals, l.1 < F.maxVar) ∧
    (CNF.ValidVars F → F.maxVar < 2 ^ 30) := by
  unfold Std.Sat.CNF.maxVar
  simp only [← Array.foldl_toList]
  have hge : ∀ (C : List (CNF.Clause Nat)) m, m ≤ C.foldl (fun m c => c.literals.foldl (fun m l => max m (l.1 + 1)) m) m := by
    intro C; induction C with
    | nil => intro m; exact Nat.le_refl _
    | cons c cs ih => intro m; exact Nat.le_trans (foldl_max_ge _ _) (ih _)
  have hmem : ∀ (C : List (CNF.Clause Nat)) m, ∀ c ∈ C, ∀ l ∈ c.literals,
      l.1 < C.foldl (fun m c => c.literals.foldl (fun m l => max m (l.1 + 1)) m) m := by
    intro C; induction C with
    | nil => intro m c hc; simp at hc
    | cons c cs ih =>
      intro m c' hc' l hl
      rcases List.mem_cons.mp hc' with rfl | hc'
      · have := foldl_max_mem c'.literals m l hl; have := hge cs (c'.literals.foldl (fun m l => max m (l.1 + 1)) m)
        simp only [List.foldl_cons]; omega
      · exact ih _ c' hc' l hl
  have hle : ∀ (C : List (CNF.Clause Nat)) m B, m ≤ B → (∀ c ∈ C, ∀ l ∈ c.literals, l.1 + 1 ≤ B) →
      C.foldl (fun m c => c.literals.foldl (fun m l => max m (l.1 + 1)) m) m ≤ B := by
    intro C; induction C with
    | nil => intro m B hm _; exact hm
    | cons c cs ih =>
      intro m B hm hc
      exact ih _ B (foldl_max_le _ B m hm (hc c (List.mem_cons_self ..))) (fun c' h => hc c' (List.mem_cons_of_mem _ h))
  refine ⟨fun c hc l hl => hmem _ 0 c hc l hl, fun hv => ?_⟩
  have := hle F.clauses.toList 0 EXTERNAL_MAX_VAR (Nat.zero_le _)
    (fun c hc l hl => hv c (by simpa [CNF.Internal.mem_iff] using hc) l hl)
  unfold EXTERNAL_MAX_VAR LD_MAX_VAR at this; simp at this
  have e : F.clauses.foldl (fun m c => c.literals.foldl (fun m l => max m (l.1 + 1)) m) 0 =
      F.clauses.toList.foldl (fun m c => c.literals.foldl (fun m l => max m (l.1 + 1)) m) 0 := by
    rw [Array.foldl_toList]
  omega

/-- The state after adding the clauses `L` (a prefix of the input). -/
def ImpAll (F : CNF Nat) (N : Nat) (L : List (CNF.Clause Nat)) (s : Solver) : Prop :=
  (s.inconsistent = true ∧ F.Unsat) ∨ (Flagged s ∧ s.inconsistent = false) ∨
  (ImpGood F N s ∧ ∀ c ∈ L, CovC s c ∧ ∀ l ∈ c.literals, s.Imported (l.1 + 1))

theorem importAll (F : CNF Nat) (N : Nat) (hN : ∀ c ∈ F.clauses.toList, ∀ l ∈ c.literals, l.1 + 1 ≤ N)
    (hF : ∀ c ∈ F.clauses.toList, ∀ l ∈ c.literals, l.1 < 2 ^ 30) :
    ∀ (M : List (CNF.Clause Nat)), (∀ c ∈ M, c ∈ F.clauses.toList) →
    ∀ (L : List (CNF.Clause Nat)) (s : Solver), ImpAll F N L s → ImpAll F N (L ++ M) (M.foldl addClause s) := by
  intro M
  induction M with
  | nil => intro _ L s h; simpa using h
  | cons c cs ih =>
    intro hM L s h
    have hc := hM c (List.mem_cons_self ..)
    have hcs : ∀ c' ∈ cs, c' ∈ F.clauses.toList := fun c' h' => hM c' (List.mem_cons_of_mem _ h')
    have := ih hcs (L ++ [c]) (addClause s c) ?_
    · simpa using this
    rcases h with ⟨hi, hu⟩ | ⟨hf, hi⟩ | ⟨hg, hcov⟩
    · have k := addClause_bad s c (Or.inl hi)
      exact Or.inl ⟨by rw [k.1]; exact hi, hu⟩
    · have k := addClause_bad s c (Or.inr hf)
      refine Or.inr (Or.inl ⟨?_, by rw [k.1]; exact hi⟩)
      obtain ⟨e1, e2, e3, e4⟩ := k
      unfold Flagged at *; rw [e2, e3, e4]; exact hf
    · rcases addClause_spec hg hc (hN c hc) hF with h' | h' | ⟨hg', hm, hme, hcv, himp⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · refine Or.inr (Or.inr ⟨hg', fun c' hc' => ?_⟩)
        rcases List.mem_append.mp hc' with hc' | hc'
        · obtain ⟨h1, h2⟩ := hcov c' hc'
          exact ⟨h1.mono hm hg.base.search.inv.core hg'.base.search.inv.core
            (fun l hl => cnfLit_ext hme (h2 l hl)), fun l hl => (hme _ (h2 l hl)).1⟩
        · simp at hc'; subst hc'; exact ⟨hcv, himp⟩

theorem increaseSize_units (s : Solver) (n : UInt32) : (s.increaseSize n).units = s.units := by
  unfold increaseSize; dsimp only; split <;> rfl

theorem enlargeVariables_units (s : Solver) (n : UInt32) : (s.enlargeVariables n).units = s.units := by
  unfold enlargeVariables; dsimp only; split
  · rfl
  · show (if _ then _ else s).units = s.units
    split
    · exact increaseSize_units _ _
    · rfl

theorem adjustImports_units (s : Solver) (e : Nat) : (s.adjustImports e).units = s.units := by
  unfold adjustImports; split <;> rfl

theorem adjustExports_units (s : Solver) (e : Nat) (x : Bool) : (s.adjustExports e x).units = s.units := by
  unfold adjustExports; dsimp only
  have := enlargeVariables_units s (s.vars + 1)
  split <;> exact this

theorem importLiteralAux_units (s : Solver) (elit : Int) (x : Bool) :
    (s.importLiteralAux elit x).2.units = s.units := by
  unfold importLiteralAux; dsimp only
  have h1 := adjustImports_units s elit.natAbs
  split
  · exact h1
  · dsimp only
    split
    · rw [adjustExports_units]; exact h1
    · exact h1

theorem importUpTo_units (s : Solver) (o e : Nat) (l : Lit) : (importUpTo s o e l).2.units = s.units := by
  fun_induction importUpTo s o e l with
  | case1 s o e l h a b ih =>
    rw [ih]; have := importLiteralAux_units s o false; rw [b] at this; exact this
  | case2 => rfl

theorem importLiteral_units (s : Solver) (elit : Int) : (s.importLiteral elit).2.units = s.units := by
  unfold importLiteral; dsimp only
  split
  · exact importLiteralAux_units _ _ _
  · split
    · exact importLiteralAux_units _ _ _
    · show (importUpTo _ _ _ _).2.units = _
      rw [importUpTo_units]
      split
      · exact adjustImports_units _ _
      · rfl

theorem reserveImport_units (s : Solver) (i n : Nat) : (s.reserveImport i n).units = s.units := by
  fun_induction reserveImport s i n with
  | case1 s i h ih => rw [ih]; exact importLiteral_units _ _
  | case2 => rfl

theorem reserveActivate_units (s : Solver) (i n : Nat) : (s.reserveActivate i n).units = s.units := by
  fun_induction reserveActivate s i n with
  | case1 s i h ih => rw [ih]; exact activateLiteral_units _ _
  | case2 => rfl

theorem reserve_units (s : Solver) (n : Nat) : (s.reserve n).units = s.units := by
  unfold reserve; dsimp only
  split
  · rw [reserveActivate_units, reserveImport_units]; exact increaseSize_units _ _
  · exact increaseSize_units _ _

theorem init_units (opts : Options) : (Solver.init opts.clamp).units.size = 0 := rfl

theorem reserved_noElim {opts : Options} {n : Nat} {s : Solver} (hr : Reserved s opts n) (e : Nat) :
    ¬ s.ElimImp e := fun h => by
  have := hr.bits e (fun hi => h.2 hi.2)
  have h1 := h.1
  rw [this] at h1; exact h1 rfl

theorem reserved_actInv {opts : Options} {n : Nat} {s : Solver} (hr : Reserved s opts n) (hu0 : s.units.size = 0) :
    ActInv s := by
  have hf := hr.fresh
  have hA : ∀ v, asgF s.asg v = false := by intro v; unfold asgF; simp [hf.values]
  have hact : ∀ v, v < s.vars.toNat → actF s.flags v = true := by
    intro v hv
    have := hr.active v (by rw [← hr.vars]; exact hv)
    unfold isActive varFlags at this
    have e : (UInt32.ofNat v).toNat = v := by have := hf.small; simp; omega
    rw [e] at this; exact this
  have hN : ∀ v, v < s.vars.toNat → nvF s.flags s.asg v = false := by
    intro v hv; unfold nvF; rw [hact v hv]; rfl
  have hcov : ∀ e, s.Imported e → (∃ x < s.vars.toNat, (s.exportMap.get! x).toNat = e ∧ fixF s.flags x = false) ∨
      ∃ i < s.units.size, (u32ToInt (s.units.get! i)).natAbs = e := by
    intro e he
    obtain ⟨_, a2, a3, _⟩ := hr.imp.1 e he
    obtain ⟨b2, b3⟩ := hr.exp.live a2 (reserved_noElim hr _)
    refine Or.inl ⟨_, a2, hr.imp.2 _ _ b2 he ?_, (hr.fxz _).1⟩
    rw [b3, UInt32.ofNat_toNat, ← a3]
  refine ⟨⟨?_, fun v _ h1 _ => by rw [hA] at h1; exact absurd h1 (by simp), hr.bound,
    fun v _ => by rw [(hr.fxz v).1, hA]; simp, fun v _ he => absurd he (by rw [(hr.fxz v).2]; simp), hr.fsize,
    fun v _ => hr.fxz v,
    fun v h => absurd h (by rw [(hr.fxz v).1]; simp)⟩,
    fun c hc => absurd hc (hf.not_inDB c), hr.dec, ⟨hr.exp, fun i hi => absurd hi (by omega), hcov,
    fun e he => by have := (hr.range e he).2; have := hf.small; rw [hr.vars] at this; omega, hr.emsz,
    fun v _ => ⟨fun h => absurd h (by rw [(hr.fxz v).2]; simp), fun h => absurd h (reserved_noElim hr _)⟩⟩,
    fun x hx => by rw [hr.fresh.ext0.1] at hx; simp at hx⟩
  have e1 : cntAF s.asg s.vars.toNat = 0 := List.countP_eq_zero.mpr (fun v _ => by simp [hA v])
  have e2 : cntNF s.flags s.asg s.vars.toNat = 0 :=
    List.countP_eq_zero.mpr (fun v hv => by simp [hN v (List.mem_range.mp hv)])
  rw [e1, e2, hf.unassigned]; rfl

theorem reserved_extS {opts : Options} {n : Nat} {s : Solver} (hr : Reserved s opts n) : ExtS s := by
  have hf := hr.fresh
  have hne : ∀ e, ¬ s.ElimImp e := fun e h => by
    have := hr.bits e (fun hi => h.2 hi.2)
    have h1 := h.1
    rw [this] at h1; exact h1 rfl
  refine ⟨fun e he => (hr.imp.1 e ⟨he, Classical.byContradiction fun hc => hne e ⟨he, hc⟩⟩).1,
    fun x hx => ?_, fun x hx => ?_, fun e he => absurd he (hne e), fun e _ he => absurd he (hne e),
    fun i hi => by rw [hf.ext0.2.2.2.2] at hi; omega, fun e he => absurd he (hne e)⟩
  · rw [hf.ext0.1] at hx; simp at hx
  · rw [hf.ext0.1] at hx; simp at hx

theorem reserved_impBase {Φ : (Nat → Bool) → Prop} {opts : Options} {n : Nat} {s : Solver} (hr : Reserved s opts n)
    (hu0 : s.units.size = 0) (ho : ∃ o : Options, opts = o.clamp) : ImpBase Φ s := by
  have hf := hr.fresh
  have hsinv : SInv Φ s := hf.sinv
  refine ⟨⟨hsinv, fun d hd => absurd hd (hf.not_inDB d), fun i b _ => by unfold abit abits; simp [hf.aBits],
      hr.clause, fun e => by rw [hr.inconsistent] at e; simp at e, hr.watching,
      hr.imp.weak hr.exp (reserved_extS hr) ⟨hf.ext0.2.1, hf.ext0.2.2.1, hf.ext0.2.2.2.1⟩
        (let ⟨o, e⟩ := ho; ⟨o, hr.options.trans e⟩), ⟨hr.marks, by rw [hr.vars]; exact hr.marksSize⟩, fun i hi hne => absurd (hr.ll i hi) hne,
      reserved_actInv hr hu0,
      ⟨fun r hr _ => absurd (Or.inl ⟨r, hr, rfl⟩) (hf.not_inDB _),
        ⟨fun r hr _ => absurd (Or.inl ⟨r, hr, rfl⟩) (hf.not_inDB _), Or.inl hr.fr⟩,
        fun r hr => absurd (Or.inl ⟨r, hr, rfl⟩) (hf.not_inDB _),
        fun a b hab => absurd (Or.inr ⟨a, b, hab, rfl⟩) (hf.not_inDB _)⟩⟩, hf.level,
    by rw [hf.propagate, hf.trailL]; rfl, hr.marks, hr.cs, hr.ct, hr.csh, hr.inconsistent, ?_, hr.ll⟩
  obtain ⟨n1, n2, n3⟩ := hr.notFlagged
  intro h; unfold Flagged at h; rw [n1, n2, n3] at h; simp at h

theorem countP_interval (k : Nat) : ∀ N, k ≤ N →
    (List.range (N + 1)).countP (fun e => Decidable.decide (1 ≤ e ∧ e ≤ k)) = k := by
  have key : ∀ N, (List.range (N + 1)).countP (fun e => Decidable.decide (1 ≤ e ∧ e ≤ k)) = min k N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.countP_append, ih]
      by_cases h : N + 1 ≤ k
      · simp [h]; omega
      · simp [h]; omega
  intro N hN; rw [key]; omega

theorem reserved_good {F : CNF Nat} {opts : Options} {k N : Nat} {s : Solver} (hr : Reserved s opts k)
    (hcap : CapOK N s) (hk : k ≤ N) (htum : opts.tumble = 0 → k = N)
    (hu0 : s.units.size = 0) (ho : ∃ o : Options, opts = o.clamp) : ImpGood F N s := by
  have hcnt : s.nImp N = k := by
    unfold nImp
    rw [← countP_interval k N hk]
    apply List.countP_congr
    intro e _
    have : s.impB e = true ↔ 1 ≤ e ∧ e ≤ k := by
      rw [impB_iff]; exact ⟨hr.range e, fun ⟨h1, h2⟩ => hr.all e h1 h2⟩
    simp [this]
  refine ⟨⟨hcap, hr.imp, hr.bsize, fun e he => ⟨(hr.range e he).1, by have := (hr.range e he).2; omega⟩, hr.bits,
    by rw [hr.vars, hcnt], fun ht e h1 h2 => hr.all e h1 (by rw [htum (by rw [← hr.options]; exact ht)]; exact h2)⟩,
    fun _ _ => reserved_impBase hr hu0 ho⟩

theorem search_flagged {P : Procedures} (hpre : ∀ s, (P.preprocess s).1 = 0 ∧ Flagged (P.preprocess s).2)
    {s : Solver} (hf : Flagged s) (hi : s.inconsistent = false) : (search P s).1 = 0 := by
  unfold search
  rw [ite_eq_right (by simp [hi])]
  have h1 : (if s.options.luckyearly != 0 then s.lucky else (0, s)) = (0, s) := by
    split
    · exact lucky_flagged s hf
    · rfl
  rw [h1]
  dsimp only
  rw [ite_eq_right (by simp)]
  have h2 : (if s.options.preprocess != 0 && s.options.probe != 0 && s.options.preprocessprobe != 0 then
      P.preprocess s else (0, s)).1 = 0 ∧ Flagged (if s.options.preprocess != 0 && s.options.probe != 0 &&
      s.options.preprocessprobe != 0 then P.preprocess s else (0, s)).2 := by
    split
    · exact hpre s
    · exact ⟨rfl, hf⟩
  generalize (if s.options.preprocess != 0 && s.options.probe != 0 && s.options.preprocessprobe != 0 then
      P.preprocess s else (0, s)) = R at h2
  obtain ⟨r, u⟩ := R
  obtain ⟨hr, hu⟩ := h2
  dsimp only at hr hu ⊢
  subst hr
  rw [ite_eq_right (by simp)]
  have h3 : (if u.options.luckylate != 0 then u.lucky else (0, u)) = (0, u) := by
    split
    · exact lucky_flagged u hu
    · rfl
  rw [h3]
  dsimp only
  rw [ite_eq_right (by simp)]
  split
  · rw [searchLoop_flagged P (((startSearch_fm _).trans (classify_fm _)).flagged hu)]
  · rfl

theorem procedures_hyps :
    (∀ s, (procedures.preprocess s).1 = 0 ∧ Flagged (procedures.preprocess s).2) :=
  fun _s => ⟨rfl, Or.inr (Or.inr rfl)⟩

theorem procsOK {Φ : (Nat → Bool) → Prop} (hred : ReduceOK Φ Solver.reduce)
    (hreph : ProcOK Φ Solver.rephase rephasing) (hprobe : ProbeOK Φ Solver.probe)
    (helim : ProbeOK Φ Solver.eliminate) : ProcsOK Φ procedures :=
  ⟨hred, reorder_ok _, hreph, hprobe, helim⟩

/-- The state handed to `kissat_search` after importing `F`. -/
theorem import_spec {opts : Options} {F : CNF Nat} (hv : CNF.ValidVars F) :
    ImpAll F F.maxVar F.clauses.toList (F.clauses.foldl addClause ((Solver.init opts.clamp).reserve F.maxVar)) := by
  have hn := (maxVar_spec F).2 hv
  have hF : ∀ c ∈ F.clauses.toList, ∀ l ∈ c.literals, l.1 < 2 ^ 30 := by
    intro c hc l hl; have := (maxVar_spec F).1 c hc l hl; omega
  have hu0 : ((Solver.init opts.clamp).reserve F.maxVar).units.size = 0 := by rw [reserve_units]; rfl
  have hg : ImpGood F F.maxVar ((Solver.init opts.clamp).reserve F.maxVar) := by
    by_cases ht : opts.clamp.tumble = 0
    · obtain ⟨hr, hcap⟩ := init_reserve_spec opts.clamp F.maxVar hn ht
      exact reserved_good hr hcap (Nat.le_refl _) (fun _ => rfl) hu0 ⟨opts, rfl⟩
    · obtain ⟨hr, hcap⟩ := init_reserve_lazy opts.clamp F.maxVar hn ht
      exact reserved_good hr hcap (Nat.zero_le _) (fun h => absurd h ht) hu0 ⟨opts, rfl⟩
  have := importAll F F.maxVar (fun c hc l hl => (maxVar_spec F).1 c hc l hl) hF F.clauses.toList (fun c h => h) [] _
    (Or.inr (Or.inr ⟨hg, fun c hc => by simp at hc⟩))
  rw [← Array.foldl_toList]; simpa using this

theorem solve_fst (P : Procedures) (s : Solver) : (Solver.solve P s).1 = (Solver.search P s).1 := by
  unfold Solver.solve
  split
  rename_i heq
  rw [heq]
  split <;> rfl

/-- Soundness of UNSAT answers (assuming the reduce, rephase and probe procedures keep the invariants). -/
theorem solveCNF_unsat {opts : Options} {F : CNF Nat} (hv : CNF.ValidVars F)
    (hred : ∀ Φ, ReduceOK Φ Solver.reduce) (hreph : ∀ Φ, ProcOK Φ Solver.rephase rephasing)
    (hprobe : ∀ Φ, ProbeOK Φ Solver.probe) (helim : ∀ Φ, ProbeOK Φ Solver.eliminate) :
    (solveCNF opts F).1 = 20 → F.Unsat := by
  intro h20
  have hF : ∀ c ∈ F.clauses.toList, ∀ l ∈ c.literals, l.1 < 2 ^ 30 := by
    have := (maxVar_spec F).2 hv; intro c hc l hl; have := (maxVar_spec F).1 c hc l hl; omega
  have hp3 := procedures_hyps
  unfold solveCNF at h20
  dsimp only at h20
  rw [solve_fst] at h20
  rcases import_spec hv with ⟨_, hu⟩ | ⟨hf, hi⟩ | ⟨hg, _⟩
  · exact hu
  · rw [search_flagged hp3 hf hi] at h20; simp at h20
  · have hb := hg.base
    exact unsat_ext hg.1.imp (by have := hg.1.vars_le; have := hg.1.cap.small; omega) hF
      ((kissatSearch_spec (P := procedures) (fun _ => procsOK (hred _) (hreph _) (hprobe _) (helim _)) hp3 hb.search).1 h20)

/-- Soundness of SAT answers (assuming the reduce, rephase and probe procedures keep the invariants). -/
theorem solveCNF_sat {opts : Options} {F : CNF Nat} (hv : CNF.ValidVars F)
    (hred : ∀ Φ, ReduceOK Φ Solver.reduce) (hreph : ∀ Φ, ProcOK Φ Solver.rephase rephasing)
    (hprobe : ∀ Φ, ProbeOK Φ Solver.probe) (helim : ∀ Φ, ProbeOK Φ Solver.eliminate) :
    (solveCNF opts F).1 = 10 → F.Sat (modelOf (solveCNF opts F).2) := by
  intro h10
  have hp3 := procedures_hyps
  unfold solveCNF at h10 ⊢
  dsimp only at h10 ⊢
  rw [solve_fst] at h10
  have hsol : Solver.solve procedures (F.clauses.foldl addClause ((Solver.init opts.clamp).reserve F.maxVar)) =
      ((Solver.search procedures (F.clauses.foldl addClause ((Solver.init opts.clamp).reserve F.maxVar))).1,
        (Solver.search procedures (F.clauses.foldl addClause ((Solver.init opts.clamp).reserve F.maxVar))).2.extendIfNeeded) := by
    unfold Solver.solve
    generalize Solver.search procedures (F.clauses.foldl addClause ((Solver.init opts.clamp).reserve F.maxVar)) = R at h10 ⊢
    obtain ⟨r, t⟩ := R
    simp only at h10 ⊢
    rw [h10]; rfl
  rw [hsol]
  rcases import_spec hv with ⟨hi, _⟩ | ⟨hf, hi⟩ | ⟨hg, hcov⟩
  · unfold search at h10; rw [ite_eq_left hi] at h10; simp at h10
  · rw [search_flagged hp3 hf hi] at h10; simp at h10
  · have hb := hg.base
    obtain ⟨Φ', hS⟩ := (kissatSearch_spec (P := procedures) (fun _ => procsOK (hred _) (hreph _) (hprobe _) (helim _)) hp3 hb.search).2 h10
    have hcI := covS_of_coveredI hb.search.inv (fun c hc => (hcov c hc).1) (fun c hc => (hcov c hc).2)
    exact sat_final hS (covS_of_covI hg.1.noElim hb.search.imp hcI)

end LeanKissat
