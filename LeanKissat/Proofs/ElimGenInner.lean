import LeanKissat.Proofs.ElimGen

/-!
# The inner loop of `generate_resolvents`

`genInner` resolves the first antecedent `cs` (its literals other than `lit` marked) against the
second antecedents `w1s`: every pair is covered by the true literals and the resolvents
(`genInner_spec`).
-/

namespace LeanKissat
namespace Solver

section Frame
variable {Φ : (Nat → Bool) → Prop}

/-- The frame of resolution: the marks, watches and clauses are kept, clauses only become garbage,
  literals only become true, and the activity of the variables is kept. -/
structure GFr (s0 s : Solver) : Prop where
  marks : s.marks = s0.marks
  watches : s.watches = s0.watches
  refs : s.refsL = s0.refsL
  cls : ∀ x ∈ s0.refsL, s.clauseL x = s0.clauseL x
  red : ∀ x ∈ s0.refsL, s.arena.redundant x = s0.arena.redundant x
  live : ∀ x, s.LiveRef x → s0.LiveRef x
  vars : s.vars = s0.vars
  prop : s.propagate = s0.propagate
  tru : ∀ x, s0.IsTrue x → s.IsTrue x
  nv : ∀ x, s0.ValidLit x → nvF s.flags s.asg (IDX x).toNat = nvF s0.flags s0.asg (IDX x).toNat
  gsat : ∀ r, s0.LiveRef r → ¬ s.LiveRef r → ∃ x ∈ s0.clauseL r, s.IsTrue x
  oor : s.outOfResources = s0.outOfResources
  opts : s.options = s0.options

theorem GFr.refl (s : Solver) : GFr s s :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, rfl, rfl, fun _ h => h, fun _ _ => rfl,
    fun _ h h' => absurd h h', rfl, rfl⟩

theorem GFr.trans {a b c : Solver} (h1 : GFr a b) (h2 : GFr b c) : GFr a c := by
  refine ⟨h2.marks.trans h1.marks, h2.watches.trans h1.watches, h2.refs.trans h1.refs,
    fun x hx => (h2.cls x (by rw [h1.refs]; exact hx)).trans (h1.cls x hx),
    fun x hx => (h2.red x (by rw [h1.refs]; exact hx)).trans (h1.red x hx),
    fun x hx => h1.live x (h2.live x hx), h2.vars.trans h1.vars, h2.prop.trans h1.prop,
    fun x hx => h2.tru x (h1.tru x hx),
    fun x hx => (h2.nv x (by unfold ValidLit; rw [h1.vars]; exact hx)).trans (h1.nv x hx), fun r hr hn => ?_,
    h2.oor.trans h1.oor, h2.opts.trans h1.opts⟩
  by_cases hb : b.LiveRef r
  · obtain ⟨x, hx, ht⟩ := h2.gsat r hb hn
    rw [h1.cls r hr.1] at hx
    exact ⟨x, hx, ht⟩
  · obtain ⟨x, hx, ht⟩ := h1.gsat r hr hb
    exact ⟨x, hx, h2.tru x ht⟩

theorem GFr.stats (s : Solver) (st : Counters) : GFr s { s with stats := st } :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, rfl, rfl, fun _ h => h, fun _ _ => rfl,
    fun _ h h' => absurd h h', rfl, rfl⟩

theorem GFr.incons (s : Solver) : GFr s { s with inconsistent := true } :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, rfl, rfl, fun _ h => h, fun _ _ => rfl,
    fun _ h h' => absurd h h', rfl, rfl⟩

theorem GFr.sched {s t : Solver} (h : SchedOnly t s) : GFr s t := by
  obtain ⟨hp, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, rfl, rfl, fun _ h => h, fun _ _ => rfl,
    fun _ h h' => absurd h h', rfl, rfl⟩

theorem GFr.mcg {s : Solver} (hlay : s.arena.Layout) {r : Ref} (hr : r ∈ s.refsL)
    (hsat : ∃ y ∈ s.clauseL r, s.IsTrue y) : GFr s (s.markClauseAsGarbage r) := by
  obtain ⟨-, m2, m3, -⟩ := markClauseAsGarbage_lf s r
  obtain ⟨G, -, hother⟩ := setGarbage_gset hlay hr
  have hch : (s.markClauseAsGarbage r).refsL = s.refsL := by unfold refsL; rw [m2]; exact G.chain hlay
  refine ⟨by rw [markClauseAsGarbage_shape], m3, hch, fun x hx => ?_, fun x hx => ?_,
    fun x hx => (mcg_live hlay hr hx).2.1, mcg_vars s r, mcg_prop' s r, fun x hx => ?_,
    fun x _ => mcg_nv s r _, fun x hx hn => ?_, by rw [markClauseAsGarbage_shape], by rw [markClauseAsGarbage_shape]⟩
  · rw [clauseL_eq_litsL, clauseL_eq_litsL, m2, (G.size hlay hx).2.2]
  · rw [m2, (G.flags hx).1]
  · unfold IsTrue; rw [mcg_asg]; exact hx
  · by_cases e : x = r
    · subst e
      obtain ⟨y, hy, ht⟩ := hsat
      exact ⟨y, hy, by unfold IsTrue at ht ⊢; rw [mcg_asg]; exact ht⟩
    · exfalso
      apply hn
      refine ⟨by rw [hch]; exact hx.1, ?_⟩
      rw [m2, garbage_of_word0 (hother x hx.1 e)]; exact hx.2

theorem GFr.unit {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {x : Lit}
    (hx : s.ValidLit x) (hun : ¬ s.IsTrue x ∧ ¬ s.IsFalse x) (hnv : nvF s.flags s.asg (IDX x).toNat = false) :
    GFr s (s.learnedUnit x) := by
  obtain ⟨f1, f2, -, f4⟩ := learnedUnit_fields s x
  refine ⟨learnedUnit_marksEq s x, f2, by unfold refsL; rw [f1], fun y _ => by unfold clauseL; rw [f1],
    fun y _ => by rw [f1], fun y hy => by unfold LiveRef refsL at hy ⊢; rw [f1] at hy; exact hy,
    (learnedUnit_frame (s := s) x).2.1, f4, fun y hy => isTrue_learnedUnit D.core hx hun.2 hy,
    D.learnedUnit_nv hx hun hnv, fun r hr hn => absurd (by unfold LiveRef refsL at hr ⊢; rw [f1]; exact hr) hn,
    by have hana := assign_anaSide s s.probing 0 false x UNIT_REASON
       simp only [anaSide, Prod.mk.injEq] at hana
       exact hana.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by have hana := assign_anaSide s s.probing 0 false x UNIT_REASON
       simp only [anaSide, Prod.mk.injEq] at hana
       exact hana.2.2.2.2.2.2.2.1⟩

theorem WOf.congr {s0 s : Solver} {l : Lit} {w : UInt32} (h : WOf s0 l w) (hf : GFr s0 s) : WOf s l w := by
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have := h.1 hb; unfold DBin watchesOf at this ⊢; rw [hf.watches]; exact this
  · obtain ⟨a, b, c⟩ := h.2 hb
    refine ⟨by rw [hf.refs]; exact a, by rw [hf.red _ a]; exact b, fun hg => ?_⟩
    rw [hf.cls _ a]
    apply c
    cases e : s0.arena.garbage (watchRef w)
    · rfl
    · exfalso
      have : s.LiveRef (watchRef w) := ⟨by rw [hf.refs]; exact a, hg⟩
      have := (hf.live _ this).2; rw [e] at this; simp at this

theorem wcl_congr {s0 s : Solver} {l : Lit} {w : UInt32} (hw : WOf s0 l w) (hf : GFr s0 s) : wcl s l w = wcl s0 l w := by
  unfold wcl
  split
  · rfl
  · rename_i hb
    exact hf.cls _ (hw.2 (by simpa using hb)).1

end Frame

/-! ### The inner loop -/

section Inner
variable {Φ : (Nat → Bool) → Prop}

/-- The fixed context of the inner loop: the first antecedent `cs` of `lit` (its other literals
  marked) and the second antecedents `w1s` (watches of `NOT lit`). -/
structure GICtx (Φ : (Nat → Bool) → Prop) (lit : Lit) (cs : Array Lit) (w1s : Array UInt32) (s0 : Solver) : Prop where
  ante : AnteC Φ s0 lit cs.toList
  marks : ∀ x, s0.ValidLit x → (s0.marks.get! x.toNat ≠ 0 ↔ x ∈ cs.toList ∧ x ≠ lit)
  wof : ∀ k, k < w1s.size → WOf s0 (NOT lit) w1s[k]!

/-- The invariant of the inner loop before position `j`. -/
structure GIInv (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (lit : Lit) (cs : Array Lit)
    (w1s : Array UInt32) (s0 : Solver) (j : Nat) (s : Solver) (res : Array Lit) (Rs : List (List Lit)) : Prop where
  di : DI Φ S P conn s
  fr : GFr s0 s
  un : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit
  nt : ∀ x ∈ cs.toList, x ≠ lit → ¬ s.IsTrue x
  rl : ResList res Rs
  rv : ∀ R ∈ Rs, ResV Φ s lit R
  cov : ∀ k, k < j → k < w1s.size → wlive s w1s[k]! → Cov2 s Rs lit cs.toList (wcl s0 (NOT lit) w1s[k]!)

/-- The outcome of the inner loop. -/
structure GIOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (lit : Lit) (cs : Array Lit)
    (w1s : Array UInt32) (s0 : Solver) (Rs : List (List Lit)) (r : GenState) : Prop where
  incons : r.2.1.inconsistent = true → ¬ ∃ β, Φ β
  di : r.2.1.inconsistent = false → DI Φ S P conn r.2.1
  fr : GFr s0 r.2.1
  un : ¬ r.2.1.IsTrue lit ∧ ¬ r.2.1.IsFalse lit
  cons : r.1 = false → r.2.1.inconsistent = false
  ok : r.1 = false → ∃ Rs', ResList r.2.2.1 (Rs ++ Rs') ∧ (∀ R ∈ Rs ++ Rs', ResV Φ r.2.1 lit R) ∧
    ∀ k, k < w1s.size → wlive r.2.1 w1s[k]! → Cov2 r.2.1 (Rs ++ Rs') lit cs.toList (wcl s0 (NOT lit) w1s[k]!)

theorem GIInv.next {S : Solver → Prop} {P : Nat} {conn : Bool} {lit : Lit} {cs : Array Lit} {w1s : Array UInt32}
    {s0 s s' : Solver} {j : Nat} {res res' : Array Lit} {Rs Rs' : List (List Lit)}
    (I : GIInv Φ S P conn lit cs w1s s0 j s res Rs) (D' : DI Φ S P conn s') (F : GFr s s')
    (hun : ¬ s'.IsTrue lit ∧ ¬ s'.IsFalse lit) (hnt : ∀ x ∈ cs.toList, x ≠ lit → ¬ s'.IsTrue x)
    (hrl : ResList res' (Rs ++ Rs')) (hrv : ∀ R ∈ Rs', ResV Φ s' lit R)
    (hcov : wlive s' w1s[j]! → Cov2 s' (Rs ++ Rs') lit cs.toList (wcl s0 (NOT lit) w1s[j]!)) :
    GIInv Φ S P conn lit cs w1s s0 (j + 1) s' res' (Rs ++ Rs') := by
  refine ⟨D', I.fr.trans F, hun, hnt, hrl, fun R hR => ?_, fun k hk hk' hl => ?_⟩
  · rcases List.mem_append.mp hR with hR | hR
    · exact (I.rv R hR).congr F.vars (fun x hx => F.nv x ((I.rv R hR).valid x hx))
    · exact hrv R hR
  · by_cases e : k = j
    · subst e; exact hcov hl
    · have hl' : wlive s w1s[k]! := by
        rcases hl with hl | hl
        · exact Or.inl hl
        · exact Or.inr (F.live _ hl)
      exact (I.cov k (by omega) hk' hl').mono F.tru (fun R hR => List.mem_append_left _ hR)

theorem GIOut.app {S : Solver → Prop} {P : Nat} {conn : Bool} {lit : Lit} {cs : Array Lit} {w1s : Array UInt32}
    {s0 : Solver} {Rs X : List (List Lit)} {r : GenState} (h : GIOut Φ S P conn lit cs w1s s0 (Rs ++ X) r) :
    GIOut Φ S P conn lit cs w1s s0 Rs r := by
  refine ⟨h.incons, h.di, h.fr, h.un, h.cons, fun hf => ?_⟩
  obtain ⟨Rs', h1, h2, h3⟩ := h.ok hf
  exact ⟨X ++ Rs', by rw [← List.append_assoc]; exact h1, by rw [← List.append_assoc]; exact h2,
    fun k hk hl => by rw [← List.append_assoc]; exact h3 k hk hl⟩

theorem get_after {a b : Array UInt32} {u : UInt32} (h : a.toList = b.toList ++ [u]) : a[b.size]! = u := by
  have hs : b.size < a.size := by have := congrArg List.length h; simp at this; omega
  rw [getElem!_pos a b.size hs, ← Array.getElem_toList]
  simp [h]

theorem resList_shrink {res res2 : Array Lit} {L : List Lit} (h : res2.toList = res.toList ++ L) :
    (res2.shrink res.size).toList = res.toList := by
  rw [Array.toList_shrink, h, List.take_left' (by simp)]

theorem genInner_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {lit : Lit} {cs : Array Lit} {w1s : Array UInt32}
    {s0 : Solver} (limit : UInt64) (clslim : Nat) (hC : GICtx Φ lit cs w1s s0) :
    ∀ m j s res Rs resolved, w1s.size - j = m → GIInv Φ S P conn lit cs w1s s0 j s res Rs →
      GIOut Φ S P conn lit cs w1s s0 Rs (genInner lit cs w1s limit clslim j s res resolved) := by
  intro m
  induction m with
  | zero =>
    intro j s res Rs resolved hm I
    rw [genInner, ite_eq_right (by omega)]
    exact ⟨fun h => by rw [I.di.incons] at h; simp at h, fun _ => I.di, I.fr, I.un, fun _ => I.di.incons,
      fun _ => ⟨[], by simp; exact I.rl, by simp; exact I.rv, fun k hk hl => by
        rw [List.append_nil]; exact I.cov k (by omega) hk hl⟩⟩
  | succ m ih =>
    intro j s res Rs resolved hm I
    have hj : j < w1s.size := by omega
    have D := I.di
    have hc : s.Core := D.core
    have hw0 : WOf s0 (NOT lit) w1s[j]! := hC.wof j hj
    have hw : WOf s (NOT lit) w1s[j]! := hw0.congr I.fr
    have hwcl : wcl s (NOT lit) w1s[j]! = wcl s0 (NOT lit) w1s[j]! := wcl_congr hw0 I.fr
    -- the recursive call with the same resolvents
    have next : ∀ s' res', GIInv Φ S P conn lit cs w1s s0 (j + 1) s' res' Rs →
        GIOut Φ S P conn lit cs w1s s0 Rs (genInner lit cs w1s limit clslim (j + 1) s' res' resolved) :=
      fun s' res' I' => ih (j + 1) s' res' Rs resolved (by omega) I'
    rw [genInner, ite_eq_left hj]
    dsimp only
    split
    · rename_i hg
      apply next s res ⟨D, I.fr, I.un, I.nt, I.rl, I.rv, fun k hk hk' hl => ?_⟩
      by_cases e : k = j
      · subst e
        exfalso
        unfold watchGarbage at hg
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
        rcases hl with hl | hl
        · rw [hl] at hg; simp at hg
        · rw [hl.2] at hg; simp at hg
      · exact I.cov k (by omega) hk' hl
    rename_i hg
    have hl : wlive s w1s[j]! := by
      unfold watchGarbage at hg
      by_cases hb : watchIsBinary w1s[j]! = true
      · exact Or.inl hb
      · have hb' : watchIsBinary w1s[j]! = false := by simpa using hb
        right
        refine ⟨(hw.2 hb').1, ?_⟩
        revert hg; rw [hb']; cases s.arena.garbage (watchRef w1s[j]!) <;> simp
    have hD := D.ante hw hl
    have hds : (s.watchLits (NOT lit) w1s[j]!).toList = wcl s (NOT lit) w1s[j]! := watchLits_toList _ _ _
    -- the statistics update
    have D1 : DI Φ S P conn (INC! s eliminate_resolutions) := D.flagsStats s.flags _ rfl rfl
    have F1 : GFr s0 (INC! s eliminate_resolutions) := I.fr.trans (GFr.stats s _)
    have hc1 : (INC! s eliminate_resolutions).Core := D1.core
    -- the marked literals of the first antecedent
    have hC' : ∀ x, x ∈ cs.toList.filter (· ≠ lit) ↔ x ∈ cs.toList ∧ x ≠ lit := fun x => by
      simp [List.mem_filter]
    have hm : ∀ x ∈ (s.watchLits (NOT lit) w1s[j]!).toList, x ≠ NOT lit →
        ((INC! s eliminate_resolutions).marks.get! x.toNat ≠ 0 ↔ x ∈ cs.toList.filter (· ≠ lit)) ∧
        ((INC! s eliminate_resolutions).marks.get! (NOT x).toNat ≠ 0 ↔ NOT x ∈ cs.toList.filter (· ≠ lit)) := by
      intro x hx _
      rw [hds] at hx
      have hv : s0.ValidLit x := by have := hD.valid x hx; unfold ValidLit at this ⊢; rw [← I.fr.vars]; exact this
      have hv' : s0.ValidLit (NOT x) := by unfold ValidLit at hv ⊢; rw [IDX_NOT]; exact hv
      have e : (INC! s eliminate_resolutions).marks = s0.marks := I.fr.marks
      rw [e, hC', hC']
      exact ⟨hC.marks x hv, hC.marks _ hv'⟩
    have RS := resolveSecond_spec hc1 (NOT lit) (s.watchLits (NOT lit) w1s[j]!) _ hm _ 0 res rfl
    split
    · rename_i sat res2 heq
      rw [heq] at RS
      obtain ⟨-, hf, ⟨L, hL⟩⟩ := RS
      have hres := resList_shrink hL
      have hRL : ResList (res2.shrink res.size) (Rs ++ []) := by
        have := I.rl; unfold ResList at this ⊢; rw [hres, List.append_nil]; exact this
      have hnoR : ∀ R ∈ ([] : List (List Lit)), ResV Φ s lit R := fun R h => absurd h (by simp)
      rcases hf rfl with ⟨o, ho1, ho, hne, hot⟩ | ⟨hnone, y, hy, hne, hny⟩
      · subst ho1
        dsimp only
        rw [hds, hwcl] at ho
        split
        · -- a satisfied binary clause
          have R := next _ _ (by
            have := I.next (Rs' := []) D1 (GFr.stats s _) I.un I.nt hRL (fun R h => absurd h (by simp))
              (fun _ => cov2_right ho hne hot)
            rw [List.append_nil] at this; exact this)
          exact R
        · -- a satisfied large clause is removed
          rename_i hb
          have hb' : watchIsBinary w1s[j]! = false := by simpa using hb
          have hr : (INC! s eliminate_resolutions).LiveRef (watchRef w1s[j]!) := by
            rcases hl with hl | hl
            · rw [hl] at hb'; simp at hb'
            · exact hl
          have ho' : o ∈ (INC! s eliminate_resolutions).clauseL (watchRef w1s[j]!) := by
            rw [← hwcl] at ho; unfold wcl at ho; rw [ite_eq_right (by rw [hb']; simp)] at ho; exact ho
          have hS := updateAfterRemovingClause_sched ((INC! s eliminate_resolutions).markClauseAsGarbage (watchRef w1s[j]!))
            (watchRef w1s[j]!) o
          have D2 := (D1.garbageSat hr.1 ⟨o, ho', hot⟩).sched hS
          have Fl : GFr s ((INC! s eliminate_resolutions).eliminateClause (watchRef w1s[j]!) o) :=
            (GFr.stats s _).trans ((GFr.mcg D1.lay hr.1 ⟨o, ho', hot⟩).trans (GFr.sched hS))
          have hasg : ((INC! s eliminate_resolutions).eliminateClause (watchRef w1s[j]!) o).asg = s.asg := by
            unfold eliminateClause; rw [hS.fields.2.2.1, mcg_asg]
          have hT : ∀ x, ((INC! s eliminate_resolutions).eliminateClause (watchRef w1s[j]!) o).IsTrue x ↔ s.IsTrue x :=
            fun x => by unfold IsTrue; rw [hasg]
          have hF : ∀ x, ((INC! s eliminate_resolutions).eliminateClause (watchRef w1s[j]!) o).IsFalse x ↔ s.IsFalse x :=
            fun x => by unfold IsFalse; rw [hasg]
          have := I.next (Rs' := []) D2 Fl ⟨fun h => I.un.1 ((hT _).mp h), fun h => I.un.2 ((hF _).mp h)⟩
            (fun x hx hne' h => I.nt x hx hne' ((hT _).mp h)) hRL (fun R h => absurd h (by simp))
            (fun _ => cov2_right ho hne ((hT _).mpr hot))
          rw [List.append_nil] at this
          exact next _ _ this
      · subst hnone
        dsimp only
        have := I.next (Rs' := []) D1 (GFr.stats s _) I.un I.nt hRL (fun R h => absurd h (by simp))
          (fun _ τ hneg _ _ => by
            rw [hds, hwcl] at hy
            have hny' := (List.mem_filter.mp hny)
            by_cases ht : τ y = true
            · exact Or.inr ⟨y, hy, hne, ht⟩
            · refine Or.inl ⟨NOT y, hny'.1, by simpa using hny'.2, ?_⟩
              rw [hneg]; simpa using ht)
        rw [List.append_nil] at this
        exact next _ _ this
    · rename_i x res2 heq
      rw [heq] at RS
      obtain ⟨hR1, -, -⟩ := RS
      obtain ⟨R, hR, hsub, hRm, hcover⟩ := hR1 rfl
      have hA := hC.ante
      have hAv : ∀ x ∈ cs.toList, s.ValidLit x := fun x hx => by
        have := hA.valid x hx; unfold ValidLit at this ⊢; rw [I.fr.vars]; exact this
      have hAn : ∀ x ∈ cs.toList, nvF s.flags s.asg (IDX x).toNat = false := fun x hx => by
        rw [I.fr.nv x (hA.valid x hx)]; exact hA.act x hx
      -- the literals of the resolvent from the second antecedent
      have hRD : ∀ x ∈ R, x ∈ wcl s (NOT lit) w1s[j]! := fun x hx => by
        have := hsub.subset hx
        rw [List.drop_zero, hds] at this; exact this
      -- the literals of the resolvent from the first antecedent
      obtain ⟨Cf, hCf⟩ : ∃ Cf, Cf = cs.toList.filter (fun o => !(o == lit || vNeg ((INC! s eliminate_resolutions).value o))) :=
        ⟨_, rfl⟩
      have hP := pushFirst_toList (INC! s eliminate_resolutions) lit cs res2
      rw [← hCf, hR, List.append_assoc] at hP
      have hCfm : ∀ x, x ∈ Cf ↔ x ∈ cs.toList ∧ x ≠ lit ∧ ¬ s.IsFalse x := by
        intro x
        rw [hCf, List.mem_filter]
        have := vneg_val hc1 x
        constructor
        · rintro ⟨h1, h2⟩
          simp only [Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
          exact ⟨h1, h2.1, fun hf => by rw [this.mpr hf] at h2; simp at h2⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, ?_⟩
          simp only [Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
          refine ⟨h2, ?_⟩
          cases e : vNeg ((INC! s eliminate_resolutions).value x)
          · rfl
          · exact absurd (this.mp e) h3
      -- the clauses without the pivot
      have hC' : ∀ x, x ∈ cs.toList.filter (· ≠ lit) ↔ x ∈ cs.toList ∧ x ≠ lit := fun x => by
        simp [List.mem_filter]
      have hD' : ∀ x, x ∈ (wcl s (NOT lit) w1s[j]!).filter (· ≠ NOT lit) ↔ x ∈ wcl s (NOT lit) w1s[j]! ∧ x ≠ NOT lit :=
        fun x => by simp [List.mem_filter]
      have hidx : ∀ y ∈ wcl s (NOT lit) w1s[j]!, ∃ k, k < (s.watchLits (NOT lit) w1s[j]!).size ∧
          (s.watchLits (NOT lit) w1s[j]!)[k]! = y := by
        intro y hy
        rw [← hds] at hy
        obtain ⟨k, hk, e⟩ := List.getElem_of_mem hy
        refine ⟨k, by simpa using hk, ?_⟩
        rw [getElem!_pos _ k (by simpa using hk)]; rw [← e]; simp
      have hfalse : ∀ y ∈ cs.toList.filter (· ≠ lit) ++ (wcl s (NOT lit) w1s[j]!).filter (· ≠ NOT lit),
          y ∉ R ++ Cf → s.IsFalse y := by
        intro y hy hn
        have hC1 : ∀ y, y ∈ cs.toList → y ≠ lit → y ∉ Cf → s.IsFalse y := fun y h1 h2 h3 =>
          Classical.byContradiction fun h4 => h3 ((hCfm y).mpr ⟨h1, h2, h4⟩)
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨h1, h2⟩ := (hC' y).mp hy
          exact hC1 y h1 h2 (fun h => hn (List.mem_append_right _ h))
        · obtain ⟨h1, h2⟩ := (hD' y).mp hy
          obtain ⟨k, hk, e⟩ := hidx y h1
          rcases hcover k (Nat.zero_le _) hk (by rw [e]; exact h2) with a | a | a
          · rw [e] at a; exact a
          · rw [e] at a
            obtain ⟨b1, b2⟩ := (hC' y).mp a
            exact hC1 y b1 b2 (fun h => hn (List.mem_append_right _ h))
          · rw [e] at a; exact absurd (List.mem_append_left _ a) hn
      have hmemRF : ∀ x ∈ R ++ Cf, ¬ s.IsTrue x ∧ ¬ s.IsFalse x ∧
          x ∈ cs.toList.filter (· ≠ lit) ++ (wcl s (NOT lit) w1s[j]!).filter (· ≠ NOT lit) := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨h1, h2, h3, -, -⟩ := hRm x hx
          exact ⟨h2, h3, List.mem_append_right _ ((hD' x).mpr ⟨hRD x hx, h1⟩)⟩
        · obtain ⟨h1, h2, h3⟩ := (hCfm x).mp hx
          exact ⟨I.nt x h1 h2, h3, List.mem_append_left _ ((hC' x).mpr ⟨h1, h2⟩)⟩
      have hvar : ∀ x ∈ cs.toList.filter (· ≠ lit) ++ (wcl s (NOT lit) w1s[j]!).filter (· ≠ NOT lit),
          IDX x ≠ IDX lit := by
        intro x hx e
        rcases (IDX_eq_iff x lit).mp e with e | e
        · rcases List.mem_append.mp hx with hx | hx
          · exact ((hC' x).mp hx).2 e
          · have h1 := ((hD' x).mp hx).1
            rw [e] at h1
            exact hD.taut _ hD.mem (by rw [NOT_NOT]; exact h1)
        · rcases List.mem_append.mp hx with hx | hx
          · have h1 := ((hC' x).mp hx).1
            rw [e] at h1
            exact hA.taut _ hA.mem h1
          · exact ((hD' x).mp hx).2 e
      have hvalid : ∀ x ∈ cs.toList.filter (· ≠ lit) ++ (wcl s (NOT lit) w1s[j]!).filter (· ≠ NOT lit),
          s.ValidLit x ∧ nvF s.flags s.asg (IDX x).toNat = false := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · have := ((hC' x).mp hx).1; exact ⟨hAv x this, hAn x this⟩
        · have := ((hD' x).mp hx).1; exact ⟨hD.valid x this, hD.act x this⟩
      have himp := implied_resolve (lit := lit) hA.imp hD.imp
      have hsize : ((INC! s eliminate_resolutions).pushFirst lit cs res2).size - res.size = (R ++ Cf).length := by
        have := congrArg List.length hP
        simp only [Array.length_toList, List.length_append] at this
        simp only [List.length_append]; omega
      rw [hsize]
      have hRL0 : ResList (((INC! s eliminate_resolutions).pushFirst lit cs res2).shrink res.size) (Rs ++ []) := by
        have := I.rl; unfold ResList at this ⊢; rw [resList_shrink hP, List.append_nil]; exact this
      split
      · -- the limit of resolutions is exceeded
        exact ⟨fun h => by rw [D1.incons] at h; simp at h, fun _ => D1, F1, I.un, fun h => absurd h (by simp),
          fun h => absurd h (by simp)⟩
      split
      · -- the empty resolvent
        rename_i _ h0
        have hRF0 : R ++ Cf = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
        refine ⟨fun _ => D1.unsat_of himp (fun y hy => hfalse y hy (by rw [hRF0]; simp)), fun h => absurd h (by simp),
          F1.trans (GFr.incons _), I.un, fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
      split
      · -- a unit
        rename_i _ _ h1
        obtain ⟨u, hu⟩ : ∃ u, R ++ Cf = [u] := List.length_eq_one_iff.mp (by simpa using h1)
        have hget : ((INC! s eliminate_resolutions).pushFirst lit cs res2)[res.size]! = u :=
          get_after (by rw [hP, hu])
        rw [hget]
        have huR : u ∈ R ++ Cf := by rw [hu]; simp
        obtain ⟨ut, uf, um⟩ := hmemRF u huR
        obtain ⟨uv, un⟩ := hvalid u um
        have hiu : Implied Φ [u] := D1.unit_of himp (fun y hy hne => hfalse y hy (by rw [hu]; simpa using hne))
        have D3 := D1.unit uv ⟨ut, uf⟩ un hiu
        have F3 : GFr s ((INC! s eliminate_resolutions).learnedUnit u) :=
          (GFr.stats s _).trans (GFr.unit D1 uv ⟨ut, uf⟩ un)
        have hT3 := learnedUnit_isTrue (s := INC! s eliminate_resolutions) hc1 uv
        have hF3 := learnedUnit_isFalse (s := INC! s eliminate_resolutions) hc1 uv
        have hul : u ≠ lit ∧ u ≠ NOT lit := by
          have := hvar u um
          exact ⟨fun e => this (by rw [e]), fun e => this (by rw [e, IDX_NOT])⟩
        have hun3 : ¬ ((INC! s eliminate_resolutions).learnedUnit u).IsTrue lit ∧
            ¬ ((INC! s eliminate_resolutions).learnedUnit u).IsFalse lit := by
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases (hT3 lit).mp h with e | ⟨-, h'⟩
            · exact hul.1 e.symm
            · exact I.un.1 h'
          · rcases (hF3 lit).mp h with e | ⟨-, h'⟩
            · exact hul.2 (by rw [e, NOT_NOT])
            · exact I.un.2 h'
        have hu3 : ((INC! s eliminate_resolutions).learnedUnit u).IsTrue u := (hT3 u).mpr (Or.inl rfl)
        have hcovu : Cov2 ((INC! s eliminate_resolutions).learnedUnit u) (Rs ++ []) lit cs.toList
            (wcl s0 (NOT lit) w1s[j]!) := by
          rcases List.mem_append.mp um with h | h
          · obtain ⟨a, b⟩ := (hC' u).mp h; exact cov2_left a b hu3
          · obtain ⟨a, b⟩ := (hD' u).mp h; rw [hwcl] at a; exact cov2_right a b hu3
        have hmk3 : ((INC! s eliminate_resolutions).learnedUnit u).marks = s0.marks := (I.fr.trans F3).marks
        rw [hmk3]
        have hu0 : s0.ValidLit u := by unfold ValidLit at uv ⊢; rw [← I.fr.vars]; exact uv
        split
        · -- the first antecedent is not satisfied
          rename_i hz
          have hz' : ¬ (u ∈ cs.toList ∧ u ≠ lit) := fun h => by
            have := (hC.marks u hu0).mpr h; simp at hz; exact this hz
          have := I.next (Rs' := []) D3 F3 hun3 (fun x hx hne h => by
              rcases (hT3 x).mp h with e | ⟨-, h'⟩
              · subst e; exact hz' ⟨hx, hne⟩
              · exact I.nt x hx hne h') hRL0 (fun R h => absurd h (by simp)) (fun _ => hcovu)
          rw [List.append_nil] at this
          exact ih (j + 1) _ _ Rs (resolved + 1) (by omega) this
        · -- the first antecedent is satisfied by the unit
          rename_i hz
          have hz' : u ∈ cs.toList ∧ u ≠ lit := (hC.marks u hu0).mp (by simpa using hz)
          refine ⟨fun h => by rw [D3.incons] at h; simp at h, fun _ => D3, I.fr.trans F3, hun3, fun _ => D3.incons,
            fun _ => ?_⟩
          refine ⟨[], hRL0, fun R hR => ?_, fun k _ _ => cov2_left hz'.1 hz'.2 hu3⟩
          rw [List.append_nil] at hR
          exact (I.rv R hR).congr F3.vars (fun x hx => F3.nv x ((I.rv R hR).valid x hx))
      split
      · -- the resolvent is too long
        exact ⟨fun h => by rw [D1.incons] at h; simp at h, fun _ => D1, F1, I.un, fun h => absurd h (by simp),
          fun h => absurd h (by simp)⟩
      · -- a new resolvent
        have hRL5 : ResList (((INC! s eliminate_resolutions).pushFirst lit cs res2).push INVALID_LIT)
            (Rs ++ [R ++ Cf]) := by
          have := I.rl
          unfold ResList at this ⊢
          rw [Array.toList_push, hP, this]
          simp
        have hnR : R.Nodup := by
          have := hD.nodup; rw [← hds] at this
          exact hsub.nodup (by rw [List.drop_zero]; exact this)
        have hnC : Cf.Nodup := by rw [hCf]; exact hA.nodup.filter _
        have hRC : ∀ x ∈ R, x ∉ Cf := fun x hx h => (hRm x hx).2.2.2.1 ((hC' x).mpr ⟨((hCfm x).mp h).1, ((hCfm x).mp h).2.1⟩)
        have hV : ResV Φ (INC! s eliminate_resolutions) lit (R ++ Cf) := by
          refine ⟨D1.implied_sub himp (fun y hy hny => hfalse y hy hny),
            List.nodup_append.mpr ⟨hnR, hnC, fun x hx y hy e => hRC x hx (e ▸ hy)⟩, fun x hx hnx => ?_,
            fun x hx => (hvalid x (hmemRF x hx).2.2).1, fun x hx => (hvalid x (hmemRF x hx).2.2).2,
            fun x hx => hvar x (hmemRF x hx).2.2⟩
          have hCC : ∀ y ∈ Cf, y ∈ cs.toList.filter (· ≠ lit) := fun y hy =>
            (hC' y).mpr ⟨((hCfm y).mp hy).1, ((hCfm y).mp hy).2.1⟩
          rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hnx with hnx | hnx
          · exact hD.taut x (hRD x hx) (hRD _ hnx)
          · exact (hRm x hx).2.2.2.2 (hCC _ hnx)
          · exact (hRm _ hnx).2.2.2.2 (by rw [NOT_NOT]; exact hCC x hx)
          · exact hA.taut x ((hCfm x).mp hx).1 ((hCfm _).mp hnx).1
        have hcov5 : Cov2 (INC! s eliminate_resolutions) (Rs ++ [R ++ Cf]) lit cs.toList (wcl s0 (NOT lit) w1s[j]!) := by
          intro τ _ _ hr
          obtain ⟨x, hx, ht⟩ := hr (R ++ Cf) (by simp)
          rcases List.mem_append.mp (hmemRF x hx).2.2 with h | h
          · obtain ⟨a, b⟩ := (hC' x).mp h; exact Or.inl ⟨x, a, b, ht⟩
          · obtain ⟨a, b⟩ := (hD' x).mp h; rw [hwcl] at a; exact Or.inr ⟨x, a, b, ht⟩
        have I5 := I.next (Rs' := [R ++ Cf]) D1 (GFr.stats s _) I.un I.nt hRL5
          (fun R' h => by simp at h; rw [h]; exact hV) (fun _ => hcov5)
        exact (ih (j + 1) _ _ (Rs ++ [R ++ Cf]) (resolved + 1) (by omega) I5).app

end Inner

end Solver
end LeanKissat
