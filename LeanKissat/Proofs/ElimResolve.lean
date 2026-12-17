import LeanKissat.Proofs.ElimDef

/-!
# The resolution of `kissat_generate_resolvents` (resolve.c)

Every pair of clauses of `lit` and `NOT lit` is covered by the true literals and the resolvents
(`resolveAll_spec`): directly, by the definition of the variable by the gate clauses, or as a
tautology.
-/

namespace LeanKissat
namespace Solver

section Resolve
variable {Φ : (Nat → Bool) → Prop}

/-- The outcome of the resolution. -/
structure RAOut' (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (s : Solver) (lit : Lit)
    (r : GenState) : Prop where
  incons : r.2.1.inconsistent = true → ¬ ∃ β, Φ β
  di : r.2.1.inconsistent = false → DI Φ S P conn r.2.1
  fr : GFr s r.2.1
  un : r.2.1.inconsistent = false → ¬ r.2.1.IsTrue lit ∧ ¬ r.2.1.IsFalse lit
  ok : r.1 = false → r.2.1.inconsistent = false ∧ ∃ Rs, ResList r.2.2.1 Rs ∧ (∀ R ∈ Rs, ResV Φ r.2.1 lit R) ∧
    ∀ w0 ∈ (r.2.1.watchesOf lit).data.toList, ∀ w1 ∈ (r.2.1.watchesOf (NOT lit)).data.toList,
      wlive r.2.1 w0 → wlive r.2.1 w1 → Cov2 r.2.1 Rs lit (wcl r.2.1 lit w0) (wcl r.2.1 (NOT lit) w1)

theorem goInv_start {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {lit : Lit}
    (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (w0s w1s : Array UInt32) :
    GOInv Φ S P conn lit w0s w1s s 0 s #[] [] :=
  ⟨D, GFr.refl s, hun, by unfold ResList; rfl, fun R h => absurd h (by simp), fun i h => absurd h (by omega)⟩

/-- A gate clause is live at the end, unless satisfied. -/
theorem gate_live {s2 s t : Solver} {l : Lit} {w : UInt32} (F2 : GFr s2 s) (Ft : GFr s t)
    (hl : ∀ w ∈ (s.watchesOf l).data.toList, watchIsBinary w = false → s2.LiveRef (watchRef w))
    (hw : w ∈ (s.watchesOf l).data.toList) :
    wlive t w ∨ (watchIsBinary w = false ∧ ∃ x ∈ s.clauseL (watchRef w), t.IsTrue x) := by
  by_cases hb : watchIsBinary w = true
  · exact Or.inl (Or.inl hb)
  · have hb' : watchIsBinary w = false := by simpa using hb
    have h2 := hl w hw hb'
    have F := F2.trans Ft
    by_cases ht : t.LiveRef (watchRef w)
    · exact Or.inl (Or.inr ht)
    · obtain ⟨x, hx, hxt⟩ := F.gsat _ h2 ht
      rw [← F2.cls _ h2.1] at hx
      exact Or.inr ⟨hb', x, hx, hxt⟩

/-- The coverage of all pairs from the gate resolutions. -/
theorem gate_cover {s2 s t : Solver} {lit : Lit} {g : Gates} {a0 a1 : Array UInt32} {Rs : List (List Lit)}
    (hG : GateOK s lit g) (F2 : GFr s2 s) (Ft : GFr s t) (hc : t.Core) (hun : ¬ t.IsTrue lit ∧ ¬ t.IsFalse lit)
    (hl0 : ∀ w ∈ (s.watchesOf lit).data.toList, watchIsBinary w = false → s2.LiveRef (watchRef w))
    (hl1 : ∀ w ∈ (s.watchesOf (NOT lit)).data.toList, watchIsBinary w = false → s2.LiveRef (watchRef w))
    (hcnt0 : ∀ x, (s.watchesOf lit).data.toList.count x ≤ a0.toList.count x + g.g0.toList.count x)
    (hcnt1 : ∀ x, (s.watchesOf (NOT lit)).data.toList.count x ≤ a1.toList.count x + g.g1.toList.count x)
    (C1 : ∀ i, i < g.g0.size → ∀ k, k < a1.size → wlive t g.g0[i]! → wlive t a1[k]! →
      Cov2 t Rs lit (wcl s lit g.g0[i]!) (wcl s (NOT lit) a1[k]!))
    (C2 : ∀ i, i < g.g1.size → ∀ k, k < a0.size → wlive t g.g1[i]! → wlive t a0[k]! →
      Cov2 t Rs lit (wcl s lit a0[k]!) (wcl s (NOT lit) g.g1[i]!))
    (C3 : g.resolveGate = true → ∀ i, i < g.g0.size → ∀ k, k < g.g1.size → wlive t g.g0[i]! → wlive t g.g1[k]! →
      Cov2 t Rs lit (wcl s lit g.g0[i]!) (wcl s (NOT lit) g.g1[k]!)) :
    ∀ w0 ∈ (s.watchesOf lit).data.toList, ∀ w1 ∈ (s.watchesOf (NOT lit)).data.toList, wlive t w0 → wlive t w1 →
      Cov2 t Rs lit (wcl s lit w0) (wcl s (NOT lit) w1) := by
  have side0 : ∀ w ∈ (s.watchesOf lit).data.toList, w ∈ a0.toList ∨ w ∈ g.g0.toList := by
    intro w hw
    have := hcnt0 w
    have hp := List.count_pos_iff.mpr hw
    by_cases h : w ∈ a0.toList
    · exact Or.inl h
    · right; rw [List.count_eq_zero.mpr h] at this; exact List.count_pos_iff.mp (by omega)
  have side1 : ∀ w ∈ (s.watchesOf (NOT lit)).data.toList, w ∈ a1.toList ∨ w ∈ g.g1.toList := by
    intro w hw
    have := hcnt1 w
    have hp := List.count_pos_iff.mpr hw
    by_cases h : w ∈ a1.toList
    · exact Or.inl h
    · right; rw [List.count_eq_zero.mpr h] at this; exact List.count_pos_iff.mp (by omega)
  -- a gate clause and an antecedent
  have cGA : ∀ w0 ∈ g.g0.toList, ∀ w1 ∈ a1.toList, wlive t w0 → wlive t w1 →
      Cov2 t Rs lit (wcl s lit w0) (wcl s (NOT lit) w1) := by
    intro w0 h0 w1 h1 l0 l1
    obtain ⟨i, hi, rfl⟩ := arr_index_of_mem h0
    obtain ⟨k, hk, rfl⟩ := arr_index_of_mem h1
    exact C1 i hi k hk l0 l1
  have cAG : ∀ w0 ∈ a0.toList, ∀ w1 ∈ g.g1.toList, wlive t w0 → wlive t w1 →
      Cov2 t Rs lit (wcl s lit w0) (wcl s (NOT lit) w1) := by
    intro w0 h0 w1 h1 l0 l1
    obtain ⟨i, hi, rfl⟩ := arr_index_of_mem h1
    obtain ⟨k, hk, rfl⟩ := arr_index_of_mem h0
    exact C2 i hi k hk l1 l0
  -- a gate clause falsified by `τ` is live at the end
  have hfl : ∀ {l : Lit} {w : UInt32}, (∀ w ∈ (s.watchesOf l).data.toList, watchIsBinary w = false → s2.LiveRef (watchRef w)) →
      w ∈ (s.watchesOf l).data.toList → ∀ τ : Lit → Bool, (∀ x, t.IsTrue x → τ x = true) →
      (∀ x ∈ wcl s l w, x ≠ l → τ x = false) → (∀ x, t.IsTrue x → x ≠ l) → wlive t w := by
    intro l w hl hw τ hr hf hnl
    rcases gate_live F2 Ft hl hw with h | ⟨hb, x, hx, hxt⟩
    · exact h
    · exfalso
      have : x ∈ wcl s l w := by unfold wcl; rw [ite_eq_right (by rw [hb]; simp)]; exact hx
      have := hf x this (hnl x hxt)
      rw [hr x hxt] at this; simp at this
  have hnl0 : ∀ x, t.IsTrue x → x ≠ lit := fun x hx e => hun.1 (e ▸ hx)
  have hnl1 : ∀ x, t.IsTrue x → x ≠ NOT lit := fun x hx e => hun.2 (by
    rw [e] at hx; have := (hc.valCons (NOT lit)).1.mp hx; rwa [NOT_NOT] at this)
  intro w0 hw0 w1 hw1 l0 l1
  rcases side0 w0 hw0 with a | a <;> rcases side1 w1 hw1 with b | b
  · -- two antecedents: the gate clauses define the variable
    intro τ hn hr hRs
    have hr' : ∀ x, s.IsTrue x → τ x = true := fun x hx => hr x (Ft.tru x hx)
    rcases hG.dfn τ hn hr' with ⟨k, hk, hf⟩ | ⟨k, hk, hf⟩
    · have hlg := hfl hl0 (hG.wof0 k hk).2 τ hr hf hnl0
      rcases cGA _ (arr_get!_mem hk) w1 b hlg l1 τ hn hr hRs with ⟨x, hx, hne, hv⟩ | h
      · rw [hf x hx hne] at hv; simp at hv
      · exact Or.inr h
    · have hlg := hfl hl1 (hG.wof1 k hk).2 τ hr hf hnl1
      rcases cAG w0 a _ (arr_get!_mem hk) l0 hlg τ hn hr hRs with h | ⟨x, hx, hne, hv⟩
      · exact Or.inl h
      · rw [hf x hx hne] at hv; simp at hv
  · exact cAG w0 a w1 b l0 l1
  · exact cGA w0 a w1 b l0 l1
  · -- two gate clauses
    obtain ⟨i, hi, rfl⟩ := arr_index_of_mem a
    obtain ⟨k, hk, rfl⟩ := arr_index_of_mem b
    cases hrg : g.resolveGate
    · rcases hG.taut hrg i hi k hk with ht | hc0 | hc1
      · intro τ hn _ _; exact ht τ hn
      · have := hcnt0 g.g0[i]!
        have hin : g.g0[i]! ∈ a0.toList := List.count_pos_iff.mp (by omega)
        exact cAG _ hin _ b l0 l1
      · have := hcnt1 g.g1[k]!
        have hin : g.g1[k]! ∈ a1.toList := List.count_pos_iff.mp (by omega)
        exact cGA _ a _ hin l0 l1
    · exact C3 hrg i hi k hk l0 l1

theorem wlive_back {a b : Solver} {w : UInt32} (F : GFr a b) (h : wlive b w) : wlive a w := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (F.live _ h)

theorem resolveAll_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {lit : Lit}
    (hv : s.ValidLit lit) (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (h0 : ∀ j, s.marks.get! j = 0)
    {s2 : Solver} (F2 : GFr s2 s)
    (hl0 : ∀ w ∈ (s.watchesOf lit).data.toList, watchIsBinary w = false → s2.LiveRef (watchRef w))
    (hl1 : ∀ w ∈ (s.watchesOf (NOT lit)).data.toList, watchIsBinary w = false → s2.LiveRef (watchRef w))
    (gates : Bool) (g : Gates) (hG : gates = true → GateOK s lit g) (hE : gates = false → g.g0 = #[] ∧ g.g1 = #[])
    (limit : UInt64) :
    RAOut' Φ S P conn s lit (s.resolveAll lit gates g (s.getAntecedents lit g).1 (s.getAntecedents lit g).2 limit) := by
  have hvn : s.ValidLit (NOT lit) := by unfold ValidLit at hv ⊢; rw [IDX_NOT]; exact hv
  have hmsz : 2 * s.vars.toNat ≤ s.marks.size := by
    have := D.shd.marks.2; rw [show (dsh s).marks = zm s.marks from rfl, zm_size] at this; exact this
  obtain ⟨am0, am1⟩ := getAntecedents_mem s lit g
  have wa0 : ∀ k, k < (s.getAntecedents lit g).1.size → WOf s lit (s.getAntecedents lit g).1[k]! :=
    fun k hk => D.wof hv (am0 _ (arr_get!_mem hk))
  have wa1 : ∀ k, k < (s.getAntecedents lit g).2.size → WOf s (NOT lit) (s.getAntecedents lit g).2[k]! :=
    fun k hk => D.wof hvn (am1 _ (arr_get!_mem hk))
  have hcnt := getAntecedents_count s lit g
  -- converting the coverage of the indexed pairs
  have conv : ∀ {t : Solver} {Rs : List (List Lit)} {A0 A1 : Array UInt32}, GFr s t →
      (∀ k, k < A0.size → WOf s lit A0[k]!) → (∀ k, k < A1.size → WOf s (NOT lit) A1[k]!) →
      (∀ i, i < A0.size → ∀ k, k < A1.size → wlive t A0[i]! → wlive t A1[k]! →
        Cov2 t Rs lit (wcl s lit A0[i]!) (wcl s (NOT lit) A1[k]!)) →
      ∀ w0 ∈ A0.toList, ∀ w1 ∈ A1.toList, wlive t w0 → wlive t w1 →
        Cov2 t Rs lit (wcl t lit w0) (wcl t (NOT lit) w1) := by
    intro t Rs A0 A1 Ft hw0 hw1 hc w0 hm0 w1 hm1 hl0' hl1'
    obtain ⟨i, hi, rfl⟩ := arr_index_of_mem hm0
    obtain ⟨k, hk, rfl⟩ := arr_index_of_mem hm1
    rw [wcl_congr (hw0 i hi) Ft, wcl_congr (hw1 k hk) Ft]
    exact hc i hi k hk hl0' hl1'
  unfold resolveAll
  split
  · rename_i hg
    have hG' := hG hg
    have hunN : ¬ s.IsTrue (NOT lit) ∧ ¬ s.IsFalse (NOT lit) := by
      have hc := D.core
      refine ⟨fun h => hun.2 ?_, fun h => hun.1 ?_⟩
      · have := (hc.valCons (NOT lit)).1.mp h; rwa [NOT_NOT] at this
      · exact (hc.valCons lit).1.mpr h
    have ctx1 : GOCtx lit g.g0 (s.getAntecedents lit g).2 s := ⟨h0, hmsz, fun k hk => (hG'.wof0 k hk).1, wa1⟩
    have O1 := genOuter_spec (S := S) (P := P) (conn := conn) limit s.options.eliminateclslim ctx1 _ 0 s #[] [] 0 rfl
      (goInv_start D hun _ _)
    unfold generateResolventsWith
    generalize genOuter lit g.g0 (s.getAntecedents lit g).2 limit s.options.eliminateclslim 0 s #[] 0 = r1 at O1 ⊢
    obtain ⟨f1, s4, res1, rs1⟩ := r1
    cases f1
    · simp only [Bool.false_eq_true, ite_false]
      have hc4 := O1.cons rfl
      obtain ⟨Rs1, q1, q2, q3⟩ := O1.ok rfl
      simp only [List.nil_append] at q1 q2 q3
      dsimp only at hc4 q1 q2 q3
      have D4 := O1.di hc4
      have F4 : GFr s s4 := O1.fr
      have h04 : ∀ j, s4.marks.get! j = 0 := fun j => by rw [F4.marks]; exact h0 j
      have hmsz4 : 2 * s4.vars.toNat ≤ s4.marks.size := by rw [F4.marks, F4.vars]; exact hmsz
      have ctx2 : GOCtx (NOT lit) g.g1 (s.getAntecedents lit g).1 s4 :=
        ⟨h04, hmsz4, fun k hk => (hG'.wof1 k hk).1.congr F4, fun k hk => by rw [NOT_NOT]; exact (wa0 k hk).congr F4⟩
      have hun4 : ¬ s4.IsTrue (NOT lit) ∧ ¬ s4.IsFalse (NOT lit) := by
        have hc := D4.core
        refine ⟨fun h => O1.un.2 ?_, fun h => O1.un.1 ?_⟩
        · have := (hc.valCons (NOT lit)).1.mp h; rwa [NOT_NOT] at this
        · exact (hc.valCons lit).1.mpr h
      have inv2 : GOInv Φ S P conn (NOT lit) g.g1 (s.getAntecedents lit g).1 s4 0 s4 res1 Rs1 :=
        ⟨D4, GFr.refl s4, hun4, q1, fun R hR => (q2 R hR).toNot, fun i h => absurd h (by omega)⟩
      have O2 := genOuter_spec (S := S) (P := P) (conn := conn) limit s4.options.eliminateclslim ctx2 _ 0 s4 res1 Rs1 rs1 rfl inv2
      generalize genOuter (NOT lit) g.g1 (s.getAntecedents lit g).1 limit s4.options.eliminateclslim 0 s4 res1 rs1 = r2
        at O2 ⊢
      obtain ⟨f2, s5, res2, rs2⟩ := r2
      have F5 : GFr s4 s5 := O2.fr
      have hun5 : s5.inconsistent = false → ¬ s5.IsTrue lit ∧ ¬ s5.IsFalse lit := by
        intro hi
        have hc5 : s5.Core := (O2.di hi).core
        refine ⟨fun h => O2.un.2 ((hc5.valCons lit).1.mp h), fun h => O2.un.1 ?_⟩
        exact (hc5.valCons (NOT lit)).1.mpr (by rw [NOT_NOT]; exact h)
      have hws : ∀ (t : Solver), GFr s t → t.watchesOf lit = s.watchesOf lit ∧ t.watchesOf (NOT lit) = s.watchesOf (NOT lit) :=
        fun t Ft => ⟨by unfold watchesOf; rw [Ft.watches], by unfold watchesOf; rw [Ft.watches]⟩
      cases f2
      · simp only [Bool.false_eq_true, ite_false]
        have hc5 := O2.cons rfl
        obtain ⟨Rs2, r1, r2, r3⟩ := O2.ok rfl
        dsimp only at hc5 r1 r2 r3
        have D5 := O2.di hc5
        -- the final coverage, given the coverage of the resolution of the gate clauses
        have fin : ∀ (t : Solver) (Rs : List (List Lit)), GFr s5 t →
            (∀ R ∈ Rs1 ++ Rs2, R ∈ Rs) → (¬ t.IsTrue lit ∧ ¬ t.IsFalse lit) → t.Core →
            (g.resolveGate = true → ∀ i, i < g.g0.size → ∀ k, k < g.g1.size → wlive t g.g0[i]! → wlive t g.g1[k]! →
              Cov2 t Rs lit (wcl s lit g.g0[i]!) (wcl s (NOT lit) g.g1[k]!)) →
            ∀ w0 ∈ (t.watchesOf lit).data.toList, ∀ w1 ∈ (t.watchesOf (NOT lit)).data.toList, wlive t w0 → wlive t w1 →
              Cov2 t Rs lit (wcl t lit w0) (wcl t (NOT lit) w1) := by
          intro t Rs Ft hRs hunt hct C3 w0 hw0 w1 hw1 l0 l1
          have Fst : GFr s t := F4.trans (F5.trans Ft)
          rw [(hws t Fst).1] at hw0; rw [(hws t Fst).2] at hw1
          rw [wcl_congr (D.wof hv hw0) Fst, wcl_congr (D.wof hvn hw1) Fst]
          refine gate_cover hG' F2 Fst hct hunt hl0 hl1 (fun x => (hcnt x).1) (fun x => (hcnt x).2) ?_ ?_ C3
            w0 hw0 w1 hw1 l0 l1
          · intro i hi k hk la lb
            exact (q3 i hi k hk (wlive_back (F5.trans Ft) la) (wlive_back (F5.trans Ft) lb)).mono
              (fun x hx => (F5.trans Ft).tru x hx) (fun R hR => hRs R (List.mem_append_left _ hR))
          · intro i hi k hk la lb
            have c := r3 i hi k hk (wlive_back Ft la) (wlive_back Ft lb)
            rw [wcl_congr (hG'.wof1 i hi).1 F4] at c
            rw [show wcl s4 (NOT (NOT lit)) (s.getAntecedents lit g).1[k]! = wcl s lit (s.getAntecedents lit g).1[k]! by
              rw [NOT_NOT]; exact wcl_congr (wa0 k hk) F4] at c
            exact (Cov2.symm c).mono (fun x hx => Ft.tru x hx) hRs
        have F5' : GFr s s5 := F4.trans F5
        split
        · rename_i hrg
          have h05 : ∀ j, s5.marks.get! j = 0 := fun j => by rw [F5'.marks]; exact h0 j
          have hmsz5 : 2 * s5.vars.toNat ≤ s5.marks.size := by rw [F5'.marks, F5'.vars]; exact hmsz
          have ctx3 : GOCtx lit g.g0 g.g1 s5 :=
            ⟨h05, hmsz5, fun k hk => (hG'.wof0 k hk).1.congr F5', fun k hk => (hG'.wof1 k hk).1.congr F5'⟩
          have inv3 : GOInv Φ S P conn lit g.g0 g.g1 s5 0 s5 res2 (Rs1 ++ Rs2) :=
            ⟨D5, GFr.refl s5, hun5 hc5, r1, fun R hR => (r2 R hR).not, fun i h => absurd h (by omega)⟩
          have O3 := genOuter_spec (S := S) (P := P) (conn := conn) limit s5.options.eliminateclslim ctx3 _ 0 s5 res2
            (Rs1 ++ Rs2) rs2 rfl inv3
          generalize genOuter lit g.g0 g.g1 limit s5.options.eliminateclslim 0 s5 res2 rs2 = r3 at O3 ⊢
          obtain ⟨f3, s6, res3, rs3⟩ := r3
          refine ⟨O3.incons, O3.di, F5'.trans O3.fr, fun _ => O3.un, fun hf => ⟨O3.cons hf, ?_⟩⟩
          obtain ⟨Rs3, t1, t2, t3⟩ := O3.ok hf
          refine ⟨Rs1 ++ Rs2 ++ Rs3, t1, t2, fin s6 _ O3.fr (fun R hR => List.mem_append_left _ hR) O3.un
            (O3.di (O3.cons hf)).core (fun _ i hi k hk la lb => ?_)⟩
          have c := t3 i hi k hk la lb
          rw [wcl_congr (hG'.wof0 i hi).1 F5', wcl_congr (hG'.wof1 k hk).1 F5'] at c
          exact c
        · rename_i hrg
          refine ⟨fun h => by rw [hc5] at h; simp at h, fun _ => D5, F5', hun5, fun _ => ⟨hc5, Rs1 ++ Rs2, r1,
            fun R hR => (r2 R hR).not, ?_⟩⟩
          exact fin s5 _ (GFr.refl s5) (fun R h => h) (hun5 hc5) D5.core (fun h => absurd h (by simpa using hrg))
      · simp only [ite_true]
        exact ⟨O2.incons, O2.di, F4.trans F5, hun5, fun h => absurd h (by simp)⟩
    · simp only [ite_true]
      exact ⟨O1.incons, O1.di, O1.fr, fun _ => O1.un, fun h => absurd h (by simp)⟩
  · rename_i hg
    have hg' : gates = false := by simpa using hg
    obtain ⟨he0, he1⟩ := hE hg'
    have ctx : GOCtx lit (s.getAntecedents lit g).1 (s.getAntecedents lit g).2 s := ⟨h0, hmsz, wa0, wa1⟩
    have O := genOuter_spec (S := S) (P := P) (conn := conn) limit s.options.eliminateclslim ctx _ 0 s #[] [] 0 rfl
      (goInv_start D hun _ _)
    unfold generateResolventsWith
    generalize genOuter lit (s.getAntecedents lit g).1 (s.getAntecedents lit g).2 limit s.options.eliminateclslim 0 s #[] 0 = r
      at O ⊢
    refine ⟨O.incons, O.di, O.fr, fun _ => O.un, fun hf => ⟨O.cons hf, ?_⟩⟩
    obtain ⟨Rs, h1, h2, h3⟩ := O.ok hf
    simp only [List.nil_append] at h1 h2 h3
    refine ⟨Rs, h1, h2, fun w0 hw0 w1 hw1 hl0' hl1' => ?_⟩
    have hws0 : r.2.1.watchesOf lit = s.watchesOf lit := by unfold watchesOf; rw [O.fr.watches]
    have hws1 : r.2.1.watchesOf (NOT lit) = s.watchesOf (NOT lit) := by unfold watchesOf; rw [O.fr.watches]
    rw [hws0] at hw0; rw [hws1] at hw1
    have c0 := (hcnt w0).1
    have c1 := (hcnt w1).2
    rw [he0] at c0; rw [he1] at c1
    simp only [List.count_nil, Nat.add_zero] at c0 c1
    have m0 : w0 ∈ (s.getAntecedents lit g).1.toList :=
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hw0) c0)
    have m1 : w1 ∈ (s.getAntecedents lit g).2.toList :=
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hw1) c1)
    exact conv O.fr wa0 wa1 (fun i hi k hk a b => h3 i hi k hk a b) w0 m0 w1 m1 hl0' hl1'


/-! ### `kissat_generate_resolvents` -/

theorem GFr.nvv {s0 s : Solver} (h : GFr s0 s) (hv30 : s0.vars.toNat < 2 ^ 30) (v : Nat) (hv : v < s0.vars.toNat) :
    nvF s.flags s.asg v = nvF s0.flags s0.asg v := by
  have hsz : v < UInt32.size := by unfold UInt32.size; omega
  have hl : s0.ValidLit (LIT (UInt32.ofNat v)) := by
    unfold ValidLit; rw [IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by omega)]; omega),
      UInt32.toNat_ofNat_of_lt' (by omega)]; exact hv
  have := h.nv _ hl
  rwa [IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by omega)]; omega), UInt32.toNat_ofNat_of_lt' (by omega)] at this

theorem OF.nvv {s0 s : Solver} (h : OF s0 s) (v : Nat) : nvF s.flags s.asg v = nvF s0.flags s0.asg v := by
  unfold nvF; rw [h.act]; unfold asgF; rw [h.asg]

/-- The outcome of `kissat_generate_resolvents`. -/
structure GROut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (s0 : Solver) (idx : UInt32)
    (r : Option (Lit × Array Lit) × Solver) : Prop where
  incons : r.2.inconsistent = true → ¬ ∃ β, Φ β
  di : r.2.inconsistent = false → DI Φ S P conn r.2
  clean : ∀ j, r.2.marks.get! j = 0
  vars : r.2.vars = s0.vars
  nv : ∀ v, v < s0.vars.toNat → nvF r.2.flags r.2.asg v = nvF s0.flags s0.asg v
  oor : s0.outOfResources = true → r.2.outOfResources = true
  opts : r.2.options = s0.options
  ok : ∀ L res, r.1 = some (L, res) → r.2.inconsistent = false ∧ (L = LIT idx ∨ L = NOT (LIT idx)) ∧
    ¬ r.2.IsTrue L ∧ ¬ r.2.IsFalse L ∧ ∃ Rs, ResList res Rs ∧ (∀ R ∈ Rs, ResV Φ r.2 L R) ∧
    ∀ w0 ∈ (r.2.watchesOf L).data.toList, ∀ w1 ∈ (r.2.watchesOf (NOT L)).data.toList, wlive r.2 w0 → wlive r.2 w1 →
      Cov2 r.2 Rs L (wcl r.2 L w0) (wcl r.2 (NOT L) w1)

/-- The facts of a counted literal: without `UINT_MAX` its watch list has no garbage clause and as
  many watches as the count. -/
def CntOK (t : Solver) (x : Lit) (c : UInt32) : Prop :=
  c ≠ UINT_MAX → (∀ w ∈ (t.watchesOf x).data.toList, watchIsBinary w = false → t.arena.garbage (watchRef w) = false) ∧
    c.toNat = (t.watchesOf x).size

theorem generateResolvents_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {idx : UInt32}
    (hidx : idx.toNat < s.vars.toNat) (hun : ¬ s.IsTrue (LIT idx) ∧ ¬ s.IsFalse (LIT idx))
    (h0 : ∀ j, s.marks.get! j = 0) (hocc : s.options.eliminateocclim < 2 ^ 31)
    (hact : actF s.flags idx.toNat = true) :
    GROut Φ S P conn s idx (s.generateResolventsG idx) := by
  have hv30 : s.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have hv : s.ValidLit (LIT idx) := by unfold ValidLit; rw [IDX_LIT_toNat idx (by omega)]; exact hidx
  have hvn : s.ValidLit (NOT (LIT idx)) := by unfold ValidLit at hv ⊢; rw [IDX_NOT]; exact hv
  obtain ⟨D1, O1⟩ := occurrencesLiteral_spec D hv false
  obtain ⟨Q1, Q2⟩ := occurrencesLiteral_facts D hv false
  unfold generateResolventsG
  dsimp only
  generalize s.occurrencesLiteral (LIT idx) false = r1 at D1 O1 Q1 Q2 ⊢
  obtain ⟨c1, u1, s1⟩ := r1
  dsimp only at D1 O1 Q1 Q2
  have hvn1 : s1.ValidLit (NOT (LIT idx)) := by unfold ValidLit at hvn ⊢; rw [O1.vars]; exact hvn
  obtain ⟨D2, O2⟩ := occurrencesLiteral_spec D1 hvn1 u1
  obtain ⟨Q3, Q4⟩ := occurrencesLiteral_facts D1 hvn1 u1
  generalize s1.occurrencesLiteral (NOT (LIT idx)) u1 = r2 at D2 O2 Q3 Q4 ⊢
  obtain ⟨c2, u2, s2⟩ := r2
  dsimp only at D2 O2 Q3 Q4 ⊢
  have F02 : OF s s2 := O1.trans O2
  -- the list of `LIT idx` is not changed by the second count
  have hl2 : s2.watchesOf (LIT idx) = s1.watchesOf (LIT idx) := by
    apply Q4 (LIT idx) (fun e => NOT_ne' _ e.symm)
    rintro ⟨w, hw, hb, he⟩
    exact D1.btaut _ _ ⟨w, hw, hb, he⟩ (by rw [NOT_NOT])
  have C1 : CntOK s2 (LIT idx) c1 := fun h => by
    obtain ⟨a, b⟩ := Q1 h
    rw [hl2, O2.arena]; exact ⟨a, b⟩
  have C2 : CntOK s2 (NOT (LIT idx)) c2 := Q3
  have hT : ∀ x, s2.IsTrue x ↔ s.IsTrue x := fun x => by unfold IsTrue; rw [F02.asg]
  have hF : ∀ x, s2.IsFalse x ↔ s.IsFalse x := fun x => by unfold IsFalse; rw [F02.asg]
  have hun2 : ¬ s2.IsTrue (LIT idx) ∧ ¬ s2.IsFalse (LIT idx) :=
    ⟨fun h => hun.1 ((hT _).mp h), fun h => hun.2 ((hF _).mp h)⟩
  have hunn2 : ¬ s2.IsTrue (NOT (LIT idx)) ∧ ¬ s2.IsFalse (NOT (LIT idx)) := by
    have hc := D2.core
    refine ⟨fun h => hun2.2 ?_, fun h => hun2.1 ?_⟩
    · have := (hc.valCons (NOT (LIT idx))).1.mp h; rwa [NOT_NOT] at this
    · exact (hc.valCons (LIT idx)).1.mpr h
  have h02 : ∀ j, s2.marks.get! j = 0 := fun j => by rw [F02.marks]; exact h0 j
  -- the swap
  obtain ⟨L, pc, nc, hsw, hL, CL, CN, hunL⟩ : ∃ L pc nc,
      (if c1 > c2 then (NOT (LIT idx), c2, c1) else (LIT idx, c1, c2)) = (L, pc, nc) ∧
      (L = LIT idx ∨ L = NOT (LIT idx)) ∧ CntOK s2 L pc ∧ CntOK s2 (NOT L) nc ∧ (¬ s2.IsTrue L ∧ ¬ s2.IsFalse L) := by
    split
    · exact ⟨_, _, _, rfl, Or.inr rfl, C2, by rw [NOT_NOT]; exact C1, hunn2⟩
    · exact ⟨_, _, _, rfl, Or.inl rfl, C1, C2, hun2⟩
  rw [hsw]
  dsimp only
  have hvL : s2.ValidLit L := by
    rcases hL with rfl | rfl
    · unfold ValidLit at hv ⊢; rw [F02.vars]; exact hv
    · unfold ValidLit at hvn ⊢; rw [F02.vars]; exact hvn
  have hgr : ∀ t : Solver, t.vars = s2.vars → (∀ j, t.marks.get! j = 0) → t.vars = s.vars := fun t h _ => h.trans F02.vars
  split
  · exact ⟨fun h => by rw [D2.incons] at h; simp at h, fun _ => D2, h02, F02.vars, fun v _ => F02.nvv v, F02.oor, F02.opts,
      fun _ _ h => absurd h (by simp)⟩
  rename_i hlim
  split
  · -- a pure literal
    rename_i hp
    have hp' : pc = 0 := by simpa using hp
    obtain ⟨-, hsz⟩ := CL (by rw [hp']; decide)
    rw [hp'] at hsz
    have hnil : (s2.watchesOf L).data.toList = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [Array.length_toList]; exact hsz.symm
    refine ⟨fun h => by rw [D2.incons] at h; simp at h, fun _ => D2, h02, F02.vars, fun v _ => F02.nvv v, F02.oor, F02.opts,
      fun L' res h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨D2.incons, hL, hunL.1, hunL.2, [], by unfold ResList; rfl, fun R h => absurd h (by simp),
      fun w0 hw0 => by rw [hnil] at hw0; simp at hw0⟩
  rename_i hp
  have hp' : pc ≠ 0 := by simpa using hp
  -- both counts are below the occurrence limit
  have hocc2 : s2.options.eliminateocclim < 2 ^ 31 := by rw [F02.opts]; exact hocc
  have hle : pc.toNat + nc.toNat ≤ s2.options.eliminateocclim := by
    have h1 := pc.toNat_lt; have h2 := nc.toNat_lt
    have hlim' : ¬ (UInt64.ofNat s2.options.eliminateocclim < pc.toUInt64 + nc.toUInt64) := by
      intro h; apply hlim; simp [hp', h]
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), Nat.mod_eq_of_lt (by omega)] at hlim'
    omega
  have hum : ∀ c : UInt32, c.toNat < 2 ^ 31 → c ≠ UINT_MAX := fun c hc e => by
    rw [e] at hc; exact absurd hc (by decide)
  obtain ⟨gL, -⟩ := CL (hum pc (by omega))
  obtain ⟨gN, -⟩ := CN (hum nc (by omega))
  have hvNL : s2.ValidLit (NOT L) := by unfold ValidLit at hvL ⊢; rw [IDX_NOT]; exact hvL
  have hliv : ∀ l, s2.ValidLit l → (∀ w ∈ (s2.watchesOf l).data.toList, watchIsBinary w = false →
      s2.arena.garbage (watchRef w) = false) →
      ∀ w ∈ (s2.watchesOf l).data.toList, watchIsBinary w = false → s2.LiveRef (watchRef w) :=
    fun l hl hg w hw hb => ⟨(D2.occ l (validLit_lt hl) w hw hb).1, hg w hw hb⟩
  -- the gates
  have hIL : IDX L = idx := by
    rcases hL with rfl | rfl
    · exact IDX_LIT' idx (by omega)
    · rw [IDX_NOT]; exact IDX_LIT' idx (by omega)
  have hnvL : nvF s2.flags s2.asg (IDX L).toNat = false := by
    rw [F02.nvv, hIL]; unfold nvF; rw [hact]; rfl
  have FG := findGates_spec D2 hvL hunL h02 hnvL (hliv L hvL gL) (hliv _ hvNL gN)
  generalize s2.findGatesG L = r at FG ⊢
  obtain ⟨gates, g, s3⟩ := r
  obtain ⟨G1, G2, G4, G5⟩ := FG
  dsimp only at G1 G2 G4 G5 ⊢
  have h03 : ∀ j, s3.marks.get! j = 0 := fun j => by rw [G2.marks]; exact h02 j
  split
  · exact ⟨fun h => by rw [G1.incons] at h; simp at h, fun _ => G1, h03, G2.vars.trans F02.vars,
      fun v hv => (G2.nvv (by rw [F02.vars]; exact hv30) v (by rw [F02.vars]; exact hv)).trans (F02.nvv v),
      fun h => G2.oor.trans (F02.oor h), G2.opts.trans F02.opts, fun _ _ h => absurd h (by simp)⟩
  rename_i hval
  have hunL3 : ¬ s3.IsTrue L ∧ ¬ s3.IsFalse L :=
    (value_zero G1.core L).mp (by simpa using hval)
  have hvL3 : s3.ValidLit L := by unfold ValidLit at hvL ⊢; rw [G2.vars]; exact hvL
  have hw3 : ∀ l, s3.watchesOf l = s2.watchesOf l := fun l => by unfold watchesOf; rw [G2.watches]
  have RA := resolveAll_spec G1 hvL3 hunL3 h03 G2
    (fun w hw hb => by rw [hw3] at hw; exact hliv L hvL gL w hw hb)
    (fun w hw hb => by rw [hw3] at hw; exact hliv _ hvNL gN w hw hb) gates g G4 G5
    (pc.toUInt64 + nc.toUInt64 + UInt64.ofNat s2.bounds.eliminateAdditionalClauses.toNat)
  generalize s3.resolveAll L gates g (s3.getAntecedents L g).1 (s3.getAntecedents L g).2
    (pc.toUInt64 + nc.toUInt64 + UInt64.ofNat s2.bounds.eliminateAdditionalClauses.toNat) = r at RA ⊢
  obtain ⟨failed, s4, res, rs⟩ := r
  obtain ⟨R1, R2, R3, R4, R5⟩ := RA
  dsimp only at R1 R2 R3 R4 R5 ⊢
  have hv4 : s4.vars = s.vars := R3.vars.trans (G2.vars.trans F02.vars)
  have h04 : ∀ j, s4.marks.get! j = 0 := fun j => by rw [R3.marks]; exact h03 j
  have hnv4 : ∀ v, v < s.vars.toNat → nvF s4.flags s4.asg v = nvF s.flags s.asg v := fun v hv =>
    (R3.nvv (by rw [G2.vars, F02.vars]; exact hv30) v (by rw [G2.vars, F02.vars]; exact hv)).trans
      ((G2.nvv (by rw [F02.vars]; exact hv30) v (by rw [F02.vars]; exact hv)).trans (F02.nvv v))
  cases failed
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨hc4, Rs, k1, k2, k3⟩ := R5 rfl
    refine ⟨fun h => by rw [hc4] at h; simp at h, R2, h04, hv4, hnv4, fun h => R3.oor.trans (G2.oor.trans (F02.oor h)),
      R3.opts.trans (G2.opts.trans F02.opts), fun L' res' h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc4, hL, (R4 hc4).1, (R4 hc4).2, Rs, k1, k2, k3⟩
  · simp only [ite_true]
    have hsc : SchedOnly (if u2 then s4.updateVariableScore idx else s4) s4 := by
      split
      · exact updateVariableScore_sched s4 idx
      · exact SchedOnly.refl s4
    obtain ⟨hp, hpe⟩ := hsc
    rw [hpe]
    exact ⟨R1, fun h => (R2 h).schedule hp, h04, hv4, hnv4, fun h => R3.oor.trans (G2.oor.trans (F02.oor h)),
      R3.opts.trans (G2.opts.trans F02.opts), fun _ _ h => absurd h (by simp)⟩

/-! ### The certificate of `kissat_find_definition` -/

theorem udiv2_eq_IDX (a : UInt32) : a / 2 = IDX a := by
  apply UInt32.toNat_inj.mp; rw [UInt32.toNat_div, IDX_toNat]; rfl

/-- The clauses exported for the watches of `l` meet kitten's preconditions (Kissat's literals are
  below `2^31`, and the clauses have no duplicated variable). -/
theorem DI.expOK {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (D : DI Φ S P conn t) {l : Lit}
    (hlv : ∀ w ∈ (t.watchesOf l).data.toList, watchIsBinary w = false → t.LiveRef (watchRef w)) :
    ∀ w ∈ (t.watchesOf l).data.toList, ExpOK (t.defLits w) (defExcept l w) := by
  intro w hw
  have hv30 : t.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  unfold ExpOK defLits defExcept
  by_cases hb : watchIsBinary w = true
  · rw [ite_eq_left hb, ite_eq_left hb]
    obtain ⟨-, -, hv, -⟩ := D.dbin ⟨w, hw, hb, rfl⟩
    have h1 := validLit_lt hv
    refine ⟨fun i hi j hj hij _ _ => absurd (show i = j by simp at hi hj; omega) hij, fun i hi _ => ?_, ⟨0, by simp, ?_⟩⟩
    · simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hi
      subst hi
      unfold Kitten.ExtLitOK
      simp only [List.getElem!_toArray, List.getElem!_cons_zero]
      omega
    · simp only [List.getElem!_toArray, List.getElem!_cons_zero, ne_eq]
      intro e; rw [e] at h1; simp [INVALID_LIT] at h1; omega
  · rw [ite_eq_right hb, ite_eq_right hb]
    have hL := hlv w hw (by simpa using hb)
    obtain ⟨h3, hnd, hval⟩ := D.live _ hL
    have hnt := D.taut _ hL
    have e : (t.arena.lits (watchRef w)).toList = t.clauseL (watchRef w) := by
      rw [lits_toList, clauseL_eq_litsL]
    have hsz : (t.arena.lits (watchRef w)).size = (t.arena.size (watchRef w)).toNat := by
      rw [← Array.length_toList, e]; unfold clauseL; simp
    have gi : ∀ i (hi : i < (t.arena.lits (watchRef w)).size),
        (t.arena.lits (watchRef w))[i]! = (t.arena.lits (watchRef w)).toList[i]'(by simpa using hi) := by
      intro i hi; rw [getElem!_pos _ i hi]; simp
    have gm : ∀ i (hi : i < (t.arena.lits (watchRef w)).size),
        (t.arena.lits (watchRef w))[i]! ∈ t.clauseL (watchRef w) := by
      intro i hi; rw [gi i hi, ← e]; exact List.getElem_mem _
    have hnd' : (t.arena.lits (watchRef w)).toList.Nodup := by rw [e]; exact hnd
    have gne : ∀ i j (hi : i < (t.arena.lits (watchRef w)).size) (hj : j < (t.arena.lits (watchRef w)).size), i ≠ j →
        (t.arena.lits (watchRef w))[i]! ≠ (t.arena.lits (watchRef w))[j]! := by
      intro i j hi hj hij heq
      rw [gi i hi, gi j hj] at heq
      exact hij (hnd'.eq_of_getElem_eq _ _ heq)
    refine ⟨fun i hi j hj hij _ _ => ?_, fun i hi _ => ?_, ?_⟩
    · rw [udiv2_eq_IDX, udiv2_eq_IDX]
      intro hI
      rcases (IDX_eq_iff _ _).mp hI with h | h
      · exact gne i j hi hj hij h
      · have := hnt _ (gm j hj)
        apply this; rw [← h]; exact gm i hi
    · have := validLit_lt (hval _ (gm i hi))
      unfold Kitten.ExtLitOK; omega
    · have h0 : 0 < (t.arena.lits (watchRef w)).size := by omega
      have h1 : 1 < (t.arena.lits (watchRef w)).size := by omega
      by_cases e0 : (t.arena.lits (watchRef w))[0]! = l
      · exact ⟨1, h1, fun e1 => gne 0 1 h0 h1 (by omega) (e0.trans e1.symm)⟩
      · exact ⟨0, h0, e0⟩

theorem defLits_eq {s t : Solver} (F : GFr s t) {w : UInt32}
    (hr : watchIsBinary w = false → watchRef w ∈ s.refsL) : t.defLits w = s.defLits w := by
  unfold defLits
  by_cases hb : watchIsBinary w = true
  · rw [ite_eq_left hb, ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_right hb]
    apply Array.toList_inj.mp
    rw [lits_toList, lits_toList, ← clauseL_eq_litsL, ← clauseL_eq_litsL]
    exact F.cls _ (hr (by simpa using hb))

/-- The certificate of `kissat_find_definition` carries over the other gate kinds. -/
theorem defPre_gfr {s t : Solver} (F : GFr s t) {lit : Lit}
    (hr0 : ∀ w ∈ (s.watchesOf lit).data.toList, watchIsBinary w = false → watchRef w ∈ s.refsL)
    (hr1 : ∀ w ∈ (s.watchesOf (NOT lit)).data.toList, watchIsBinary w = false → watchRef w ∈ s.refsL)
    (h : DefPre s lit) : DefPre t lit := by
  have hwo : ∀ l, t.watchesOf l = s.watchesOf l := fun l => by unfold watchesOf; rw [F.watches]
  refine ⟨fun w hw => ?_, fun w hw => ?_, by rw [hwo, hwo]; exact h.2.2⟩
  · rw [hwo] at hw; rw [defLits_eq F (hr0 w hw)]; exact h.1 w hw
  · rw [hwo] at hw; rw [defLits_eq F (hr1 w hw)]; exact h.2.1 w hw

/-- The certificate of `kissat_generate_resolvents`. -/
theorem grCert_of {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {idx : UInt32}
    (hidx : idx.toNat < s.vars.toNat) (hun : ¬ s.IsTrue (LIT idx) ∧ ¬ s.IsFalse (LIT idx))
    (h0 : ∀ j, s.marks.get! j = 0) (hocc : s.options.eliminateocclim < 2 ^ 31) : GRCert s idx := by
  intro c1 u1 s1 e1 c2 u2 s2 e2 L pc nc hsw hp hlim
  have hv30 : s.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have hv : s.ValidLit (LIT idx) := by unfold ValidLit; rw [IDX_LIT_toNat idx (by omega)]; exact hidx
  have hvn : s.ValidLit (NOT (LIT idx)) := by unfold ValidLit at hv ⊢; rw [IDX_NOT]; exact hv
  obtain ⟨D1, O1⟩ := occurrencesLiteral_spec D hv false
  obtain ⟨Q1, Q2⟩ := occurrencesLiteral_facts D hv false
  rw [e1] at D1 O1 Q1 Q2
  dsimp only at D1 O1 Q1 Q2
  have hvn1 : s1.ValidLit (NOT (LIT idx)) := by unfold ValidLit at hvn ⊢; rw [O1.vars]; exact hvn
  obtain ⟨D2, O2⟩ := occurrencesLiteral_spec D1 hvn1 u1
  obtain ⟨Q3, Q4⟩ := occurrencesLiteral_facts D1 hvn1 u1
  rw [e2] at D2 O2 Q3 Q4
  dsimp only at D2 O2 Q3 Q4
  have F02 : OF s s2 := O1.trans O2
  have hl2 : s2.watchesOf (LIT idx) = s1.watchesOf (LIT idx) := by
    apply Q4 (LIT idx) (fun e => NOT_ne' _ e.symm)
    rintro ⟨w, hw, hb, he⟩
    exact D1.btaut _ _ ⟨w, hw, hb, he⟩ (by rw [NOT_NOT])
  have C1 : CntOK s2 (LIT idx) c1 := fun h => by
    obtain ⟨a, b⟩ := Q1 h
    rw [hl2, O2.arena]; exact ⟨a, b⟩
  have C2 : CntOK s2 (NOT (LIT idx)) c2 := Q3
  have hT : ∀ x, s2.IsTrue x ↔ s.IsTrue x := fun x => by unfold IsTrue; rw [F02.asg]
  have hF : ∀ x, s2.IsFalse x ↔ s.IsFalse x := fun x => by unfold IsFalse; rw [F02.asg]
  have hun2 : ¬ s2.IsTrue (LIT idx) ∧ ¬ s2.IsFalse (LIT idx) :=
    ⟨fun h => hun.1 ((hT _).mp h), fun h => hun.2 ((hF _).mp h)⟩
  have hunn2 : ¬ s2.IsTrue (NOT (LIT idx)) ∧ ¬ s2.IsFalse (NOT (LIT idx)) := by
    have hc := D2.core
    refine ⟨fun h => hun2.2 ?_, fun h => hun2.1 ?_⟩
    · have := (hc.valCons (NOT (LIT idx))).1.mp h; rwa [NOT_NOT] at this
    · exact (hc.valCons (LIT idx)).1.mpr h
  have h02 : ∀ j, s2.marks.get! j = 0 := fun j => by rw [F02.marks]; exact h0 j
  obtain ⟨hL, CL, CN, hunL⟩ : (L = LIT idx ∨ L = NOT (LIT idx)) ∧ CntOK s2 L pc ∧ CntOK s2 (NOT L) nc ∧
      (¬ s2.IsTrue L ∧ ¬ s2.IsFalse L) := by
    split at hsw
    · simp only [Prod.mk.injEq] at hsw
      obtain ⟨rfl, rfl, rfl⟩ := hsw
      exact ⟨Or.inr rfl, C2, by rw [NOT_NOT]; exact C1, hunn2⟩
    · simp only [Prod.mk.injEq] at hsw
      obtain ⟨rfl, rfl, rfl⟩ := hsw
      exact ⟨Or.inl rfl, C1, C2, hun2⟩
  have hvL : s2.ValidLit L := by
    rcases hL with rfl | rfl
    · unfold ValidLit at hv ⊢; rw [F02.vars]; exact hv
    · unfold ValidLit at hvn ⊢; rw [F02.vars]; exact hvn
  have hvNL : s2.ValidLit (NOT L) := by unfold ValidLit at hvL ⊢; rw [IDX_NOT]; exact hvL
  have hocc2 : s2.options.eliminateocclim < 2 ^ 31 := by rw [F02.opts]; exact hocc
  have hle : pc.toNat + nc.toNat ≤ s2.options.eliminateocclim := by
    have h1 := pc.toNat_lt; have h2 := nc.toNat_lt
    have hlim' : ¬ (UInt64.ofNat s2.options.eliminateocclim < pc.toUInt64 + nc.toUInt64) := hlim
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), Nat.mod_eq_of_lt (by omega)] at hlim'
    omega
  have hum : ∀ c : UInt32, c.toNat < 2 ^ 31 → c ≠ UINT_MAX := fun c hc e => by
    rw [e] at hc; exact absurd hc (by decide)
  obtain ⟨gL, sL⟩ := CL (hum pc (by omega))
  obtain ⟨gN, sN⟩ := CN (hum nc (by omega))
  have hliv : ∀ l, s2.ValidLit l → (∀ w ∈ (s2.watchesOf l).data.toList, watchIsBinary w = false →
      s2.arena.garbage (watchRef w) = false) →
      ∀ w ∈ (s2.watchesOf l).data.toList, watchIsBinary w = false → s2.LiveRef (watchRef w) :=
    fun l hl hg w hw hb => ⟨(D2.occ l (validLit_lt hl) w hw hb).1, hg w hw hb⟩
  have hpre : DefPre s2 L := ⟨D2.expOK (hliv L hvL gL), D2.expOK (hliv _ hvNL gN), by omega⟩
  intro g t heq
  have C := (findGatesChain_spec D2 hvL hunL h02).1
  rw [heq] at C
  exact defPre_gfr C.fr (fun w hw hb => (hliv L hvL gL w hw hb).1) (fun w hw hb => (hliv _ hvNL gN w hw hb).1) hpre


end Resolve

end Solver
end LeanKissat
