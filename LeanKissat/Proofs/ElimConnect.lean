import LeanKissat.Proofs.ElimFlush

/-!
# Connecting and disconnecting the large clauses in dense mode

`kissat_flush_large_connected` removes all occurrences, `kissat_connect_irredundant_large_clauses`
connects every live irredundant clause (removing the satisfied ones), which needs the
`last_irredundant` invariant `LIOK`: the loop stops after the last irredundant clause.
-/

namespace LeanKissat
namespace Solver

/-! ### Connecting a clause -/

section Connect
variable {Φ : (Nat → Bool) → Prop}

theorem binOnly_push_large (v : WVec) {w : UInt32} (hw : watchIsBinary w = false) : binOnly (v.push w) = binOnly v := by
  unfold binOnly WVec.push
  congr 1
  apply Array.ext'
  simp [hw]

/-- The facts on `connectClause` while connecting the first `k` literals. -/
def CC (s : Solver) (ref : Ref) (k : Nat) (t : Solver) : Prop :=
  t = { s with watches := t.watches } ∧ t.watches.size = s.watches.size ∧
  t.watches.map binOnly = s.watches.map binOnly ∧
  ∀ (l : Lit) w, w ∈ (t.watchesOf l).data.toList ↔
    w ∈ (s.watchesOf l).data.toList ∨ (w = largeWatch ref ∧ ∃ i < k, s.arena.lit ref i = l)

theorem connectClause_spec (s : Solver) (ref : Ref)
    (hv : ∀ i < (s.arena.size ref).toNat, (s.arena.lit ref i).toNat < s.watches.size) :
    CC s ref (s.arena.size ref).toNat (s.connectClause ref) := by
  unfold connectClause
  dsimp only [Id.run]
  apply forIn_range_all (CC s ref) _ _ ?_ _ ⟨rfl, rfl, rfl, fun l w => by simp⟩
  intro j t hj ⟨h1, h2, h3, h4⟩
  refine ⟨_, rfl, ?_⟩
  have ha : t.arena = s.arena := by rw [h1]
  have hlt : (s.arena.lit ref j).toNat < t.watches.size := by rw [h2]; exact hv j hj
  rw [ha]
  have hmod := modifyWatches_watchesOf t (s.arena.lit ref j) (·.push (largeWatch ref)) hlt
  refine ⟨?_, ?_, ?_, fun l w => ?_⟩
  · rw [h1]; rfl
  · show (t.modifyWatches _ _).watches.size = _
    rw [modifyWatches_size, h2]
  · show (t.modifyWatches _ (·.push (largeWatch ref))).watches.map binOnly = _
    unfold modifyWatches
    dsimp only
    rw [map_binOnly_modify _ _ _ (fun v _ _ => binOnly_push_large v (largeWatch_not_binary ref)), h3]
  · show w ∈ ((t.modifyWatches _ _).watchesOf l).data.toList ↔ _
    rw [hmod l]
    split
    · rename_i e
      subst e
      show w ∈ ((t.watchesOf (s.arena.lit ref j)).data.push (largeWatch ref)).toList ↔ _
      rw [Array.toList_push, List.mem_append, h4]
      simp only [List.mem_singleton]
      constructor
      · rintro ((a | ⟨a, i, hi, hie⟩) | a)
        · exact Or.inl a
        · exact Or.inr ⟨a, i, by omega, hie⟩
        · exact Or.inr ⟨a, j, by omega, rfl⟩
      · rintro (a | ⟨a, i, hi, hie⟩)
        · exact Or.inl (Or.inl a)
        · by_cases e : i = j
          · exact Or.inr a
          · exact Or.inl (Or.inr ⟨a, i, by omega, hie⟩)
    · rename_i e
      rw [h4]
      constructor
      · rintro (a | ⟨a, i, hi, hie⟩)
        · exact Or.inl a
        · exact Or.inr ⟨a, i, by omega, hie⟩
      · rintro (a | ⟨a, i, hi, hie⟩)
        · exact Or.inl a
        · by_cases e' : i = j
          · subst e'; exact absurd hie.symm e
          · exact Or.inr ⟨a, i, by omega, hie⟩

theorem DI.watchesSize {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) :
    2 * t.vars.toNat ≤ t.watches.size := by
  have := h.shd.inv.ws.watchesSize
  simpa [dsh] using this

/-- Connecting a live irredundant clause. -/
theorem DI.connect {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {r : Ref}
    (hr : t.LiveRef r) (hred : t.arena.redundant r = false) :
    DI Φ S P conn (t.connectClause r) ∧ (t.connectClause r) = { t with watches := (t.connectClause r).watches } ∧
    ∀ (l : Lit) w, w ∈ ((t.connectClause r).watchesOf l).data.toList ↔
      w ∈ (t.watchesOf l).data.toList ∨ (w = largeWatch r ∧ l ∈ t.clauseL r) := by
  have hW := h.watchesSize
  have hval := (h.live r hr).2.2
  have hC := connectClause_spec t r (fun i hi => by
    have := validLit_lt (hval _ (mem_clauseL_iff.mpr ⟨i, hi, rfl⟩)); omega)
  obtain ⟨c1, -, c3, c4⟩ := hC
  have hm : ∀ (l : Lit) w, w ∈ ((t.connectClause r).watchesOf l).data.toList ↔
      w ∈ (t.watchesOf l).data.toList ∨ (w = largeWatch r ∧ l ∈ t.clauseL r) := by
    intro l w
    rw [c4 l w]
    constructor
    · rintro (a | ⟨a, i, hi, hie⟩)
      · exact Or.inl a
      · exact Or.inr ⟨a, mem_clauseL_iff.mpr ⟨i, hi, hie⟩⟩
    · rintro (a | ⟨a, hl⟩)
      · exact Or.inl a
      · obtain ⟨i, hi, hie⟩ := mem_clauseL_iff.mp hl
        exact Or.inr ⟨a, i, hi, hie⟩
  refine ⟨?_, c1, hm⟩
  rw [c1]
  apply h.setWatches _ c3
  · intro l hl w hw hb
    rcases (hm l w).mp hw with a | ⟨rfl, hx⟩
    · exact h.occ l hl w a hb
    · rw [watchRef_largeWatch r (ref_lt_of_mem h.lay hr.1)]
      exact ⟨hr.1, hred, fun _ => hx⟩
  · intro l hl
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    rcases (hm l w).mp hw with a | ⟨-, hx⟩
    · rw [h.hiw l hl] at a; simp at a
    · have := validLit_lt (hval _ hx); omega
  · intro hc r' hr' hred' x hx
    exact (hm x _).mpr (Or.inl (h.conn hc r' hr' hred' x hx))

theorem hasTrueLit_spec {s : Solver} (hc : s.Core) (c : Ref) :
    ∀ m i, (s.arena.size c).toNat - i = m → s.hasTrueLit c i = true → ∃ y ∈ s.clauseL c, s.IsTrue y := by
  intro m
  induction m with
  | zero =>
    intro i hm h
    rw [hasTrueLit, ite_eq_right (by omega)] at h; simp at h
  | succ m ih =>
    intro i hm h
    have hi : i < (s.arena.size c).toNat := by omega
    rw [hasTrueLit, ite_eq_left hi] at h
    split at h
    · rename_i hv
      exact ⟨_, mem_clauseL_iff.mpr ⟨i, hi, rfl⟩, (vpos_val hc _).mp hv⟩
    · exact ih (i + 1) (by omega) h

end Connect

/-! ### `kissat_connect_irredundant_large_clauses` -/

section ConnectAll
variable {Φ : (Nat → Bool) → Prop}
open Arena

theorem LayoutTo.sorted {a : Arena} : ∀ {r : Ref} {e : Nat} {refs : List Ref}, LayoutTo a r e refs →
    refs.Pairwise (fun x y => x.toNat < y.toNat) := by
  intro r e refs
  induction refs generalizing r with
  | nil => intro _; exact List.Pairwise.nil
  | cons c cs ih =>
    intro h
    obtain ⟨e, -, -, hnext, hrest⟩ := h
    refine List.Pairwise.cons (fun x hx => ?_) (ih hrest)
    have := (LayoutTo.mem_bounds hrest x hx).1
    have := wardsOfClause_pos (a.ext r)
    rw [e]; omega

/-- All live irredundant clauses of `t` from the list `L` are connected. -/
def ConnL (t : Solver) (L : List Ref) : Prop :=
  ∀ r ∈ L, t.LiveRef r → t.arena.redundant r = false → ∀ x ∈ t.clauseL r, largeWatch r ∈ (t.watchesOf x).data.toList

/-- Connecting every live irredundant clause of a state with the propagation position `P`. -/
theorem DI.toConn {S : Solver → Prop} {P : Nat} {t : Solver} (h : DI Φ S P false t) (hP : P = t.propagate)
    (hc : ConnL t t.refsL) : DI Φ S P true t :=
  ⟨h.shd, h.lay, h.level, h.incons, h.dense, h.p0, fun _ => hP, h.occ, h.hiw, h.live, h.db, h.act, h.ract,
    fun _ r hr hred x hx => hc r hr.1 hr hred x hx, h.good, h.red, h.cov, h.li, h.fr, h.taut, h.btaut⟩

theorem connectIrrLoop_spec {S : Solver → Prop} {P : Nat} (last : Ref) :
    ∀ (cs done : List Ref) (t : Solver), done ++ cs = t.refsL → DI Φ S P false t → t.lastIrredundant = last →
      ConnL t done →
      DI Φ S P false (connectIrrLoop last cs t) ∧ ConnL (connectIrrLoop last cs t) (connectIrrLoop last cs t).refsL ∧
      (connectIrrLoop last cs t).propagate = t.propagate ∧ (connectIrrLoop last cs t).asg = t.asg ∧
      (connectIrrLoop last cs t).vars = t.vars := by
  intro cs
  induction cs with
  | nil =>
    intro done t he D hl hC
    simp only [List.append_nil] at he
    rw [connectIrrLoop]
    exact ⟨D, by rw [← he]; exact hC, rfl, rfl, rfl⟩
  | cons c cs ih =>
    intro done t he D hl hC
    have hsort := LayoutTo.sorted (layoutFrom_iff.mp D.lay.chain)
    have hsort' : t.refsL.Pairwise (fun x y => x.toNat < y.toNat) := hsort
    rw [← he] at hsort'
    have hcs : ∀ x ∈ cs, c.toNat < x.toNat := by
      have := (List.pairwise_append.mp hsort').2.1
      exact (List.pairwise_cons.mp this).1
    have hcm : c ∈ t.refsL := by rw [← he]; simp
    have step : ∀ t1 : Solver, DI Φ S P false t1 → t1.refsL = t.refsL → t1.lastIrredundant = last →
        ConnL t1 (done ++ [c]) → t1.propagate = t.propagate → t1.asg = t.asg → t1.vars = t.vars →
        DI Φ S P false (connectIrrLoop last cs t1) ∧
        ConnL (connectIrrLoop last cs t1) (connectIrrLoop last cs t1).refsL ∧
        (connectIrrLoop last cs t1).propagate = t.propagate ∧ (connectIrrLoop last cs t1).asg = t.asg ∧
        (connectIrrLoop last cs t1).vars = t.vars := by
      intro t1 D1 hr1 hl1 hC1 hp1 ha1 hv1
      obtain ⟨a, b, c', d, e⟩ := ih (done ++ [c]) t1 (by rw [hr1, ← he]; simp) D1 hl1 hC1
      exact ⟨a, b, c'.trans hp1, d.trans ha1, e.trans hv1⟩
    have hCn : ∀ t1 : Solver, (t1.LiveRef c → t1.arena.redundant c = false → ∀ x ∈ t1.clauseL c,
        largeWatch c ∈ (t1.watchesOf x).data.toList) → ConnL t1 done → ConnL t1 (done ++ [c]) := by
      intro t1 h1 h2 r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact h2 r hr
      · simp at hr; subst hr; exact h1
    unfold connectIrrLoop
    split
    · rename_i hstop
      refine ⟨D, fun r hr hlive hred => ?_, rfl, rfl, rfl⟩
      rw [← he] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hC r hr hlive hred
      · exfalso
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hstop
        obtain ⟨hne, hgt⟩ := hstop
        -- `last` is a reference, so it bounds the live irredundant clauses
        have hle : r ≤ t.lastIrredundant := by
          rcases D.li r hlive hred with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · exact absurd (by rw [← hl]; exact h) hne
        rw [hl] at hle
        have h1 : last.toNat < c.toNat := hgt
        have h2 : r.toNat ≤ last.toNat := hle
        rcases List.mem_cons.mp hr with rfl | hr
        · omega
        · have := hcs r hr; omega
    split
    · rename_i hred
      exact step t D rfl hl (hCn t (fun _ h => by rw [hred] at h; simp at h) hC) rfl rfl rfl
    split
    · rename_i hred hg
      exact step t D rfl hl (hCn t (fun h _ => by rw [h.2] at hg; simp at hg) hC) rfl rfl rfl
    split
    · rename_i hred hg ht
      have hr : t.LiveRef c := ⟨hcm, by simpa using hg⟩
      have D1 := D.garbageSat hr.1 (hasTrueLit_spec D.core c _ 0 rfl ht)
      have hlay := D.lay
      obtain ⟨-, m2, m3, -⟩ := markClauseAsGarbage_lf t c
      obtain ⟨G, -, -⟩ := setGarbage_gset hlay hcm
      have hch : (t.markClauseAsGarbage c).refsL = t.refsL := by
        unfold refsL; rw [m2]; exact G.chain hlay
      have hli : (t.markClauseAsGarbage c).lastIrredundant = t.lastIrredundant := by
        rw [markClauseAsGarbage_shape]
      refine step _ D1 hch (hli.trans hl) (hCn _ (fun h _ => absurd rfl (mcg_live (t := t) hlay hcm h).1)
        (fun r hr hlive hred x hx => ?_)) (mcg_prop' t c) (mcg_asg t c) (mcg_vars t c)
      obtain ⟨-, l2, l3, l4⟩ := mcg_live (t := t) hlay hcm hlive
      rw [l3] at hx; rw [l4] at hred
      have := hC r hr l2 hred x hx
      unfold watchesOf; rw [m3]; exact this
    · rename_i hred hg ht
      have hr : t.LiveRef c := ⟨hcm, by simpa using hg⟩
      have hred' : t.arena.redundant c = false := by simpa using hred
      obtain ⟨D1, e1, hm⟩ := D.connect hr hred'
      have ha : (t.connectClause c).arena = t.arena := by rw [e1]
      have hrefs : (t.connectClause c).refsL = t.refsL := by unfold refsL; rw [ha]
      have hli : (t.connectClause c).lastIrredundant = t.lastIrredundant := by rw [e1]
      have hlive : ∀ r, (t.connectClause c).LiveRef r → t.LiveRef r := fun r h => by
        unfold LiveRef refsL at h ⊢; rw [ha] at h; exact h
      have hcl : ∀ r, (t.connectClause c).clauseL r = t.clauseL r := fun r => by unfold clauseL; rw [ha]
      refine step _ D1 hrefs (hli.trans hl) (hCn _ (fun _ _ x hx => (hm x _).mpr (Or.inr ⟨rfl, by
          rw [hcl] at hx; exact hx⟩)) (fun r hr' hl' hred'' x hx => ?_)) (by rw [e1]) (by rw [e1]) (by rw [e1])
      rw [hcl] at hx; rw [ha] at hred''
      exact (hm x _).mpr (Or.inl (hC r hr' (hlive r hl') hred'' x hx))

theorem connectIrredundant_spec {S : Solver → Prop} {P : Nat} {t : Solver} (D : DI Φ S P false t) (hP : P = t.propagate) :
    DI Φ S P true t.connectIrredundantLargeClauses ∧ t.connectIrredundantLargeClauses.propagate = t.propagate ∧
    t.connectIrredundantLargeClauses.asg = t.asg ∧ t.connectIrredundantLargeClauses.vars = t.vars := by
  unfold connectIrredundantLargeClauses
  have he : [] ++ (t.arena.clauseRefsFrom 0).toList = t.refsL := by
    rw [Arena.clauseRefsFrom_eq]; simp; rfl
  obtain ⟨D1, hC, h1, h2, h3⟩ := connectIrrLoop_spec t.lastIrredundant _ [] t he D rfl (fun r hr => by simp at hr)
  exact ⟨D1.toConn (by rw [h1]; exact hP) hC, h1, h2, h3⟩

end ConnectAll

/-! ### `kissat_flush_large_connected` -/

section FlushLarge
variable {Φ : (Nat → Bool) → Prop}

theorem wvec_get!_list (ws : WVec) {j : Nat} (hj : j < ws.data.toList.length) : ws.get! j = ws.data.toList[j] := by
  unfold WVec.get!
  have hj' : j < ws.data.size := by simpa using hj
  rw [getElem!_pos ws.data j hj']
  simp

/-- The in-place filter of the binary watches in `kissat_flush_large_connected`. -/
def FLI (ws : WVec) (j : Nat) (st : Nat × WVec) : Prop :=
  st.2.size = ws.size ∧ st.1 ≤ j ∧ st.2.data.toList.take st.1 = (ws.data.toList.take j).filter watchIsBinary ∧
  ∀ k, j ≤ k → st.2.get! k = ws.get! k

theorem flc_inner_bin (ws : WVec) :
    FLI ws ws.size (forIn (m := Id) [:ws.size] ((0 : Nat), ws) fun p (st : Nat × WVec) =>
      if watchIsBinary (st.snd.get! p) = true then
        pure (ForInStep.yield (st.fst + 1, st.snd.set! st.fst (st.snd.get! p)))
      else pure (ForInStep.yield (st.fst, st.snd))) := by
  apply forIn_range_all (FLI ws) ws.size _ ?_ _ ⟨rfl, Nat.le_refl _, by simp, fun _ _ => rfl⟩
  intro j st hj ⟨h1, h2, h3, h4⟩
  have hw : st.2.get! j = ws.get! j := h4 j (Nat.le_refl _)
  have hjl : j < ws.data.toList.length := by rw [Array.length_toList]; exact hj
  have hft : (ws.data.toList.take (j + 1)).filter watchIsBinary =
      (ws.data.toList.take j).filter watchIsBinary ++ [ws.get! j].filter watchIsBinary := by
    rw [List.take_add_one, List.getElem?_eq_getElem hjl, Option.toList_some, List.filter_append,
      wvec_get!_list ws hjl]
  split
  · rename_i hb
    refine ⟨_, rfl, ?_, by omega, ?_, fun k hk => ?_⟩
    · show (st.2.set! st.1 _).size = _
      unfold WVec.set! WVec.size; simp; exact h1
    · show (st.2.set! st.1 (st.2.get! j)).data.toList.take (st.1 + 1) = _
      unfold WVec.set!
      have hq : st.1 < st.2.data.toList.length := by
        rw [Array.length_toList]; unfold WVec.size at h1 hj; omega
      rw [hw] at hb ⊢
      rw [Array.toList_set!, take_set_succ _ _ _ hq, h3, hft]
      simp [hb]
    · show (st.2.set! st.1 (st.2.get! j)).get! k = _
      unfold WVec.set! WVec.get!
      rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
      exact h4 k (by omega)
  · rename_i hb
    refine ⟨_, rfl, h1, by omega, ?_, fun k hk => h4 k (by omega)⟩
    show st.2.data.toList.take st.1 = _
    rw [hw] at hb
    rw [h3, hft]
    simp [hb]

theorem flushLargeConnected_bin (s : Solver) :
    ∃ W : Array WVec, s.flushLargeConnected = { s with watches := W } ∧ W.size = s.watches.size ∧
      (∀ l, l < 2 * s.vars.toNat → (W[l]!).data.toList = (s.watches[l]!).data.toList.filter watchIsBinary) ∧
      (∀ l, 2 * s.vars.toNat ≤ l → W[l]! = s.watches[l]!) := by
  unfold flushLargeConnected
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun W : Array WVec => W.size = s.watches.size ∧
      (∀ l, l < 2 * s.vars.toNat → (W[l]!).data.toList = (s.watches[l]!).data.toList.filter watchIsBinary) ∧
      (∀ l, 2 * s.vars.toNat ≤ l → W[l]! = s.watches[l]!))
    (P := fun r => ∃ W : Array WVec, r = { s with watches := W } ∧ W.size = s.watches.size ∧
      (∀ l, l < 2 * s.vars.toNat → (W[l]!).data.toList = (s.watches[l]!).data.toList.filter watchIsBinary) ∧
      (∀ l, 2 * s.vars.toNat ≤ l → W[l]! = s.watches[l]!))
    ?_ (fun W hW => ⟨W, rfl, hW⟩)
  apply forIn_range_all (fun k (W : Array WVec) => W.size = s.watches.size ∧
    (∀ l, l < k → (W[l]!).data.toList = (s.watches[l]!).data.toList.filter watchIsBinary) ∧
    (∀ l, k ≤ l → W[l]! = s.watches[l]!)) _ _ ?_ _ ⟨rfl, fun l h => absurd h (by omega), fun _ _ => rfl⟩
  intro j W hj ⟨h1, h2, h3⟩
  have hws : W[j]! = s.watches[j]! := h3 j (Nat.le_refl _)
  have hin := flc_inner_bin (W[j]!)
  generalize (forIn (m := Id) [:(W[j]!).size] ((0 : Nat), W[j]!) fun p (st : Nat × WVec) =>
      if watchIsBinary (st.snd.get! p) = true then
        pure (ForInStep.yield (st.fst + 1, st.snd.set! st.fst (st.snd.get! p)))
      else pure (ForInStep.yield (st.fst, st.snd))) = st at hin
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · show ((W.set! j WVec.empty).set! j _).size = _
    simp [h1]
  · intro l hl
    show (((W.set! j WVec.empty).set! j _)[l]!).data.toList = _
    by_cases e : l = j
    · subst e
      by_cases hlt : l < W.size
      · rw [Array.getElem!_set!_self _ _ _ (by simp [hlt])]
        obtain ⟨-, -, f3, -⟩ := hin
        unfold WVec.shrink
        simp only [Array.toList_shrink]
        rw [f3, List.take_of_length_le (by simp; exact Nat.le_refl _), hws]
      · rw [h1] at hlt
        rw [getElem!_neg _ _ (by simp; omega), getElem!_neg s.watches l hlt]; rfl
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm e), Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]
      exact h2 l (by omega)
  · intro l hl
    show ((W.set! j WVec.empty).set! j _)[l]! = _
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega), Array.getElem!_set!_ne _ _ _ _ (by omega)]
    exact h3 l (by omega)

theorem DI.forget {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) : DI Φ S P false t :=
  ⟨h.shd, h.lay, h.level, h.incons, h.dense, h.p0, fun e => absurd e (by simp), h.occ, h.hiw, h.live, h.db, h.act,
    h.ract, fun e => absurd e (by simp), h.good, h.red, h.cov, h.li, h.fr, h.taut, h.btaut⟩

/-- Removing every occurrence. -/
theorem DI.flushLarge {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) :
    DI Φ S P false t.flushLargeConnected ∧ t.flushLargeConnected = { t with watches := t.flushLargeConnected.watches } ∧
    ∀ (l : Lit), ∀ w ∈ (t.flushLargeConnected.watchesOf l).data.toList, watchIsBinary w = true := by
  obtain ⟨W, e, hs, hlow, hhigh⟩ := flushLargeConnected_bin t
  have hallB : ∀ (l : Lit), ∀ w ∈ (({ t with watches := W } : Solver).watchesOf l).data.toList,
      watchIsBinary w = true := by
    intro l w hw
    have hw' : w ∈ (W[l.toNat]!).data.toList := hw
    rcases Nat.lt_or_ge l.toNat (2 * t.vars.toNat) with hl | hl
    · rw [hlow _ hl] at hw'; exact (List.mem_filter.mp hw').2
    · rw [hhigh _ hl] at hw'
      have := h.hiw l hl
      unfold watchesOf at this; rw [this] at hw'; simp at hw'
  rw [e]
  refine ⟨?_, rfl, hallB⟩
  apply h.forget.setWatches W
  · apply Array.ext (by simp [hs])
    intro k h1 h2
    rw [Array.getElem_map, Array.getElem_map]
    have hk : k < W.size := by simpa using h1
    have hk' : k < t.watches.size := by simpa using h2
    rcases Nat.lt_or_ge k (2 * t.vars.toNat) with hl | hl
    · have := hlow k hl
      rw [getElem!_pos W k hk, getElem!_pos t.watches k hk'] at this
      exact binOnly_eq_of _ _ this
    · have := hhigh k hl
      rw [getElem!_pos W k hk, getElem!_pos t.watches k hk'] at this
      rw [this]
  · intro l _ w hw hb
    rw [hallB l w hw] at hb; simp at hb
  · intro l hl
    show (W[l.toNat]!).data.toList = []
    rw [hhigh _ hl]; exact h.hiw l hl
  · intro e; simp at e

end FlushLarge

end Solver
end LeanKissat
