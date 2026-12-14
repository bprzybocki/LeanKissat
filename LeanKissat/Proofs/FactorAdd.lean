import LeanKissat.Proofs.FactorInv

/-!
# The new clauses of `apply_factoring`

`apply_factoring` adds the dividers `(fresh ∨ l)` for the factors `l` of the matrix, from the best
quotient down to the first one, and then the factored quotient: `(¬fresh ∨ o)` for a binary clause
`(l ∨ o)` of the best quotient and `(¬fresh ∨ c \ l)` for a large clause `c` (`addClauses`). The new
clauses are irredundant, the large ones are connected (dense mode). The fresh variable is new, so the
new binary clauses are not yet watched and the large ones have no false literal but the ones of
their clause in the matrix. If the arena is exhausted (`outOfResources`, a fatal error in C) a large
clause is not added.
-/

namespace LeanKissat
namespace Solver

/-! ### Lists -/

theorem nodup_snoc {α : Type} {L : List α} {x : α} (h : L.Nodup) (hx : x ∉ L) : (L ++ [x]).Nodup :=
  List.nodup_append.mpr ⟨h, by simp, fun a ha b hb e => by
    rw [List.mem_singleton] at hb; subst hb; subst e; exact hx ha⟩

theorem implied_sub {Φ : (Nat → Bool) → Prop} {c c' : List Lit} (h : Implied Φ c) (hs : ∀ x ∈ c, x ∈ c') :
    Implied Φ c' := by
  intro β hβ
  obtain ⟨x, hx, hv⟩ := h β hβ
  exact ⟨x, hs x hx, hv⟩

/-- The literals pushed by `quotientLits` from position `i`. -/
theorem quotientLits_view (a : Arena) (c : Ref) (f : Lit) (i : Nat) (C : U32Vec) :
    (quotientLits a c f i C).view =
      C.view ++ ((List.range' i ((a.size c).toNat - i)).map (a.lit c)).filter (fun y => y != f) := by
  fun_induction quotientLits a c f i C with
  | case1 i C hi other ih =>
    simp only [dite_eq_ite] at ih
    rw [ih]
    rw [show (a.size c).toNat - i = ((a.size c).toNat - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons]
    by_cases e : a.lit c i = f
    · have e' : (a.lit c i == f) = true := by simp [e]
      simp only [other, e', ite_true]
      rw [List.filter_cons_of_neg (by simp [e])]
    · have e' : (a.lit c i == f) = false := by simp [e]
      simp only [other, e', Bool.false_eq_true, ite_false]
      rw [List.filter_cons_of_pos (by simp [e]), U32Vec.view_push]
      simp
  | case2 i C hi =>
    rw [show (a.size c).toNat - i = 0 by omega]
    simp

/-! ### Connecting a clause without duplicate watches -/

/-- Connecting a clause of distinct literals not yet connected keeps the watch lists without
  duplicates. -/
theorem connectClause_nodup (s : Solver) (ref : Ref)
    (hv : ∀ i < (s.arena.size ref).toNat, (s.arena.lit ref i).toNat < s.watches.size)
    (hnd : (s.clauseL ref).Nodup) (h0 : ∀ l : Lit, (s.watchesOf l).data.toList.Nodup)
    (hn : ∀ l : Lit, largeWatch ref ∉ (s.watchesOf l).data.toList) (l : Lit) :
    ((s.connectClause ref).watchesOf l).data.toList.Nodup := by
  have H := forIn_range_all (β := Solver)
    (fun k t => t.arena = s.arena ∧ t.watches.size = s.watches.size ∧ ∀ l : Lit,
      (t.watchesOf l).data.toList.Nodup ∧
      (largeWatch ref ∈ (t.watchesOf l).data.toList → ∃ i < k, s.arena.lit ref i = l))
    (s.arena.size ref).toNat (fun i u => ForInStep.yield (u.connectLiteral (u.arena.lit ref i) ref))
    (fun j t hj ht => by
      obtain ⟨h1, h2, h3⟩ := ht
      refine ⟨_, rfl, ?_⟩
      have hlt : (s.arena.lit ref j).toNat < t.watches.size := by rw [h2]; exact hv j hj
      rw [h1]
      have hmod := modifyWatches_watchesOf t (s.arena.lit ref j) (·.push (largeWatch ref)) hlt
      refine ⟨h1, by show (t.modifyWatches _ _).watches.size = _; rw [modifyWatches_size, h2], fun l => ?_⟩
      show ((t.modifyWatches _ (·.push (largeWatch ref))).watchesOf l).data.toList.Nodup ∧
        (largeWatch ref ∈ ((t.modifyWatches _ (·.push (largeWatch ref))).watchesOf l).data.toList → _)
      rw [hmod l]
      split
      · rename_i e
        subst e
        show ((t.watchesOf (s.arena.lit ref j)).data.push (largeWatch ref)).toList.Nodup ∧
          (largeWatch ref ∈ ((t.watchesOf (s.arena.lit ref j)).data.push (largeWatch ref)).toList → _)
        rw [Array.toList_push]
        refine ⟨nodup_snoc (h3 _).1 (fun hm => ?_), fun _ => ⟨j, by omega, rfl⟩⟩
        obtain ⟨i, hi, hie⟩ := (h3 _).2 hm
        have := clauseL_lit_inj hnd (by omega) hj hie
        omega
      · exact ⟨(h3 l).1, fun hm => by obtain ⟨i, hi, hie⟩ := (h3 l).2 hm; exact ⟨i, by omega, hie⟩⟩)
    s ⟨rfl, rfl, fun l => ⟨h0 l, fun h => absurd h (hn l)⟩⟩
  unfold connectClause
  exact (H.2.2 l).1

/-- The watch lists after a new large clause in dense mode are the ones of connecting it. -/
theorem newLargeClause_watches (s : Solver) (lits : U32Vec) {b : Arena} {r : Ref}
    (h : s.arena.allocate false 0 lits = (some r, b)) (hw : s.watching = false) :
    (s.newLargeClause false false 0 lits).2.watches = (({ s with arena := b } : Solver).connectClause r).watches := by
  rw [newLargeClause_dense s lits h hw]
  have := congrArg Solver.watches
    (strip_markAddedLiterals (({ s with arena := b } : Solver).connectClause r) lits.toArray)
  exact this

/-! ### The frame of adding clauses -/

/-- `t` extends `s0` by irredundant clauses: the live clauses are kept, the watch lists only grow,
  and the assignment, the activity, the variables, the marks and the import maps are unchanged. -/
structure AddFr (s0 t : Solver) : Prop where
  live : ∀ r, s0.LiveRef r →
    t.LiveRef r ∧ t.clauseL r = s0.clauseL r ∧ t.arena.redundant r = s0.arena.redundant r
  grow : ∀ (l : Lit) w, w ∈ (s0.watchesOf l).data.toList → w ∈ (t.watchesOf l).data.toList
  asg : t.asg = s0.asg
  act : actF t.flags = actF s0.flags
  vars : t.vars = s0.vars
  marks : t.marks = s0.marks
  il : t.importLit = s0.importLit
  ib : t.importBits = s0.importBits
  ext : t.extend = s0.extend
  oor : s0.outOfResources = true → t.outOfResources = true

theorem AddFr.refl (s : Solver) : AddFr s s :=
  ⟨fun _ h => ⟨h, rfl, rfl⟩, fun _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

theorem AddFr.trans {a b c : Solver} (h1 : AddFr a b) (h2 : AddFr b c) : AddFr a c := by
  refine ⟨fun r hr => ?_, fun l w h => h2.grow l w (h1.grow l w h), h2.asg.trans h1.asg, h2.act.trans h1.act,
    h2.vars.trans h1.vars, h2.marks.trans h1.marks, h2.il.trans h1.il, h2.ib.trans h1.ib, h2.ext.trans h1.ext,
    fun h => h2.oor (h1.oor h)⟩
  obtain ⟨k1, k2, k3⟩ := h1.live r hr
  obtain ⟨m1, m2, m3⟩ := h2.live r k1
  exact ⟨m1, m2.trans k2, m3.trans k3⟩

theorem AddFr.dbin {s0 t : Solver} (h : AddFr s0 t) {a b : Lit} (hab : DBin s0 a b) : DBin t a b := by
  obtain ⟨w, hw, hb, hl⟩ := hab
  exact ⟨w, h.grow a w hw, hb, hl⟩

theorem AddFr.nvF {s0 t : Solver} (h : AddFr s0 t) (v : Nat) : nvF t.flags t.asg v = nvF s0.flags s0.asg v := by
  rw [nvF_of_actF h.act, h.asg]

theorem AddFr.isFalse {s0 t : Solver} (h : AddFr s0 t) (l : Lit) : t.IsFalse l ↔ s0.IsFalse l := by
  unfold IsFalse; rw [h.asg]

theorem AddFr.isTrue {s0 t : Solver} (h : AddFr s0 t) (l : Lit) : t.IsTrue l ↔ s0.IsTrue l := by
  unfold IsTrue; rw [h.asg]

theorem AddFr.trail {s0 t : Solver} (h : AddFr s0 t) : t.trailL = s0.trailL := by
  unfold trailL; rw [h.asg]

/-- The binary views of an extension have fewer models. -/
theorem AddFr.tRel {s0 t : Solver} (h : AddFr s0 t) : TRel (bv s0) (bv t) := by
  refine TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => hτ.irr d ?_, fun y hy => hτ.roots y ?_⟩) h.il h.ib h.ext
  · rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, c, hac, rfl⟩
    · obtain ⟨k1, k2, k3⟩ := h.live r hr
      exact Or.inl ⟨r, k1, by show t.arena.redundant r = false; rw [k3]; exact hred, k2.symm⟩
    · rw [bv_bin] at hac
      exact Or.inr ⟨a, c, (bv_bin _ _ _).mpr (h.dbin hac), rfl⟩
  · have e : (bv t).asg = (bv s0).asg := h.asg
    unfold RootTrue IsTrue lvl at hy ⊢
    rw [e]; exact hy

theorem AddFr.oorF {s0 t : Solver} (h : AddFr s0 t) (h0 : t.outOfResources = false) : s0.outOfResources = false := by
  cases e : s0.outOfResources
  · rfl
  · rw [h.oor e] at h0; exact absurd h0 (by simp)

theorem AddFr.setClause (s : Solver) (c : U32Vec) : AddFr s { s with clause := c } :=
  ⟨fun _ h => ⟨h, rfl, rfl⟩, fun _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

/-- Irredundant clauses of the binary view are kept. -/
theorem AddFr.irr {s0 t : Solver} (h : AddFr s0 t) {d : List Lit} (hd : (bv s0).InIrrDB d) : (bv t).InIrrDB d := by
  rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, c, hac, rfl⟩
  · obtain ⟨k1, k2, k3⟩ := h.live r hr
    exact Or.inl ⟨r, k1, by show t.arena.redundant r = false; rw [k3]; exact hred, k2.symm⟩
  · rw [bv_bin] at hac
    exact Or.inr ⟨a, c, (bv_bin _ _ _).mpr (h.dbin hac), rfl⟩

/-! ### The fresh literal and the factors -/

section Static
variable {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {u u1 : Solver} {fresh : Lit}

theorem FrOut.v30 (hO : FrOut Φ0 E Φ u u1 fresh) : u.vars.toNat + 1 < 2 ^ 30 := by
  have : u1.vars.toNat < 2 ^ 30 := hO.fi.di.shd.inv.ws.varsBound
  rw [hO.vars] at this; exact this

theorem FrOut.idx (hO : FrOut Φ0 E Φ u u1 fresh) : IDX fresh = u.vars := by
  rw [hO.lit]; exact IDX_LIT' _ (by have := hO.v30; omega)

theorem FrOut.nat (hO : FrOut Φ0 E Φ u u1 fresh) : fresh.toNat = 2 * u.vars.toNat := by
  rw [hO.lit]; exact LIT_toNat' _ (by have := hO.v30; omega)

theorem FrOut.natN (hO : FrOut Φ0 E Φ u u1 fresh) : (NOT fresh).toNat = 2 * u.vars.toNat + 1 := by
  rw [NOT_toNat_of, hO.nat]; simp

/-- The literals of the old variables are not the fresh literal or its negation. -/
theorem FrOut.ne (hO : FrOut Φ0 E Φ u u1 fresh) {y : Lit} (hy : (IDX y).toNat < u.vars.toNat) :
    y ≠ fresh ∧ y ≠ NOT fresh := by
  constructor
  · intro e; rw [e, hO.idx] at hy; omega
  · intro e; rw [e, IDX_NOT, hO.idx] at hy; omega

theorem FrOut.valid (hO : FrOut Φ0 E Φ u u1 fresh) {y : Lit} (hy : (IDX y).toNat < u.vars.toNat) :
    u1.ValidLit y := by
  unfold ValidLit; rw [hO.vars]; omega

theorem FrOut.validF (hO : FrOut Φ0 E Φ u u1 fresh) : u1.ValidLit fresh ∧ u1.ValidLit (NOT fresh) := by
  unfold ValidLit; rw [IDX_NOT, hO.idx, hO.vars]; omega

/-- The fresh variable is unassigned and active. -/
theorem FrOut.freshF (hO : FrOut Φ0 E Φ u u1 fresh) :
    ¬ u1.IsFalse fresh ∧ ¬ u1.IsFalse (NOT fresh) ∧ nvF u1.flags u1.asg (IDX fresh).toNat = false ∧
      nvF u1.flags u1.asg (IDX (NOT fresh)).toNat = false := by
  have hc := hO.fi.di.core
  have hn : nvF u1.flags u1.asg u.vars.toNat = false := by unfold nvF; rw [hO.actNew]; rfl
  refine ⟨fun h => ?_, fun h => ?_, by rw [hO.idx]; exact hn, by rw [IDX_NOT, hO.idx]; exact hn⟩
  · have := asgF_of_false hc h; rw [hO.idx, hO.asgNew] at this; exact Bool.false_ne_true this
  · have := asgF_of_false hc h; rw [IDX_NOT, hO.idx, hO.asgNew] at this; exact Bool.false_ne_true this

/-- The binary clauses of `u1` are on the old variables. -/
theorem FrOut.dbin_lt (hO : FrOut Φ0 E Φ u u1 fresh) {x y : Lit} (h : DBin u1 x y) :
    x.toNat < 2 * u.vars.toNat ∧ y.toNat < 2 * u.vars.toNat := by
  have k : ∀ a b, DBin u1 a b → a.toNat < 2 * u.vars.toNat := fun a b hab => by
    obtain ⟨w, hw, -, -⟩ := hab
    apply Classical.byContradiction; intro hc
    rw [hO.wnew a (by omega)] at hw; simp at hw
  exact ⟨k x y h, k y x (hO.fi.di.dbin h).1⟩

/-- The factors of the matrix are unassigned active literals of the old variables. -/
theorem FrOut.factor (hO : FrOut Φ0 E Φ u u1 fresh) {qs : Array Quotient} {q : Nat} (hR : RC u u1 qs q fresh)
    (hfv : ∀ p ≤ q, (IDX (qs[p]!).factor).toNat < u.vars.toNat) {p : Nat} (hp : p ≤ q) :
    u1.ValidLit (qs[p]!).factor ∧ ¬ u1.IsTrue (qs[p]!).factor ∧ ¬ u1.IsFalse (qs[p]!).factor ∧
      nvF u1.flags u1.asg (IDX (qs[p]!).factor).toNat = false ∧ (qs[p]!).factor ≠ fresh ∧
      (qs[p]!).factor ≠ NOT fresh ∧ u1.watchesOf (qs[p]!).factor = u.watchesOf (qs[p]!).factor := by
  have hv := hfv p hp
  have ha : actF u1.flags (IDX (qs[p]!).factor).toNat = true := by
    rw [hO.act _ hv]; exact hR.mx.act p hp
  obtain ⟨h1, h2⟩ := hO.fi.di.unassigned_lit ha
  have hn : nvF u1.flags u1.asg (IDX (qs[p]!).factor).toNat = false := by unfold nvF; rw [ha]; rfl
  obtain ⟨n1, n2⟩ := hO.ne hv
  refine ⟨hO.valid hv, h1, h2, hn, n1, n2, hO.wold _ ?_⟩
  rw [IDX_toNat] at hv; omega

/-- The factors of the matrix are active literals of `u`, hence of its variables. -/
theorem Mx.factor_valid {S : Solver → Prop} {P : Nat} {conn : Bool} {qs : Array Quotient} {q : Nat}
    (D : DI Φ S P conn u) (hM : Mx u qs q) : ∀ p ≤ q, (IDX (qs[p]!).factor).toNat < u.vars.toNat :=
  fun p hp => D.shd.act.core.bound _ (hM.act p hp)

end Static

/-! ### The steps -/

section Step
variable {Φ : (Nat → Bool) → Prop}

/-- A new binary clause `(a ∨ b)` of non-false literals not yet watched keeps the invariant of the
  dense state of factorization. -/
theorem addBin_step {t : Solver} (D : DI Φ (fun _ => True) 0 false t) (W : FWL t) (hN : NV t) {a b : Lit}
    (hva : t.ValidLit a) (hvb : t.ValidLit b) (hab : a ≠ b) (hnt : b ≠ NOT a) (himp : Implied Φ [a, b])
    (hfa : ¬ t.IsFalse a) (hfb : ¬ t.IsFalse b)
    (hna : nvF t.flags t.asg (IDX a).toNat = false) (hnb : nvF t.flags t.asg (IDX b).toNat = false)
    (hnew : ¬ DBin t a b) :
    DI Φ (fun _ => True) 0 false (t.newBinaryClause a b) ∧ FWL (t.newBinaryClause a b) ∧
    NV (t.newBinaryClause a b) ∧ AddFr t (t.newBinaryClause a b) ∧
    (t.newBinaryClause a b).outOfResources = t.outOfResources ∧
    (∀ x y, DBin (t.newBinaryClause a b) x y ↔ DBin t x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  obtain ⟨D1, ⟨W', F, St, e⟩, hB, -⟩ := D.addBin hva hvb hab hnt himp hfa hfb hna hnb
  have fa := actF_newBinaryClauseAux t false true a b
  have hw : (t.newBinaryClauseAux false true a b).watches = (t.watchBinary a b).watches := by
    unfold newBinaryClauseAux; rfl
  have hWs := D.watchesSize
  have hal : a.toNat < t.watches.size := by have := validLit_lt hva; omega
  have hbl : b.toNat < t.watches.size := by have := validLit_lt hvb; omega
  have hL : ∀ l, ((t.newBinaryClauseAux false true a b).watchesOf l).data.toList = (t.watchesOf l).data.toList ++
      (if l = a then [binaryWatch b] else []) ++ (if l = b then [binaryWatch a] else []) := fun l => by
    rw [← watchBinary_lists hal hbl hab l]; unfold watchesOf; rw [hw]
  have hv30 : t.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have ha31 : a.toNat < 2 ^ 31 := by have := validLit_lt hva; omega
  have hb31 : b.toNat < 2 ^ 31 := by have := validLit_lt hvb; omega
  have n1 : binaryWatch b ∉ (t.watchesOf a).data.toList := fun h =>
    hnew ⟨_, h, bw_bin b, watchLit_binary b hb31⟩
  have n2 : binaryWatch a ∉ (t.watchesOf b).data.toList := fun h =>
    hnew (D.dbin ⟨_, h, bw_bin a, watchLit_binary a ha31⟩).1
  show DI Φ _ 0 false (t.newBinaryClauseAux false true a b) ∧ FWL (t.newBinaryClauseAux false true a b) ∧
    NV (t.newBinaryClauseAux false true a b) ∧ AddFr t (t.newBinaryClauseAux false true a b) ∧
    (t.newBinaryClauseAux false true a b).outOfResources = t.outOfResources ∧
    (∀ x y, DBin (t.newBinaryClauseAux false true a b) x y ↔ DBin t x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
  generalize t.newBinaryClauseAux false true a b = N at D1 e hB fa hL
  subst e
  have hold : ∀ l w, w ∈ (({ t with watches := W', flags := F, stats := St } : Solver).watchesOf l).data.toList →
      watchIsBinary w = false → w ∈ (t.watchesOf l).data.toList := by
    intro l w hw hwb
    rw [hL l] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · split at hw
        · rw [List.mem_singleton] at hw; subst hw; rw [bw_bin] at hwb; exact absurd hwb (by simp)
        · simp at hw
    · split at hw
      · rw [List.mem_singleton] at hw; subst hw; rw [bw_bin] at hwb; exact absurd hwb (by simp)
      · simp at hw
  have hgrow : ∀ (l : Lit) w, w ∈ (t.watchesOf l).data.toList →
      w ∈ (({ t with watches := W', flags := F, stats := St } : Solver).watchesOf l).data.toList := fun l w h => by
    rw [hL]; exact List.mem_append_left _ (List.mem_append_left _ h)
  refine ⟨D1, ⟨fun l => ?_, fun l w hw hwb => ?_⟩, fun r hr x hx => ?_,
    ⟨fun r hr => ⟨hr, rfl, rfl⟩, hgrow, rfl, fa, rfl, rfl, rfl, rfl, rfl, id⟩, rfl, hB⟩
  · rw [hL]
    by_cases e1 : l = a
    · subst e1
      rw [ite_eq_left rfl, ite_eq_right hab, List.append_nil]
      exact nodup_snoc (W.nodup l) n1
    · by_cases e2 : l = b
      · subst e2
        rw [ite_eq_right e1, ite_eq_left rfl, List.append_nil]
        exact nodup_snoc (W.nodup l) n2
      · rw [ite_eq_right e1, ite_eq_right e2, List.append_nil, List.append_nil]
        exact W.nodup l
  · obtain ⟨k1, k2, k3, k4⟩ := W.occ l w (hold l w hw hwb) hwb
    exact ⟨k1, k2, k3, fun y hy => hgrow y w (k4 y hy)⟩
  · rw [nvF_of_actF fa]; exact hN r hr x hx

/-- A new irredundant large clause `C` (collected in `clause`) of distinct literals in dense mode keeps
  the invariant of the dense state of factorization; it is added unless the arena is exhausted. -/
theorem addLarge_step {t : Solver} (D : DI Φ (fun _ => True) 0 false t) (W : FWL t) (hN : NV t)
    {C : U32Vec} (h3 : 3 ≤ C.size) (hnd : C.view.Nodup) (hv : ∀ x ∈ C.view, t.ValidLit x)
    (himp : Implied Φ C.view) (htaut : NoTaut C.view) (hgood : DGoodL t 0 C.view)
    (hact : ∀ x ∈ C.view, nvF t.flags t.asg (IDX x).toNat = false) :
    ∃ rr T, ({ t with clause := C } : Solver).newIrredundantClause = (rr, { T with clause := C }) ∧
      DI Φ (fun _ => True) 0 false T ∧ FWL T ∧ NV T ∧ AddFr t T ∧ (∀ x y, DBin T x y ↔ DBin t x y) ∧
      (T.outOfResources = false → (bv T).InIrrDB C.view) := by
  unfold newIrredundantClause newClause
  simp only [show (C.size == 2) = false by simp; omega, Bool.false_eq_true, ite_false]
  have hw : t.watching = false := D.dense
  rcases ha : t.arena.allocate false 0 C with ⟨_ | r, b⟩
  · refine ⟨INVALID_REF, { t with outOfResources := true }, ?_, D.setOOR, ⟨W.nodup, W.occ⟩, hN,
      ⟨fun r hr => ⟨hr, rfl, rfl⟩, fun _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
      fun _ _ => Iff.rfl, fun e => by simp at e⟩
    have ha' : ({ t with clause := C } : Solver).arena.allocate false 0 C = (none, b) := ha
    rw [newLargeClause_none_dense _ C ha', allocate_none_eq ha]
  · obtain ⟨D1, ⟨W', F, St, e⟩, hlr, hrr, hcl, hold, hch, hm, fa, -⟩ :=
      D.addLarge h3 hnd hv himp htaut hgood hact ha
    have hwat := newLargeClause_watches t C ha hw
    have ec := newLargeClause_cl t C ha hw C
    refine ⟨(({ t with clause := C } : Solver).newLargeClause false false 0 C).1, _, by rw [← ec], D1, ?_⟩
    generalize (t.newLargeClause false false 0 C).2 = T at D1 e hlr hcl hm fa hwat
    have hTa : T.arena = b := by rw [e]
    have hlay : b.Layout := by rw [← hTa]; exact D1.lay
    have hnd2 : (t.refsL ++ [r]).Nodup := by rw [← hch]; exact Layout.nodup hlay
    have hr31 : r.toNat < 2 ^ 31 := ref_lt_of_mem hlay (by rw [hch]; simp)
    have hrn : r ∉ t.refsL := fun h => by
      have := (List.nodup_append.mp hnd2).2.2 r h r (by simp); exact this rfl
    have hlive : ∀ x, t.LiveRef x → T.LiveRef x ∧ T.clauseL x = t.clauseL x ∧
        T.arena.redundant x = t.arena.redundant x := fun x hx => by
      obtain ⟨o1, o2, o3⟩ := hold x hx.1
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · show x ∈ T.arena.chain 0 T.arena.sizeWards; rw [hTa, hch]; exact List.mem_append_left _ hx.1
      · rw [hTa, o3]; exact hx.2
      · rw [clauseL_eq_litsL, clauseL_eq_litsL, hTa, o1]
      · rw [hTa, o2]
    have hliveT : ∀ x, T.LiveRef x → t.LiveRef x ∨ x = r := fun x hx => by
      have h1 : x ∈ t.refsL ++ [r] := by rw [← hch, ← hTa]; exact hx.1
      rcases List.mem_append.mp h1 with h1 | h1
      · refine Or.inl ⟨h1, ?_⟩
        rw [← (hold x h1).2.2, ← hTa]; exact hx.2
      · exact Or.inr (by simpa using h1)
    have hnvT : ∀ v, nvF T.flags T.asg v = nvF t.flags t.asg v := fun v => by
      rw [nvF_of_actF fa]; rw [e]
    have hnotin : ∀ l : Lit, largeWatch r ∉ (t.watchesOf l).data.toList := fun l h => by
      have := (W.occ l _ h (largeWatch_not_binary r)).1
      rw [watchRef_largeWatch r hr31] at this
      exact hrn this.1
    refine ⟨⟨fun l => ?_, fun l w hw hwb => ?_⟩, fun x hx y hy => ?_,
      ⟨hlive, fun l w h => (hm l w).mpr (Or.inl h), by rw [e], fa, by rw [e], by rw [e], by rw [e], by rw [e],
        by rw [e], fun h => by rw [e]; exact h⟩, fun x y => ?_, fun _ => Or.inl ⟨r, hlr,
        by show T.arena.redundant r = false; rw [hTa]; exact hrr, hcl.symm⟩⟩
    · -- no duplicate watches
      have hS : (({ t with arena := b } : Solver)).clauseL r = C.view := by
        rw [← hcl, clauseL_eq_litsL, clauseL_eq_litsL, hTa]
      have hWs := D.watchesSize
      have hv' : ∀ i < (b.size r).toNat, (b.lit r i).toNat < t.watches.size := fun i hi => by
        have hm' : b.lit r i ∈ C.view := by
          rw [← hS]; exact mem_clauseL_iff.mpr ⟨i, hi, rfl⟩
        have := validLit_lt (hv _ hm'); omega
      have := connectClause_nodup ({ t with arena := b } : Solver) r hv' (by rw [hS]; exact hnd)
        (fun l => W.nodup l) hnotin l
      unfold watchesOf at this ⊢
      rw [hwat]; exact this
    · rcases (hm l w).mp hw with hw' | ⟨rfl, hl⟩
      · obtain ⟨k1, k2, k3, k4⟩ := W.occ l w hw' hwb
        obtain ⟨m1, m2, m3⟩ := hlive _ k1
        exact ⟨m1, by rw [m3]; exact k2, by rw [m2]; exact k3,
          fun y hy => (hm y w).mpr (Or.inl (k4 y (by rw [← m2]; exact hy)))⟩
      · rw [watchRef_largeWatch r hr31]
        exact ⟨hlr, by rw [hTa]; exact hrr, by rw [hcl]; exact hl,
          fun y hy => (hm y _).mpr (Or.inr ⟨rfl, by rw [← hcl]; exact hy⟩)⟩
    · rw [hnvT]
      rcases hliveT x hx with hx' | rfl
      · exact hN x hx' y (by rw [← (hlive x hx').2.1]; exact hy)
      · exact hact y (by rw [← hcl]; exact hy)
    · constructor
      · rintro ⟨w, hw, hwb, hwl⟩
        rcases (hm x w).mp hw with hw' | ⟨rfl, -⟩
        · exact ⟨w, hw', hwb, hwl⟩
        · rw [largeWatch_not_binary] at hwb; exact absurd hwb (by simp)
      · rintro ⟨w, hw, hwb, hwl⟩
        exact ⟨w, (hm x w).mpr (Or.inl hw), hwb, hwl⟩

end Step

/-! ### The dividers -/

section Div
variable {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {u u1 : Solver} {fresh : Lit}
  {qs : Array Quotient} {q : Nat}

/-- The invariant of the loop of the dividers after the quotients `m` to `q`: the invariant of the
  dense state extending `u1`, the dividers of these quotients and no other new binary clauses. -/
structure DvI (Φ : (Nat → Bool) → Prop) (u1 : Solver) (qs : Array Quotient) (q : Nat) (fresh : Lit) (t : Solver)
    (m : Nat) : Prop where
  di : DI Φ (fun _ => True) 0 false t
  wl : FWL t
  nv : NV t
  fr : AddFr u1 t
  div : ∀ p, m ≤ p → p ≤ q → DBin t fresh (qs[p]!).factor
  bin : ∀ x y, DBin t x y → DBin u1 x y ∨ (x = fresh ∧ ∃ p, m ≤ p ∧ p ≤ q ∧ y = (qs[p]!).factor) ∨
    (y = fresh ∧ ∃ p, m ≤ p ∧ p ≤ q ∧ x = (qs[p]!).factor)

/-- The divider of the quotient `p` (`add_factored_divider`). -/
theorem ac_div (hO : FrOut Φ0 E Φ u u1 fresh) (hR : RC u u1 qs q fresh)
    (hfv : ∀ p ≤ q, (IDX (qs[p]!).factor).toNat < u.vars.toNat)
    (hdiv : ∀ p ≤ q, Implied Φ [fresh, (qs[p]!).factor]) {t : Solver} {p : Nat} (hp : p ≤ q)
    (h : DvI Φ u1 qs q fresh t (p + 1)) :
    DvI Φ u1 qs q fresh (t.addFactoredDivider (qs[p]!).factor fresh) p := by
  obtain ⟨fv, -, ff, fn, fne, fne', -⟩ := hO.factor hR hfv hp
  obtain ⟨xf, -, xn, -⟩ := hO.freshF
  obtain ⟨vf, -⟩ := hO.validF
  have hvt : t.vars = u1.vars := h.fr.vars
  have hval : ∀ y, u1.ValidLit y → t.ValidLit y := fun y hy => by unfold ValidLit; rw [hvt]; exact hy
  have hnew : ¬ DBin t fresh (qs[p]!).factor := by
    intro hb
    rcases h.bin _ _ hb with h1 | ⟨-, p', hp1, hp2, e⟩ | ⟨e, -⟩
    · have := (hO.dbin_lt h1).1; rw [hO.nat] at this; omega
    · have := hR.mx.fdist p hp p' hp2 e; omega
    · exact fne e
  obtain ⟨D1, W1, N1, F1, -, B1⟩ := addBin_step h.di h.wl h.nv (hval _ vf) (hval _ fv) (Ne.symm fne) fne'
    (hdiv p hp) (by rw [h.fr.isFalse]; exact xf) (by rw [h.fr.isFalse]; exact ff)
    (by rw [h.fr.nvF]; exact xn) (by rw [h.fr.nvF]; exact fn) hnew
  refine ⟨D1, W1, N1, h.fr.trans F1, fun p' hp1 hp2 => ?_, fun x y hxy => ?_⟩
  · by_cases e : p' = p
    · subst e; exact (B1 _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact (B1 _ _).mpr (Or.inl (h.div p' (by omega) hp2))
  · rcases (B1 x y).mp hxy with h1 | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rcases h.bin x y h1 with h2 | ⟨e1, p', hp1, hp2, e2⟩ | ⟨e1, p', hp1, hp2, e2⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl ⟨e1, p', by omega, hp2, e2⟩)
      · exact Or.inr (Or.inr ⟨e1, p', by omega, hp2, e2⟩)
    · exact Or.inr (Or.inl ⟨e1, p, Nat.le_refl _, hp, e2⟩)
    · exact Or.inr (Or.inr ⟨e2, p, Nat.le_refl _, hp, e1⟩)

/-- The loop of the dividers from the quotient `n` down to the first one. -/
theorem ac_divLoop (hO : FrOut Φ0 E Φ u u1 fresh) (hR : RC u u1 qs q fresh)
    (hfv : ∀ p ≤ q, (IDX (qs[p]!).factor).toNat < u.vars.toNat)
    (hdiv : ∀ p ≤ q, Implied Φ [fresh, (qs[p]!).factor]) :
    ∀ n, n ≤ q → ∀ t, DvI Φ u1 qs q fresh t (n + 1) →
      DvI Φ u1 qs q fresh (downFrom qs (fun s p => s.addFactoredDivider p.factor fresh) n t) 0
  | 0, _, t, h => by unfold downFrom; exact ac_div hO hR hfv hdiv (Nat.zero_le _) h
  | n + 1, hn, t, h => by
    unfold downFrom
    exact ac_divLoop hO hR hfv hdiv n (by omega) _ (ac_div hO hR hfv hdiv hn h)

/-- The state before the dividers. -/
theorem ac_divInit (hO : FrOut Φ0 E Φ u u1 fresh) : DvI Φ u1 qs q fresh (INC! u1 factored) (q + 1) :=
  ⟨hO.fi.di.flagsStats u1.flags _ rfl rfl, ⟨hO.fi.wl.nodup, hO.fi.wl.occ⟩, hO.fi.nv,
    ⟨fun _ h => ⟨h, rfl, rfl⟩, fun _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩,
    fun p hp1 hp2 => absurd hp1 (by omega), fun _ _ h => Or.inl h⟩

end Div

/-! ### The factored quotient -/

theorem getElem!_inj_of_nodup {A : Array UInt32} (h : A.toList.Nodup) {j k : Nat} (hj : j < A.size) (hk : k < A.size)
    (e : A[j]! = A[k]!) : j = k := by
  rw [getElem!_pos A j hj, getElem!_pos A k hk] at e
  rw [List.Nodup, List.pairwise_iff_getElem] at h
  apply Classical.byContradiction; intro hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact h j k (by simpa using hj) (by simpa using hk) hl (by simpa using e)
  · exact h k j (by simpa using hk) (by simpa using hj) hl (by simpa using e.symm)

theorem getElem!_mem_toList {A : Array UInt32} {k : Nat} (hk : k < A.size) : A[k]! ∈ A.toList := by
  rw [getElem!_pos A k hk]; exact Array.getElem_mem_toList hk

section Quo
variable {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {u u1 : Solver} {fresh : Lit}
  {qs : Array Quotient} {q : Nat}

/-- The invariant of the loop of the factored quotient before the clause `k` of the quotient `q`: the
  invariant of the dense state extending `u1`, the dividers, no other new binary clauses than the
  dividers and the factored binary clauses before `k`, and the factored clauses before `k` while no
  allocation has failed. -/
structure QuI (Φ : (Nat → Bool) → Prop) (u u1 : Solver) (qs : Array Quotient) (q : Nat) (fresh : Lit)
    (t : Solver) (k : Nat) : Prop where
  di : DI Φ (fun _ => True) 0 false t
  wl : FWL t
  nv : NV t
  fr : AddFr u1 t
  div : ∀ p ≤ q, DBin t fresh (qs[p]!).factor
  bin : ∀ x y, DBin t x y → DBin u1 x y ∨ (x = fresh ∧ ∃ p ≤ q, y = (qs[p]!).factor) ∨
    (y = fresh ∧ ∃ p ≤ q, x = (qs[p]!).factor) ∨
    (x = NOT fresh ∧ ∃ j < k, watchIsBinary (qs[q]!).clauses[j]! = true ∧ y = watchLit (qs[q]!).clauses[j]!) ∨
    (y = NOT fresh ∧ ∃ j < k, watchIsBinary (qs[q]!).clauses[j]! = true ∧ x = watchLit (qs[q]!).clauses[j]!)
  quo : t.outOfResources = false → ∀ j < k, ∃ c, (bv t).InIrrDB c ∧
    ∀ y ∈ c, y = NOT fresh ∨ y ∈ qrest u (qs[q]!).factor (qs[q]!).clauses[j]!

theorem QuI.of_div {t : Solver} (h : DvI Φ u1 qs q fresh t 0) : QuI Φ u u1 qs q fresh t 0 := by
  refine ⟨h.di, h.wl, h.nv, h.fr, fun p hp => h.div p (Nat.zero_le _) hp, fun x y hxy => ?_,
    fun _ j hj => absurd hj (Nat.not_lt_zero _)⟩
  rcases h.bin x y hxy with h1 | ⟨e1, p, -, hp, e2⟩ | ⟨e1, p, -, hp, e2⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨e1, p, hp, e2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e1, p, hp, e2⟩))

/-- A binary clause `(l ∨ o)` of the best quotient: the factored clause `(¬fresh ∨ o)`. -/
theorem ac_quoBin (hO : FrOut Φ0 E Φ u u1 fresh) (hR : RC u u1 qs q fresh)
    (hfv : ∀ p ≤ q, (IDX (qs[p]!).factor).toNat < u.vars.toNat)
    (hquo : ∀ k < (qs[q]!).clauses.size,
      Implied Φ (NOT fresh :: qrest u (qs[q]!).factor (qs[q]!).clauses[k]!))
    {t : Solver} {k : Nat} (hk : k < (qs[q]!).clauses.size) (h : QuI Φ u u1 qs q fresh t k)
    (hb : watchIsBinary (qs[q]!).clauses[k]! = true) :
    QuI Φ u u1 qs q fresh (addFactoredQuotientClause (qs[q]!).factor (NOT fresh) t (qs[q]!).clauses[k]!) (k + 1) := by
  obtain ⟨-, fT, -, -, -, -, fw⟩ := hO.factor hR hfv (Nat.le_refl q)
  generalize hw : (qs[q]!).clauses[k]! = w at hb ⊢
  have e : addFactoredQuotientClause (qs[q]!).factor (NOT fresh) t w = t.newBinaryClause (NOT fresh) (watchLit w) := by
    unfold addFactoredQuotientClause; rw [ite_eq_left hb]
  rw [e]
  have hwm : w ∈ (qs[q]!).clauses.toList := by rw [← hw]; exact getElem!_mem_toList hk
  have hwu1 : w ∈ (u1.watchesOf (qs[q]!).factor).data.toList := by
    rw [fw]; exact hR.mx.mem q (Nat.le_refl q) w hwm
  have hdb : DBin u1 (qs[q]!).factor (watchLit w) := ⟨w, hwu1, hb, rfl⟩
  obtain ⟨-, -, -, hfo, -, -, hno⟩ := hO.fi.di.dbin hdb
  have hqcl : qcl u (qs[q]!).factor w = [(qs[q]!).factor, watchLit w] := by unfold qcl; rw [ite_eq_left hb]
  have ho : (IDX (watchLit w)).toNat < u.vars.toNat :=
    hR.valid q (Nat.le_refl q) k hk _ (by rw [hw, hqcl]; simp)
  have hqr : ∀ y, y ∈ qrest u (qs[q]!).factor w ↔ y = watchLit w := fun y => by
    rw [mem_qrest, hqcl]
    constructor
    · rintro ⟨h1, h2⟩
      rcases List.mem_cons.mp h1 with h1 | h1
      · exact absurd h1 h2
      · simpa using h1
    · rintro rfl; exact ⟨by simp, fun e => hfo e.symm⟩
  have hof : ¬ u1.IsFalse (watchLit w) := fun hf => by
    have hp0 : (dsh u1).propagate = (dsh u1).trailL.length := by
      have h1 : u1.propagate ≤ u1.trailL.length := hO.fi.di.shd.inv.levelOK.propLe
      have h2 : u1.trailL = [] := hO.fi.trail
      show u1.propagate = u1.trailL.length
      rw [h2] at h1 ⊢; simp at h1 ⊢; omega
    exact fT (binComp_of hO.fi.di.shd hO.fi.di.level hp0 ((dsh_bin u1 _ _).mpr hdb) hf)
  obtain ⟨-, xf, -, xn⟩ := hO.freshF
  obtain ⟨-, vf⟩ := hO.validF
  have hvt : t.vars = u1.vars := h.fr.vars
  have hval : ∀ y, u1.ValidLit y → t.ValidLit y := fun y hy => by unfold ValidLit; rw [hvt]; exact hy
  have hnew : ¬ DBin t (NOT fresh) (watchLit w) := by
    intro hb'
    rcases h.bin _ _ hb' with h1 | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨-, j, hj, hjb, e1⟩ | ⟨e1, -⟩
    · have := (hO.dbin_lt h1).1; rw [hO.natN] at this; omega
    · exact NOT_ne' fresh e1
    · exact (hO.ne ho).1 e1
    · have e2 : (qs[q]!).clauses[j]! = (qs[q]!).clauses[k]! := by
        rw [watch_bin_eq _ hjb, hw, watch_bin_eq w hb, ← e1]
      have := getElem!_inj_of_nodup (hR.mx.nodup q (Nat.le_refl q)) (by omega) hk e2
      omega
    · exact (hO.ne ho).2 e1
  have himp : Implied Φ [NOT fresh, watchLit w] := by
    refine implied_sub (hquo k hk) (fun x hx => ?_)
    rw [hw] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · rw [(hqr x).mp hx]; simp
  obtain ⟨D1, W1, N1, F1, -, B1⟩ := addBin_step h.di h.wl h.nv (hval _ vf) (hval _ (hO.valid ho))
    (hO.ne ho).2.symm (by rw [NOT_NOT]; exact (hO.ne ho).1) himp
    (by rw [h.fr.isFalse]; exact xf) (by rw [h.fr.isFalse]; exact hof)
    (by rw [h.fr.nvF]; exact xn) (by rw [h.fr.nvF]; exact hno) hnew
  refine ⟨D1, W1, N1, h.fr.trans F1, fun p hp => F1.dbin (h.div p hp), fun x y hxy => ?_, fun h0 j hj => ?_⟩
  · rcases (B1 x y).mp hxy with h1 | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rcases h.bin x y h1 with h2 | h2 | h2 | ⟨e1, j, hj, hjb, e2⟩ | ⟨e1, j, hj, hjb, e2⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, j, by omega, hjb, e2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e1, j, by omega, hjb, e2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, k, by omega, by rw [hw]; exact hb, by rw [hw]; exact e2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e2, k, by omega, by rw [hw]; exact hb, by rw [hw]; exact e1⟩)))
  · by_cases ej : j < k
    · obtain ⟨c, hc, hcm⟩ := h.quo (F1.oorF h0) j ej
      exact ⟨c, F1.irr hc, hcm⟩
    · have ejk : j = k := by omega
      subst ejk
      refine ⟨[NOT fresh, watchLit w],
        Or.inr ⟨_, _, (bv_bin _ _ _).mpr ((B1 _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩, fun y hy => ?_⟩
      rw [hw]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr ((hqr y).mpr (by simpa using hy))

/-- A large clause `c` of the best quotient: the factored clause `(¬fresh ∨ c \ l)`. -/
theorem ac_quoLarge (hO : FrOut Φ0 E Φ u u1 fresh) (hR : RC u u1 qs q fresh)
    (hfv : ∀ p ≤ q, (IDX (qs[p]!).factor).toNat < u.vars.toNat)
    (hquo : ∀ k < (qs[q]!).clauses.size,
      Implied Φ (NOT fresh :: qrest u (qs[q]!).factor (qs[q]!).clauses[k]!))
    {t : Solver} {k : Nat} (hk : k < (qs[q]!).clauses.size) (h : QuI Φ u u1 qs q fresh t k)
    (hb : watchIsBinary (qs[q]!).clauses[k]! = false) :
    QuI Φ u u1 qs q fresh (addFactoredQuotientClause (qs[q]!).factor (NOT fresh) t (qs[q]!).clauses[k]!) (k + 1) := by
  obtain ⟨-, fT, -, -, -, -, fw⟩ := hO.factor hR hfv (Nat.le_refl q)
  have himpk := hquo k hk
  have hvalk := hR.valid q (Nat.le_refl q) k hk
  generalize hw : (qs[q]!).clauses[k]! = w at hb himpk hvalk ⊢
  generalize hf : (qs[q]!).factor = f at fT fw himpk hvalk ⊢
  have hwm : w ∈ (qs[q]!).clauses.toList := by rw [← hw]; exact getElem!_mem_toList hk
  have hwu1 : w ∈ (u1.watchesOf f).data.toList := by
    rw [fw, ← hf]; exact hR.mx.mem q (Nat.le_refl q) w hwm
  obtain ⟨hl1, hr1, hf1, -⟩ := hO.fi.wl.occ f w hwu1 hb
  generalize hc : watchRef w = c at hl1 hr1 hf1
  have hqcl : qcl u f w = u1.clauseL c := by
    unfold qcl; rw [ite_eq_right (by rw [hb]; simp), hc]; unfold clauseL; rw [hO.arena]
  have htc : t.clauseL c = u1.clauseL c := (h.fr.live c hl1).2.1
  have hqr : qrest u f w = (u1.clauseL c).filter (fun y => y != f) := by unfold qrest; rw [hqcl]
  rw [hqr] at himpk
  rw [hqcl] at hvalk
  obtain ⟨hD3, hDnd, -⟩ := hO.fi.di.live c hl1
  have hcl0 : t.clause.view = [] :=
    List.eq_nil_of_length_eq_zero (by rw [U32Vec.length_view]; exact h.di.shd.clauseEmpty)
  have hCv : (quotientLits t.arena c f 0 (t.clause.push (NOT fresh))).view =
      NOT fresh :: (u1.clauseL c).filter (fun y => y != f) := by
    rw [quotientLits_view, U32Vec.view_push, hcl0, Nat.sub_zero, ← List.range_eq_range', ← htc]
    rfl
  generalize hCd : quotientLits t.arena c f 0 (t.clause.push (NOT fresh)) = C at hCv
  obtain ⟨-, xf, -, xn⟩ := hO.freshF
  obtain ⟨-, vf⟩ := hO.validF
  have hvt : t.vars = u1.vars := h.fr.vars
  have hval : ∀ y, u1.ValidLit y → t.ValidLit y := fun y hy => by unfold ValidLit; rw [hvt]; exact hy
  have hmemF : ∀ y, y ∈ (u1.clauseL c).filter (fun y => y != f) ↔ y ∈ u1.clauseL c ∧ y ≠ f := fun y => by
    rw [List.mem_filter]; simp
  have hlen : ((u1.clauseL c).filter (fun y => y != f)).length = (u1.clauseL c).length - 1 := by
    rw [← List.Nodup.erase_eq_filter hDnd, List.length_erase_of_mem hf1]
  have hDl : (u1.clauseL c).length = (u1.arena.size c).toNat := by unfold clauseL; simp
  have h3 : 3 ≤ C.size := by
    rw [← U32Vec.length_view, hCv, List.length_cons, hlen, hDl]; omega
  have hnd : C.view.Nodup := by
    rw [hCv]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, hDnd.filter _⟩
    exact (hO.ne (hvalk _ ((hmemF _).mp hm).1)).2 rfl
  have hv : ∀ x ∈ C.view, t.ValidLit x := fun x hx => by
    rw [hCv] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hval _ vf
    · exact hval _ (hO.valid (hvalk _ ((hmemF _).mp hx).1))
  have himp : Implied Φ C.view := by rw [hCv]; exact himpk
  have htaut : NoTaut C.view := by
    rw [hCv]
    intro x hx hn
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [NOT_NOT] at hn
      rcases List.mem_cons.mp hn with hn | hn
      · exact NOT_ne' fresh hn.symm
      · exact (hO.ne (hvalk _ ((hmemF _).mp hn).1)).1 rfl
    · rcases List.mem_cons.mp hn with hn | hn
      · have : x = fresh := NOT_inj hn
        exact (hO.ne (hvalk _ ((hmemF _).mp hx).1)).1 this
      · exact hO.fi.di.taut c hl1 x ((hmemF _).mp hx).1 ((hmemF _).mp hn).1
  have hgood : DGoodL t 0 C.view := by
    rw [hCv]
    rcases hO.fi.di.good c hl1 hr1 with ⟨x, hx, hxt⟩ | ⟨x, hx, y, hy, hxy, hnx, hny⟩ | ⟨x, -, p, -, hp⟩
    · have hxf : x ≠ f := fun e => fT (e ▸ hxt)
      exact Or.inl ⟨x, List.mem_cons_of_mem _ ((hmemF _).mpr ⟨hx, hxf⟩), (h.fr.isTrue x).mpr hxt⟩
    · have key : ∃ z ∈ u1.clauseL c, z ≠ f ∧ ¬ u1.IsFalse z := by
        by_cases ex : x = f
        · exact ⟨y, hy, fun e => hxy (ex.trans e.symm), hny⟩
        · exact ⟨x, hx, ex, hnx⟩
      obtain ⟨z, hz, hzf, hzn⟩ := key
      refine Or.inr (Or.inl ⟨NOT fresh, List.mem_cons_self .., z,
        List.mem_cons_of_mem _ ((hmemF _).mpr ⟨hz, hzf⟩), (hO.ne (hvalk _ hz)).2.symm,
        by rw [h.fr.isFalse]; exact xf, by rw [h.fr.isFalse]; exact hzn⟩)
    · rw [hO.fi.trail] at hp; simp at hp
  have hact : ∀ x ∈ C.view, nvF t.flags t.asg (IDX x).toNat = false := fun x hx => by
    rw [h.fr.nvF]
    rw [hCv] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact xn
    · exact hO.fi.nv c hl1 x ((hmemF _).mp hx).1
  obtain ⟨rr, T, eT, D1, W1, N1, F1, B1, I1⟩ := addLarge_step h.di h.wl h.nv h3 hnd hv himp htaut hgood hact
  have e : addFactoredQuotientClause f (NOT fresh) t w = { T with clause := C.clear } := by
    unfold addFactoredQuotientClause
    rw [ite_eq_right (by rw [hb]; simp)]
    dsimp only
    rw [hc, hCd, eT]
  rw [e]
  refine ⟨D1.setClause C.clear (clear_size C), ⟨W1.nodup, W1.occ⟩, N1,
    (h.fr.trans F1).trans (AddFr.setClause T _), fun p hp => F1.dbin (h.div p hp), fun x y hxy => ?_,
    fun h0 j hj => ?_⟩
  · rcases h.bin x y ((B1 x y).mp hxy) with h2 | h2 | h2 | ⟨e1, j, hj, hjb, e2⟩ | ⟨e1, j, hj, hjb, e2⟩
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, j, by omega, hjb, e2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e1, j, by omega, hjb, e2⟩)))
  · by_cases ej : j < k
    · obtain ⟨c', hc', hcm⟩ := h.quo (F1.oorF h0) j ej
      exact ⟨c', F1.irr hc', hcm⟩
    · have ejk : j = k := by omega
      subst ejk
      refine ⟨C.view, I1 h0, fun y hy => ?_⟩
      rw [hw, hf, hqr]
      rw [hCv] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr hy

/-- One clause of the factored quotient (`add_factored_quotient`). -/
theorem ac_quo (hO : FrOut Φ0 E Φ u u1 fresh) (hR : RC u u1 qs q fresh)
    (hfv : ∀ p ≤ q, (IDX (qs[p]!).factor).toNat < u.vars.toNat)
    (hquo : ∀ k < (qs[q]!).clauses.size,
      Implied Φ (NOT fresh :: qrest u (qs[q]!).factor (qs[q]!).clauses[k]!))
    {t : Solver} {k : Nat} (hk : k < (qs[q]!).clauses.size) (h : QuI Φ u u1 qs q fresh t k) :
    QuI Φ u u1 qs q fresh (addFactoredQuotientClause (qs[q]!).factor (NOT fresh) t (qs[q]!).clauses[k]!) (k + 1) := by
  cases hb : watchIsBinary (qs[q]!).clauses[k]!
  · exact ac_quoLarge hO hR hfv hquo hk h hb
  · exact ac_quoBin hO hR hfv hquo hk h hb

/-- The loop of the factored quotient over the clauses from `k`. -/
theorem ac_quoLoop (hO : FrOut Φ0 E Φ u u1 fresh) (hR : RC u u1 qs q fresh)
    (hfv : ∀ p ≤ q, (IDX (qs[p]!).factor).toNat < u.vars.toNat)
    (hquo : ∀ k < (qs[q]!).clauses.size,
      Implied Φ (NOT fresh :: qrest u (qs[q]!).factor (qs[q]!).clauses[k]!)) :
    ∀ (L : List UInt32) (k : Nat) (t : Solver), (qs[q]!).clauses.toList.drop k = L → k ≤ (qs[q]!).clauses.size →
      QuI Φ u u1 qs q fresh t k →
      QuI Φ u u1 qs q fresh (L.foldl (addFactoredQuotientClause (qs[q]!).factor (NOT fresh)) t)
        (qs[q]!).clauses.size
  | [], k, t, hd, hk, h => by
    have : (qs[q]!).clauses.size ≤ k := by
      have := congrArg List.length hd; simp at this; omega
    have e : k = (qs[q]!).clauses.size := by omega
    subst e; exact h
  | w :: L, k, t, hd, _, h => by
    obtain ⟨hlt, hget⟩ := drop_get hd 0 (by simp)
    have hw : (qs[q]!).clauses[k]! = w := by simpa using hget
    have hd' : (qs[q]!).clauses.toList.drop (k + 1) = L := by
      have := List.drop_drop (i := 1) (j := k) (l := (qs[q]!).clauses.toList)
      rw [hd] at this; simpa using this.symm
    rw [List.foldl_cons]
    have hs := ac_quo hO hR hfv hquo (by simpa using hlt) h
    rw [hw] at hs
    exact ac_quoLoop hO hR hfv hquo L (k + 1) _ hd' (by simp at hlt; omega) hs

end Quo

/-! ### The new clauses of `apply_factoring` -/

/-- The new clauses of `apply_factoring` (`addClauses`) after the fresh literal: the dividers of all
  quotients of the matrix and the factored quotient (while no allocation failed), with the clauses of
  the matrix still to delete. The factors are literals of the variables of `u` (`Mx.factor_valid`). -/
theorem addClauses_dk {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {u u1 : Solver}
    {qs : Array Quotient} {q : Nat} {fresh : Lit} (hO : FrOut Φ0 E Φ u u1 fresh) (hR : RC u u1 qs q fresh)
    (hfv : ∀ p ≤ q, (IDX (qs[p]!).factor).toNat < u.vars.toNat)
    (hdiv : ∀ p ≤ q, Implied Φ [fresh, (qs[p]!).factor])
    (hquo : ∀ k < (qs[q]!).clauses.size, Implied Φ (NOT fresh :: qrest u (qs[q]!).factor (qs[q]!).clauses[k]!)) :
    DK E Φ u u1 qs q fresh ((INC! u1 factored).addClauses qs q fresh) q 0 := by
  have hD := ac_divLoop hO hR hfv hdiv q (Nat.le_refl _) _ (ac_divInit hO)
  unfold addClauses addFactoredQuotient
  dsimp only
  generalize downFrom qs (fun s p => s.addFactoredDivider p.factor fresh) q (INC! u1 factored) = t0 at hD
  rw [← Array.foldl_toList]
  have h := ac_quoLoop hO hR hfv hquo (qs[q]!).clauses.toList 0 t0 (by simp) (Nat.zero_le _) (QuI.of_div (u := u) hD)
  generalize List.foldl (addFactoredQuotientClause (qs[q]!).factor (NOT fresh)) t0 (qs[q]!).clauses.toList = T at h
  refine ⟨Nat.le_refl _, Nat.zero_le _, h.di, h.wl, h.nv, by rw [h.fr.trail]; exact hO.fi.trail,
    fun h0 => (hO.fi.cov (h.fr.oorF h0)).trans h.fr.tRel.covRel, h.fr.asg, h.fr.vars, h.fr.marks, h.fr.act,
    h.div, h.quo, fun p hp k hk _ => ?_⟩
  obtain ⟨-, -, -, -, -, -, fw⟩ := hO.factor hR hfv hp
  have hk' : k < (qs[p]!).clauses.size := by rw [hR.mx.size p hp]; exact hk
  have hwu1 : (qs[p]!).clauses[k]! ∈ (u1.watchesOf (qs[p]!).factor).data.toList := by
    rw [fw]; exact hR.mx.mem p hp _ (getElem!_mem_toList hk')
  refine ⟨h.fr.grow _ _ hwu1, ?_⟩
  unfold qcl
  split
  · rfl
  · rename_i hb
    have hb' : watchIsBinary (qs[p]!).clauses[k]! = false := by simpa using hb
    obtain ⟨hl1, -, -, -⟩ := hO.fi.wl.occ _ _ hwu1 hb'
    rw [(h.fr.live _ hl1).2.1]
    unfold clauseL; rw [hO.arena]

end Solver
end LeanKissat
