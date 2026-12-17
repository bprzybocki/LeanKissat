import LeanKissat.Proofs.FastelTailCov

/-!
# New clauses and the view of fast elimination

Adding an irredundant clause in dense mode (`new_clause` with `watching = false`) pushes watches on
the lists of its literals only. When its literals are not eliminated, it commutes with the view
(`fv_newClause`), and it keeps the lists of the other literals (`newClause_wother`).
-/

namespace LeanKissat
namespace Solver

section FastelNew

theorem fvL_push (fl : U32Vec) (ws : WVec) (w : UInt32) (h : keepW fl w = true) :
    fvL fl (ws.push w) = (fvL fl ws).push w := by
  unfold fvL WVec.push
  congr 1
  apply Array.ext'
  simp [h]

theorem fvW_modify (s : Solver) (l : Nat) (f : WVec → WVec)
    (hf : l < 2 * s.vars.toNat → ∀ ws, fvL s.flags (f ws) = f (fvL s.flags ws)) :
    fvW { s with watches := s.watches.modify l f } = (fvW s).modify l f := by
  unfold fvW
  dsimp only
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_mapIdx]
    rw [Array.getElem_modify, Array.getElem_modify]
    simp only [Array.getElem_mapIdx]
    by_cases hi : l = i
    · subst hi
      rw [ite_eq_left rfl, ite_eq_left rfl]
      split
      · rename_i h; exact hf h _
      · rfl
    · rw [ite_eq_right hi, ite_eq_right hi]

theorem fv_modifyWatches (s : Solver) (l : Lit) (f : WVec → WVec)
    (hf : l.toNat < 2 * s.vars.toNat → ∀ ws, fvL s.flags (f ws) = f (fvL s.flags ws)) :
    fv (s.modifyWatches l f) = (fv s).modifyWatches l f := by
  unfold fv setW modifyWatches
  dsimp only
  rw [fvW_modify s l.toNat f hf]

theorem keepW_binary (fl : U32Vec) (b : Lit) (hb : b.toNat < 2 ^ 31) (he : elimF fl (IDX b).toNat = false) :
    keepW fl (binaryWatch b) = true := by
  unfold keepW; rw [binary_is_binary b hb, watchLit_binary b hb, he]; rfl

theorem fv_watchBinary (s : Solver) (a b : Lit) (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31)
    (hea : elimF s.flags (IDX a).toNat = false) (heb : elimF s.flags (IDX b).toNat = false) :
    fv (s.watchBinary a b) = (fv s).watchBinary a b := by
  unfold watchBinary watchOther
  rw [fv_modifyWatches (s.modifyWatches a (·.push (binaryWatch b))) b _
      (fun _ ws => fvL_push _ ws _ (keepW_binary _ a ha hea)),
    fv_modifyWatches s a _ (fun _ ws => fvL_push _ ws _ (keepW_binary _ b hb heb))]

theorem markAddedLiteral_setW (s : Solver) (l : Lit) (W : Array WVec) :
    (setW s W).markAddedLiteral l = setW (s.markAddedLiteral l) W := by
  rw [markAddedLiteral_shape' (setW s W), markAddedLiteral_shape' s]; rfl

theorem elimF_markAddedLiteral (s : Solver) (l : Lit) (v : Nat) :
    elimF (s.markAddedLiteral l).flags v = elimF s.flags v :=
  elimF_of_fxS (fxS_markAddedLiteral s l) v

theorem fv_markAddedLiteral (s : Solver) (l : Lit) : fv (s.markAddedLiteral l) = (fv s).markAddedLiteral l :=
  fv_comm (f := fun t => t.markAddedLiteral l) (fun W => markAddedLiteral_setW s l W)
    (elimF_markAddedLiteral s l) (by rw [markAddedLiteral_shape'])

theorem fv_markAddedLiterals (L : List Lit) : ∀ s : Solver,
    fv (L.foldl markAddedLiteral s) = L.foldl markAddedLiteral (fv s) := by
  induction L with
  | nil => intro s; rfl
  | cons y L ih => intro s; rw [List.foldl_cons, List.foldl_cons, ih, fv_markAddedLiteral]

theorem fv_incClause (s : Solver) (o r b : Bool) : fv (s.incClause o r b) = (fv s).incClause o r b := rfl

theorem fv_newBinaryClauseAux (s : Solver) (a b : Lit) (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31)
    (hea : elimF s.flags (IDX a).toNat = false) (heb : elimF s.flags (IDX b).toNat = false) :
    fv (s.newBinaryClauseAux false true a b) = (fv s).newBinaryClauseAux false true a b := by
  unfold newBinaryClauseAux
  simp only [ite_true]
  rw [fv_incClause, fv_markAddedLiteral, fv_markAddedLiteral, fv_watchBinary s a b ha hb hea heb]

theorem fvW_foldl_cwStep (s : Solver) (a : Arena) (r : Ref) :
    ∀ (L : List Nat) (W : Array WVec),
      fvW { s with watches := L.foldl (cwStep a r) W } = L.foldl (cwStep a r) (fvW { s with watches := W })
  | [], W => rfl
  | i :: L, W => by
    rw [List.foldl_cons, List.foldl_cons, fvW_foldl_cwStep s a r L]
    congr 1
    unfold cwStep
    exact fvW_modify { s with watches := W } _ _ (fun _ ws => fvL_push _ ws _ (keepW_large (largeWatch_not_binary r)))

theorem fv_connectClause (s : Solver) (r : Ref) : fv (s.connectClause r) = (fv s).connectClause r := by
  rw [connectClause_eq, connectClause_eq]
  unfold fv setW
  dsimp only
  rw [fvW_foldl_cwStep s s.arena r]

theorem fv_newLargeClause (s : Solver) (lits : U32Vec) (hw : s.watching = false) :
    (s.newLargeClause false false 0 lits).1 = ((fv s).newLargeClause false false 0 lits).1 ∧
    fv (s.newLargeClause false false 0 lits).2 = ((fv s).newLargeClause false false 0 lits).2 := by
  have hw' : (fv s).watching = false := hw
  rcases ha : s.arena.allocate false 0 lits with ⟨_ | r, b⟩
  · have ha' : (fv s).arena.allocate false 0 lits = (none, b) := ha
    rw [newLargeClause_none_dense s lits ha, newLargeClause_none_dense (fv s) lits ha']
    exact ⟨rfl, rfl⟩
  · have ha' : (fv s).arena.allocate false 0 lits = (some r, b) := ha
    rw [newLargeClause_dense s lits ha hw, newLargeClause_dense (fv s) lits ha' hw']
    refine ⟨rfl, ?_⟩
    rw [fv_incClause]
    congr 1
    show { fv ((({ s with arena := b } : Solver).connectClause r).markAddedLiterals lits.toArray) with
      lastIrredundant := r } = _
    unfold markAddedLiterals
    rw [← Array.foldl_toList, ← Array.foldl_toList, fv_markAddedLiterals, fv_connectClause]
    rfl

theorem fv_newClause (s : Solver) (lits : U32Vec) (hw : s.watching = false)
    (h2 : lits.size = 2 → (lits.get! 0).toNat < 2 ^ 31 ∧ (lits.get! 1).toNat < 2 ^ 31 ∧
      elimF s.flags (IDX (lits.get! 0)).toNat = false ∧ elimF s.flags (IDX (lits.get! 1)).toNat = false) :
    (s.newClause false false 0 lits).1 = ((fv s).newClause false false 0 lits).1 ∧
    fv (s.newClause false false 0 lits).2 = ((fv s).newClause false false 0 lits).2 := by
  by_cases e : lits.size = 2
  · have hT : (lits.size == 2) = true := by simp [e]
    have E1 : ∀ t : Solver, t.newClause false false 0 lits =
        (INVALID_REF, t.newBinaryClauseAux false true (lits.get! 0) (lits.get! 1)) := fun t => by
      unfold newClause; rw [ite_eq_left hT]
    rw [E1, E1]
    obtain ⟨a1, a2, a3, a4⟩ := h2 e
    exact ⟨rfl, fv_newBinaryClauseAux s _ _ a1 a2 a3 a4⟩
  · have hF : ¬ (lits.size == 2) = true := by simp [e]
    have E1 : ∀ t : Solver, t.newClause false false 0 lits = t.newLargeClause false false 0 lits := fun t => by
      unfold newClause; rw [ite_eq_right hF]
    rw [E1, E1]
    exact fv_newLargeClause s lits hw

/-! ### The lists of the other literals -/

theorem modify_get_ne' (A : Array WVec) (i j : Nat) (f : WVec → WVec) (h : i ≠ j) :
    (A.modify i f)[j]! = A[j]! := modify_get_ne A i j f (Ne.symm h)

theorem foldl_cwStep_other (a : Arena) (r : Ref) (l : Nat) :
    ∀ (L : List Nat) (W : Array WVec), (∀ i ∈ L, (a.lit r i).toNat ≠ l) →
      (L.foldl (cwStep a r) W)[l]! = W[l]!
  | [], W, _ => rfl
  | i :: L, W, h => by
    rw [List.foldl_cons, foldl_cwStep_other a r l L _ (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    exact modify_get_ne' W _ _ _ (h i (List.mem_cons_self ..))


theorem markAddedLiterals_watches (L : List Lit) : ∀ s : Solver, (L.foldl markAddedLiteral s).watches = s.watches := by
  induction L with
  | nil => intro s; rfl
  | cons y L ih => intro s; rw [List.foldl_cons, ih, markAddedLiteral_watches]

theorem markAddedLiterals_asg (L : List Lit) : ∀ s : Solver, (L.foldl markAddedLiteral s).asg = s.asg := by
  induction L with
  | nil => intro s; rfl
  | cons y L ih => intro s; rw [List.foldl_cons, ih, markAddedLiteral_asg]

theorem newBinaryClauseAux_watches (s : Solver) (a b : Lit) :
    (s.newBinaryClauseAux false true a b).watches = (s.watchBinary a b).watches := by
  unfold newBinaryClauseAux
  simp only [ite_true]
  show ((((s.watchBinary a b).markAddedLiteral a).markAddedLiteral b)).watches = _
  rw [markAddedLiteral_watches, markAddedLiteral_watches]

theorem newBinaryClauseAux_asg (s : Solver) (a b : Lit) :
    (s.newBinaryClauseAux false true a b).asg = s.asg := by
  unfold newBinaryClauseAux
  simp only [ite_true]
  show ((((s.watchBinary a b).markAddedLiteral a).markAddedLiteral b)).asg = _
  rw [markAddedLiteral_asg, markAddedLiteral_asg]; rfl

theorem newClause_bin_eq {lits : U32Vec} (e : lits.size = 2) (t : Solver) :
    t.newClause false false 0 lits = (INVALID_REF, t.newBinaryClauseAux false true (lits.get! 0) (lits.get! 1)) := by
  unfold newClause; rw [ite_eq_left (show (lits.size == 2) = true by simp [e])]

theorem newClause_large_eq {lits : U32Vec} (e : ¬ lits.size = 2) (t : Solver) :
    t.newClause false false 0 lits = t.newLargeClause false false 0 lits := by
  unfold newClause; rw [ite_eq_right (show ¬ (lits.size == 2) = true by simp [e])]

/-- In dense mode a new clause pushes watches only on the lists of its literals. -/
theorem newClause_watchesOf_other (t : Solver) (lits : U32Vec) (hl : t.arena.Layout) (hw : t.watching = false)
    (l : Lit) (hne : ∀ y ∈ lits.view, y ≠ l) :
    (t.newClause false false 0 lits).2.watchesOf l = t.watchesOf l := by
  have hne' : ∀ i, i < lits.size → (lits.get! i).toNat ≠ l.toNat := fun i hi e =>
    hne _ (U32Vec.get!_mem_view lits i hi) (UInt32.toNat_inj.mp e)
  by_cases e : lits.size = 2
  · rw [newClause_bin_eq e]
    show (t.newBinaryClauseAux false true (lits.get! 0) (lits.get! 1)).watches[l.toNat]! = t.watches[l.toNat]!
    rw [newBinaryClauseAux_watches]
    unfold watchBinary watchOther modifyWatches
    dsimp only
    rw [modify_get_ne' _ _ _ _ (hne' 1 (by omega)), modify_get_ne' _ _ _ _ (hne' 0 (by omega))]
  · rw [newClause_large_eq e]
    rcases ha : t.arena.allocate false 0 lits with ⟨_ | r, b⟩
    · rw [newLargeClause_none_dense t lits ha]; rfl
    · rw [newLargeClause_dense t lits ha hw]
      show ((((({ t with arena := b } : Solver).connectClause r).markAddedLiterals lits.toArray)).watches)[l.toNat]! =
        t.watches[l.toNat]!
      unfold markAddedLiterals
      rw [← Array.foldl_toList, markAddedLiterals_watches, connectClause_eq]
      dsimp only
      have A := Arena.allocate_alloc hl ha
      apply foldl_cwStep_other
      intro i hi
      rw [List.mem_range, A.size, UInt32.toNat_ofNat'] at hi
      have hi' : i < lits.size := Nat.lt_of_lt_of_le hi (Nat.mod_le _ _)
      rw [A.lit i hi']
      exact hne' i hi'

theorem newClause_asg (t : Solver) (lits : U32Vec) (hw : t.watching = false) :
    (t.newClause false false 0 lits).2.asg = t.asg := by
  by_cases e : lits.size = 2
  · rw [newClause_bin_eq e]
    exact newBinaryClauseAux_asg t _ _
  · rw [newClause_large_eq e]
    rcases ha : t.arena.allocate false 0 lits with ⟨_ | r, b⟩
    · rw [newLargeClause_none_dense t lits ha]
    · rw [newLargeClause_dense t lits ha hw]
      show ((((({ t with arena := b } : Solver).connectClause r).markAddedLiterals lits.toArray)).asg) = t.asg
      unfold markAddedLiterals
      rw [← Array.foldl_toList, markAddedLiterals_asg, connectClause_eq]

theorem newClause_flags (t : Solver) (lits : U32Vec) (hw : t.watching = false) :
    actF (t.newClause false false 0 lits).2.flags = actF t.flags ∧
    fxS (t.newClause false false 0 lits).2.flags = fxS t.flags := by
  by_cases e : lits.size = 2
  · rw [newClause_bin_eq e]
    exact ⟨actF_newBinaryClauseAux t _ _ _ _, fxS_newBinaryClauseAux t _ _ _ _⟩
  · rw [newClause_large_eq e]
    rcases ha : t.arena.allocate false 0 lits with ⟨_ | r, b⟩
    · rw [newLargeClause_none_dense t lits ha]; exact ⟨rfl, rfl⟩
    · rw [newLargeClause_dense t lits ha hw]
      show actF ((((({ t with arena := b } : Solver).connectClause r).markAddedLiterals lits.toArray)).flags) = _ ∧
        fxS ((((({ t with arena := b } : Solver).connectClause r).markAddedLiterals lits.toArray)).flags) = _
      unfold markAddedLiterals
      rw [← Array.foldl_toList, actF_markAddedLiterals, fxS_markAddedLiterals, connectClause_eq]
      exact ⟨rfl, rfl⟩

theorem newBinaryClauseAux_mk (s : Solver) (a b : Lit) (m : ByteArray) :
    ({ s with marks := m } : Solver).newBinaryClauseAux false true a b =
      { s.newBinaryClauseAux false true a b with marks := m } := by
  unfold newBinaryClauseAux; split <;> rfl

theorem markAddedLiterals_mk (m : ByteArray) : ∀ (L : List Lit) (s : Solver),
    L.foldl markAddedLiteral ({ s with marks := m } : Solver) = { L.foldl markAddedLiteral s with marks := m } := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons x L ih => intro s; simp only [List.foldl_cons]; rw [← ih]; rfl

theorem newClause_mk (t : Solver) (lits : U32Vec) (hw : t.watching = false) (m : ByteArray) :
    ({ t with marks := m } : Solver).newClause false false 0 lits =
      ((t.newClause false false 0 lits).1, { (t.newClause false false 0 lits).2 with marks := m }) := by
  by_cases e : lits.size = 2
  · rw [newClause_bin_eq e, newClause_bin_eq e, newBinaryClauseAux_mk]
  · rw [newClause_large_eq e, newClause_large_eq e]
    rcases ha : t.arena.allocate false 0 lits with ⟨_ | r, b⟩
    · have ha' : ({ t with marks := m } : Solver).arena.allocate false 0 lits = (none, b) := ha
      rw [newLargeClause_none_dense t lits ha, newLargeClause_none_dense _ lits ha']
    · have ha' : ({ t with marks := m } : Solver).arena.allocate false 0 lits = (some r, b) := ha
      rw [newLargeClause_dense t lits ha hw, newLargeClause_dense _ lits ha' hw]
      dsimp only
      have e1 : ({ ({ t with marks := m } : Solver) with arena := b } : Solver).connectClause r =
          { ({ t with arena := b } : Solver).connectClause r with marks := m } := by
        rw [connectClause_eq, connectClause_eq]
      rw [e1]
      generalize ({ t with arena := b } : Solver).connectClause r = U
      have e2 : ({ U with marks := m } : Solver).markAddedLiterals lits.toArray =
          { U.markAddedLiterals lits.toArray with marks := m } := by
        unfold markAddedLiterals; rw [← Array.foldl_toList, ← Array.foldl_toList]; exact markAddedLiterals_mk m _ U
      rw [e2]
      rfl


theorem markAddedLiterals_arena (L : List Lit) : ∀ s : Solver, (L.foldl markAddedLiteral s).arena = s.arena := by
  induction L with
  | nil => intro s; rfl
  | cons y L ih => intro s; rw [List.foldl_cons, ih, markAddedLiteral_arena]

theorem newBinaryClauseAux_arena (s : Solver) (a b : Lit) :
    (s.newBinaryClauseAux false true a b).arena = s.arena := by
  unfold newBinaryClauseAux
  simp only [ite_true]
  show ((((s.watchBinary a b).markAddedLiteral a).markAddedLiteral b)).arena = _
  rw [markAddedLiteral_arena, markAddedLiteral_arena]; rfl

/-- The clause that is new in the arena after `new_clause` has the literals added. -/
theorem newClause_newref (t : Solver) (lits : U32Vec) (hl : t.arena.Layout) (hw : t.watching = false)
    (hn : lits.size < 2 ^ 32) :
    ∀ r ∈ (t.newClause false false 0 lits).2.refsL, r ∉ t.refsL →
      (t.newClause false false 0 lits).2.clauseL r = lits.view := by
  by_cases e : lits.size = 2
  · rw [newClause_bin_eq e]
    intro r hr hn'
    exfalso; apply hn'
    have := newBinaryClauseAux_arena t (lits.get! 0) (lits.get! 1)
    unfold refsL at hr ⊢; rw [this] at hr; exact hr
  · rw [newClause_large_eq e]
    rcases ha : t.arena.allocate false 0 lits with ⟨_ | r', b⟩
    · rw [newLargeClause_none_dense t lits ha]
      intro r hr hn'
      exfalso; apply hn'
      unfold refsL at hr ⊢; rw [allocate_none_eq ha] at hr; exact hr
    · obtain ⟨hA, -, hch⟩ := Arena.allocate_layout hl ha hn
      have harena : (t.newLargeClause false false 0 lits).2.arena = b := by
        rw [newLargeClause_dense t lits ha hw]
        show ((((({ t with arena := b } : Solver).connectClause r').markAddedLiterals lits.toArray)).arena) = b
        unfold markAddedLiterals
        rw [← Array.foldl_toList, markAddedLiterals_arena, connectClause_eq]
      intro r hr hn'
      unfold refsL at hr; rw [harena, hch] at hr
      rcases List.mem_append.mp hr with h1 | h1
      · exact absurd h1 hn'
      · rw [List.mem_singleton] at h1; subst h1
        rw [clauseL_eq_litsL, harena]; exact hA.litsL_new hn

end FastelNew

end Solver
end LeanKissat
