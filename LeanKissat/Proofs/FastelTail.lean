import LeanKissat.Proofs.FastelOcc

/-!
# Eliminating the pivot in fast elimination

`do_fast_eliminate` marks the pivot eliminated, then deletes its clauses and pushes them on the
extension stack (`fast_delete_and_weaken_clauses`), without disconnecting the binary watches of the
other literals (the view drops them). The deletion loops simulate the weakening loops of bounded
variable elimination without pushes (`fdw_sim`), so the view of the result is the state of
`weaken_clauses` with the pivot marked eliminated, up to the flags, the statistics, the schedule and
the watch lists (`fdwTail_eq`).
-/

namespace LeanKissat
namespace Solver

section Tail
variable {Φ : (Nat → Bool) → Prop}

/-! ### The deletion loops simulate the weakening loops -/

/-- `A` and `B` agree on the fields read by the deletion loops. -/
structure TR (A B : Solver) : Prop where
  arena : A.arena = B.arena
  vals : A.asg.values = B.asg.values
  exp : A.exportMap = B.exportMap

theorem TR.value {A B : Solver} (h : TR A B) (l : Lit) : A.value l = B.value l := by
  show A.asg.values.get! l.toNat = B.asg.values.get! l.toNat
  rw [h.vals]

theorem TR.expLit {A B : Solver} (h : TR A B) (l : Lit) : A.exportLiteral l = B.exportLiteral l := by
  unfold exportLiteral; rw [h.exp]

theorem TR.hasTrueLitN {A B : Solver} (hT : TR A B) (c : Ref) : ∀ n i, (B.arena.size c).toNat - i = n →
    A.hasTrueLit c i = B.hasTrueLit c i := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have h : ¬ i < (B.arena.size c).toNat := by omega
    rw [hasTrueLit.eq_1 A c i, hasTrueLit.eq_1 B c i, hT.arena, ite_eq_right h, ite_eq_right h]
  | succ n ih =>
    intro i hi
    rw [hasTrueLit.eq_1 A c i, hasTrueLit.eq_1 B c i, hT.arena, hT.value, ih (i + 1) (by omega)]

theorem TR.hasTrueLit {A B : Solver} (hT : TR A B) (c : Ref) (i : Nat) : A.hasTrueLit c i = B.hasTrueLit c i :=
  hT.hasTrueLitN c _ i rfl

theorem TR.pcIeq {A B : Solver} (h : TR A B) (o : Lit) : pcI A o = pcI B o := by
  unfold pcI; rw [h.value, h.expLit]

theorem TR.ecleq {A B : Solver} (h : TR A B) (lit : Lit) (w : UInt32) : ecl A lit w = ecl B lit w := by
  have e : pcI A = pcI B := funext h.pcIeq
  unfold ecl; rw [h.arena, e]

/-- `t'` is `t` with another arena, other flags (with the same `active`, `fixed` and `eliminated`
  bits), statistics and extension stack. -/
def AFS (t' t : Solver) : Prop :=
  ∃ a f st E, t' = { t with arena := a, flags := f, stats := st, extend := E } ∧ actF f = actF t.flags ∧
    fxS f = fxS t.flags

theorem AFS.refl (t : Solver) : AFS t t := ⟨t.arena, t.flags, t.stats, t.extend, rfl, rfl, rfl⟩

theorem AFS.trans {a b c : Solver} (h1 : AFS a b) (h2 : AFS b c) : AFS a c := by
  obtain ⟨a1, f1, s1, E1, rfl, e1, e2⟩ := h1
  obtain ⟨a2, f2, s2, E2, rfl, e3, e4⟩ := h2
  exact ⟨a1, f1, s1, E1, rfl, e1.trans e3, e2.trans e4⟩

theorem AFS.of_fs {a b : Solver} (h : FSOnly a b) : AFS a b := by
  obtain ⟨f, st, rfl, e1, e2⟩ := h
  exact ⟨b.arena, f, st, b.extend, rfl, e1, e2⟩

theorem AFS.setE (t : Solver) (E : Array Extension) : AFS (setE t E) t := ⟨t.arena, t.flags, t.stats, E, rfl, rfl, rfl⟩

theorem AFS.mcg (t : Solver) (r : Ref) : AFS (t.markClauseAsGarbage r) t :=
  ⟨_, _, _, t.extend, markClauseAsGarbage_shape t r, actF_markClauseAsGarbage t r, markClauseAsGarbage_fxS t r⟩

theorem AFS.asg {a b : Solver} (h : AFS a b) : a.asg = b.asg := by obtain ⟨_, _, _, _, rfl, -, -⟩ := h; rfl

theorem AFS.exportMap {a b : Solver} (h : AFS a b) : a.exportMap = b.exportMap := by
  obtain ⟨_, _, _, _, rfl, -, -⟩ := h; rfl

theorem AFS.watches {a b : Solver} (h : AFS a b) : a.watches = b.watches := by
  obtain ⟨_, _, _, _, rfl, -, -⟩ := h; rfl

theorem AFS.actF {a b : Solver} (h : AFS a b) : actF a.flags = actF b.flags := by
  obtain ⟨_, _, _, _, rfl, e, -⟩ := h; exact e

theorem AFS.fxS {a b : Solver} (h : AFS a b) : fxS a.flags = fxS b.flags := by
  obtain ⟨_, _, _, _, rfl, -, e⟩ := h; exact e

/-- `t'` is `t` with another arena, other flags (with the same `active`, `fixed` and `eliminated`
  bits), statistics, schedule and watch lists (of the same number). -/
def BFS (t' t : Solver) : Prop :=
  ∃ a f st hp W, t' = { t with arena := a, flags := f, stats := st, schedule := hp, watches := W } ∧
    actF f = actF t.flags ∧ fxS f = fxS t.flags ∧ W.size = t.watches.size

theorem BFS.refl (t : Solver) : BFS t t :=
  ⟨t.arena, t.flags, t.stats, t.schedule, t.watches, rfl, rfl, rfl, rfl⟩

theorem BFS.trans {a b c : Solver} (h1 : BFS a b) (h2 : BFS b c) : BFS a c := by
  obtain ⟨a1, f1, s1, p1, W1, rfl, e1, e2, e5⟩ := h1
  obtain ⟨a2, f2, s2, p2, W2, rfl, e3, e4, e6⟩ := h2
  exact ⟨a1, f1, s1, p1, W1, rfl, e1.trans e3, e2.trans e4, e5.trans e6⟩

theorem BFS.asg {a b : Solver} (h : BFS a b) : a.asg = b.asg := by obtain ⟨_, _, _, _, _, rfl, -⟩ := h; rfl

theorem BFS.exportMap {a b : Solver} (h : BFS a b) : a.exportMap = b.exportMap := by
  obtain ⟨_, _, _, _, _, rfl, -⟩ := h; rfl

theorem BFS.modifyWatches (t : Solver) (l : Lit) (f : WVec → WVec) : BFS (t.modifyWatches l f) t :=
  ⟨t.arena, t.flags, t.stats, t.schedule, _, rfl, rfl, rfl, by simp⟩

theorem BFS.eliminateBinary (t : Solver) (a b : Lit) : BFS (t.eliminateBinary a b) t := by
  obtain ⟨F, St, H, hsh, e1, e2⟩ := eliminateBinary_shape t a b
  exact ⟨t.arena, F, St, H, _, hsh, e1, e2, by simp⟩

theorem BFS.eliminateClause (t : Solver) (c : Ref) (l : Lit) : BFS (t.eliminateClause c l) t := by
  obtain ⟨hp, hS⟩ := updateAfterRemovingClause_sched (t.markClauseAsGarbage c) c l
  have hE : t.eliminateClause c l = { t.markClauseAsGarbage c with schedule := hp } := hS
  refine ⟨t.arena.setGarbage c true, (t.markClauseAsGarbage c).flags, (t.markClauseAsGarbage c).stats, hp, t.watches, ?_,
    actF_markClauseAsGarbage t c, markClauseAsGarbage_fxS t c, rfl⟩
  rw [hE, markClauseAsGarbage_shape t c]

theorem TR.step {A B A' B' : Solver} (h : TR A B) (hA : AFS A' A) (hB : BFS B' B) (ha : A'.arena = B'.arena) :
    TR A' B' :=
  ⟨ha, by rw [hA.asg, hB.asg, h.vals], by rw [hA.exportMap, hB.exportMap, h.exp]⟩

theorem weakenBinary_eq (s : Solver) (lit o : Lit) :
    s.weakenBinary lit o = setE s ⟨s.extend.toList ++ eblock (s.exportLiteral lit) (pcI s o)⟩ :=
  weakenBinary_setE s s.extend lit o

theorem weakenClause_eq (s : Solver) (lit : Lit) (c : Ref) :
    s.weakenClause lit c = setE s ⟨s.extend.toList ++ eblock (s.exportLiteral lit)
      (((s.arena.lits c).toList.filter (fun o => lit != o)).flatMap (pcI s))⟩ :=
  weakenClause_setE s s.extend lit c

theorem fdwLoop_afs (lit : Lit) (ws : WVec) : ∀ m p s, ws.size - p = m →
    AFS (fastDeleteAndWeakenLoop lit ws p s) s := by
  intro m
  induction m with
  | zero =>
    intro p s hm
    rw [fastDeleteAndWeakenLoop.eq_1, dite_eq_right (by omega)]
    exact AFS.refl s
  | succ m ih =>
    intro p s hm
    have hp : p < ws.size := by omega
    rw [fastDeleteAndWeakenLoop.eq_1, dite_eq_left hp]
    dsimp only
    split
    · refine (ih (p + 1) _ (by omega)).trans ((AFS.of_fs (deleteBinary_fs _ _ _)).trans ?_)
      split
      · rw [weakenBinary_eq]; exact AFS.setE _ _
      · exact AFS.refl s
    · split
      · exact ih (p + 1) s (by omega)
      · refine (ih (p + 1) _ (by omega)).trans ((AFS.mcg _ _).trans ?_)
        split
        · rw [weakenClause_eq]; exact AFS.setE _ _
        · exact AFS.refl s

theorem weakenLoop_bfs (lit : Lit) (ws : WVec) : ∀ m p s, ws.size - p = m →
    BFS (weakenLoop lit false ws p s) s := by
  intro m
  induction m with
  | zero =>
    intro p s hm
    rw [weakenLoop.eq_1, dite_eq_right (by omega)]
    exact BFS.refl s
  | succ m ih =>
    intro p s hm
    have hp : p < ws.size := by omega
    rw [weakenLoop.eq_1, dite_eq_left hp]
    dsimp only
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    split
    · exact (ih (p + 1) _ (by omega)).trans (BFS.eliminateBinary _ _ _)
    · split
      · exact ih (p + 1) s (by omega)
      · exact (ih (p + 1) _ (by omega)).trans (BFS.eliminateClause _ _ _)

theorem feDB_arena (s : Solver) (a b : Lit) : (s.deleteBinary a b).arena = s.arena := by
  obtain ⟨f, st, e, -, -⟩ := deleteBinary_fs s a b; rw [e]

theorem feEB_arena (s : Solver) (a b : Lit) : (s.eliminateBinary a b).arena = s.arena := by
  obtain ⟨F, St, H, hsh, -, -⟩ := eliminateBinary_shape s a b; rw [hsh]

theorem feMCG_arena (s : Solver) (r : Ref) : (s.markClauseAsGarbage r).arena = s.arena.setGarbage r true := by
  rw [markClauseAsGarbage_shape]

theorem feEC_arena (s : Solver) (c : Ref) (l : Lit) :
    (s.eliminateClause c l).arena = s.arena.setGarbage c true := by
  obtain ⟨hp, hS⟩ := updateAfterRemovingClause_sched (s.markClauseAsGarbage c) c l
  have hE : s.eliminateClause c l = { s.markClauseAsGarbage c with schedule := hp } := hS
  rw [hE]; exact feMCG_arena s c

theorem feEC_exp (s : Solver) (c : Ref) (l : Lit) (lit : Lit) :
    (s.eliminateClause c l).exportLiteral lit = s.exportLiteral lit := by
  unfold exportLiteral; rw [eliminateClause_exportMap]

theorem feEB_exp (s : Solver) (a b : Lit) (lit : Lit) :
    (s.eliminateBinary a b).exportLiteral lit = s.exportLiteral lit := by
  unfold exportLiteral; rw [eliminateBinary_exportMap]

theorem fdw_sim (lit : Lit) (ws : WVec) : ∀ m p (A B : Solver), ws.size - p = m → TR A B →
    TR (fastDeleteAndWeakenLoop lit ws p A) (weakenLoop lit false ws p B) ∧
    (fastDeleteAndWeakenLoop lit ws p A).extend.toList =
      A.extend.toList ++ ((wcs lit ws p B).map (eblock (B.exportLiteral lit))).flatten := by
  intro m
  induction m with
  | zero =>
    intro p A B hm hT
    rw [fastDeleteAndWeakenLoop.eq_1, dite_eq_right (by omega), weakenLoop.eq_1, dite_eq_right (by omega),
      wcs.eq_1, dite_eq_right (by omega)]
    exact ⟨hT, by simp⟩
  | succ m ih =>
    intro p A B hm hT
    have hp : p < ws.size := by omega
    rw [fastDeleteAndWeakenLoop.eq_1, dite_eq_left hp, weakenLoop.eq_1, dite_eq_left hp,
      wcs.eq_1, dite_eq_left hp]
    dsimp only
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    by_cases hb : watchIsBinary ws[p] = true
    · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb, hT.value]
      have hecl : ecl B lit ws[p] = pcI B (watchLit ws[p]) := by unfold ecl; rw [ite_eq_left hb]
      generalize watchLit ws[p] = o at hecl ⊢
      have hA1 : AFS (if (!vPos (B.value o)) = true then A.weakenBinary lit o else A) A ∧
          (if (!vPos (B.value o)) = true then A.weakenBinary lit o else A).arena = A.arena ∧
          (if (!vPos (B.value o)) = true then A.weakenBinary lit o else A).extend.toList =
            A.extend.toList ++ ((if (!vPos (B.value o)) = true then [ecl B lit ws[p]] else []).map
              (eblock (B.exportLiteral lit))).flatten := by
        by_cases hc : (!vPos (B.value o)) = true
        · rw [ite_eq_left hc, ite_eq_left hc, weakenBinary_eq, hecl, hT.expLit, hT.pcIeq]
          exact ⟨AFS.setE _ _, rfl, by simp [setE]⟩
        · rw [ite_eq_right hc, ite_eq_right hc]
          exact ⟨AFS.refl A, rfl, by simp⟩
      generalize (if (!vPos (B.value o)) = true then A.weakenBinary lit o else A) = A1 at hA1
      obtain ⟨hA1a, hA1r, hA1e⟩ := hA1
      have hT2 : TR (A1.deleteBinary lit o) (B.eliminateBinary lit o) :=
        hT.step ((AFS.of_fs (deleteBinary_fs A1 lit o)).trans hA1a) (BFS.eliminateBinary _ _ _)
          (by rw [feDB_arena, hA1r, feEB_arena, hT.arena])
      obtain ⟨k1, k2⟩ := ih (p + 1) _ _ (by omega) hT2
      refine ⟨k1, ?_⟩
      rw [k2, feEB_exp]
      have : (A1.deleteBinary lit o).extend = A1.extend := by
        obtain ⟨f, st, e, -, -⟩ := deleteBinary_fs A1 lit o; rw [e]
      rw [this, hA1e, List.map_append, List.flatten_append, List.append_assoc]
    · have hb' : watchIsBinary ws[p] = false := by simpa using hb
      rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb, hT.arena]
      by_cases hg : B.arena.garbage (watchRef ws[p]) = true
      · rw [ite_eq_left hg, ite_eq_left hg, ite_eq_left hg]
        exact ih (p + 1) A B (by omega) hT
      · rw [ite_eq_right hg, ite_eq_right hg, ite_eq_right hg, hT.hasTrueLit]
        have hecl : ecl B lit ws[p] =
            ((B.arena.lits (watchRef ws[p])).toList.filter (fun o => lit != o)).flatMap (pcI B) := by
          unfold ecl; rw [ite_eq_right hb]
        generalize watchRef ws[p] = c at hecl ⊢
        have hA1 : AFS (if (!B.hasTrueLit c 0) = true then A.weakenClause lit c else A) A ∧
            (if (!B.hasTrueLit c 0) = true then A.weakenClause lit c else A).arena = A.arena ∧
            (if (!B.hasTrueLit c 0) = true then A.weakenClause lit c else A).extend.toList =
              A.extend.toList ++ ((if (!B.hasTrueLit c 0) = true then [ecl B lit ws[p]] else []).map
                (eblock (B.exportLiteral lit))).flatten := by
          by_cases hc : (!B.hasTrueLit c 0) = true
          · rw [ite_eq_left hc, ite_eq_left hc, weakenClause_eq]
            refine ⟨AFS.setE _ _, rfl, ?_⟩
            rw [hecl, hT.expLit, hT.arena, show pcI A = pcI B from funext hT.pcIeq]
            simp [setE]
          · rw [ite_eq_right hc, ite_eq_right hc]
            exact ⟨AFS.refl A, rfl, by simp⟩
        generalize (if (!B.hasTrueLit c 0) = true then A.weakenClause lit c else A) = A1 at hA1
        obtain ⟨hA1a, hA1r, hA1e⟩ := hA1
        have hT2 : TR (A1.markClauseAsGarbage c) (B.eliminateClause c lit) :=
          hT.step ((AFS.mcg A1 c).trans hA1a) (BFS.eliminateClause _ _ _)
            (by rw [feMCG_arena, hA1r, feEC_arena, hT.arena])
        obtain ⟨k1, k2⟩ := ih (p + 1) _ _ (by omega) hT2
        refine ⟨k1, ?_⟩
        rw [k2, feEC_exp]
        have : (A1.markClauseAsGarbage c).extend = A1.extend := by rw [markClauseAsGarbage_shape]
        rw [this, hA1e, List.map_append, List.flatten_append, List.append_assoc]

/-! ### The state after `do_fast_eliminate` -/

/-- The tail of `do_fast_eliminate` after adding the resolvents. -/
def fdwTail (s : Solver) (pivot : UInt32) : Solver :=
  (((INC! (INC! s eliminated) fast_eliminated).markEliminatedVariable pivot).fastDeleteAndWeakenClauses
    (LIT pivot)).fastDeleteAndWeakenClauses (NOT (LIT pivot))

theorem doFastEliminate_eq (s : Solver) (pivot : UInt32) :
    s.doFastEliminate pivot =
      if (doFastEliminateOuter pivot (s.watchesOf (LIT pivot)) (s.watchesOf (NOT (LIT pivot))) 0 s).1 then
        fdwTail (doFastEliminateOuter pivot (s.watchesOf (LIT pivot)) (s.watchesOf (NOT (LIT pivot))) 0 s).2 pivot
      else (doFastEliminateOuter pivot (s.watchesOf (LIT pivot)) (s.watchesOf (NOT (LIT pivot))) 0 s).2 := by
  unfold doFastEliminate fdwTail
  dsimp only
  generalize doFastEliminateOuter pivot (s.watchesOf (LIT pivot)) (s.watchesOf (NOT (LIT pivot))) 0 s = r
  obtain ⟨ok, t⟩ := r
  cases ok <;> rfl

/-- The state of `weaken_clauses` after the loop over `L`. -/
def wS2 (V : Solver) (L : Lit) : Solver :=
  (weakenLoop L false (V.watchesOf L) 0 V).modifyWatches L (fun _ => WVec.empty)

/-- The entries pushed by the deletion loops of `do_fast_eliminate` (the clauses of both literals). -/
def fePushes (V : Solver) (L : Lit) : List Extension :=
  ((wcs L (V.watchesOf L) 0 V).map (eblock (V.exportLiteral L))).flatten ++
  ((wcs (NOT L) ((wS2 V L).watchesOf (NOT L)) 0 (wS2 V L)).map (eblock (V.exportLiteral (NOT L)))).flatten

theorem fvL_self {fl : U32Vec} {ws : WVec} (h : ∀ w ∈ ws.data.toList, keepW fl w = true) : fvL fl ws = ws := by
  obtain ⟨d⟩ := ws
  unfold fvL; congr 1
  apply Array.filter_eq_self.mpr
  intro w hw; exact h w (by simpa using hw)

theorem meF_active (t : Solver) (x : UInt32) : (meF t x).active = t.active - 1 := by
  unfold meF deactivateVariable
  simp only [setVarFlag]
  split <;> rfl

theorem markElim_with (t : Solver) (x : UInt32) (a : Arena) (f : U32Vec) (st : Counters) (hp : Heap)
    (W : Array WVec) (E : Array Extension) :
    ({ t with arena := a, flags := f, stats := st, schedule := hp, watches := W, extend := E } : Solver).markEliminatedVariable x =
      { (t.markEliminatedVariable x) with
        arena := a,
        flags := (({ t with arena := a, flags := f, stats := st, schedule := hp, watches := W, extend := E } : Solver).markEliminatedVariable x).flags,
        stats := st, schedule := hp, watches := W, extend := E } := by
  generalize hu : ({ t with arena := a, flags := f, stats := st, schedule := hp, watches := W, extend := E } : Solver) = u
  have e1 : (u.markEliminatedVariable x).active = (t.markEliminatedVariable x).active := by
    rw [markElim_eq, markElim_eq]
    show (meF u x).active = (meF t x).active
    rw [meF_active, meF_active, ← hu]
  have e2 : (u.markEliminatedVariable x).queue = (t.markEliminatedVariable x).queue := by
    rw [markElim_eq, markElim_eq]
    show (meF u x).queue = (meF t x).queue
    rw [(meF_fields u x).1, (meF_fields t x).1, ← hu]
  have e3 : (u.markEliminatedVariable x).scores = (t.markEliminatedVariable x).scores := by
    rw [markElim_eq, markElim_eq]
    show (meF u x).scores = (meF t x).scores
    rw [(meF_fields u x).2.1, (meF_fields t x).2.1, ← hu]
  have e4 : (u.markEliminatedVariable x).importLit = (t.markEliminatedVariable x).importLit := by
    rw [markElim_eq, markElim_eq, ← hu]; try rfl
  have e5 : (u.markEliminatedVariable x).importBits = (t.markEliminatedVariable x).importBits := by
    rw [markElim_eq, markElim_eq, ← hu]; try rfl
  have e6 : (u.markEliminatedVariable x).eliminated = (t.markEliminatedVariable x).eliminated := by
    rw [markElim_eq, markElim_eq, ← hu]; try rfl
  have e7 : (u.markEliminatedVariable x).asg = (t.markEliminatedVariable x).asg := by
    rw [markElim_eq, markElim_eq, ← hu]; try rfl
  rw [markElim_shape u x, markElim_shape t x, e1, e2, e3, e4, e5, e6, e7, ← hu]

theorem markElim_fields (t : Solver) (x : UInt32) :
    (t.markEliminatedVariable x).watches = t.watches ∧ (t.markEliminatedVariable x).arena = t.arena ∧
    (t.markEliminatedVariable x).asg.values = t.asg.values ∧ (t.markEliminatedVariable x).exportMap = t.exportMap ∧
    (t.markEliminatedVariable x).extend = t.extend := by
  rw [markElim_eq]
  obtain ⟨-, -, -, -, h5, h6, -, h8, -, -, -, h12, -⟩ := meF_fields t x
  exact ⟨h6, h5, rfl, h8, h12⟩

/-- The view of the state after `do_fast_eliminate`: the state of `weaken_clauses` on the view with
  the pivot marked eliminated and the deleted clauses pushed, up to the flags, the statistics, the
  schedule and the watch lists. -/
theorem fdwTail_eq {s3 : Solver} {x : UInt32} (hx31 : x.toNat < 2 ^ 31) (hL : (LIT x).toNat < 2 * s3.vars.toNat)
    (hN : (NOT (LIT x)).toNat < 2 * s3.vars.toNat)
    (hk : ∀ l, IDX l = x → ∀ w ∈ (s3.watchesOf l).data.toList, keepW s3.flags w = true)
    (hn2 : (wS2 (fv s3) (LIT x)).watchesOf (NOT (LIT x)) = (fv s3).watchesOf (NOT (LIT x))) :
    fv (fdwTail s3 x) = { setE ((weakenPF (fv s3) (LIT x)).markEliminatedVariable x)
        ⟨s3.extend.toList ++ fePushes (fv s3) (LIT x)⟩ with
      flags := (fdwTail s3 x).flags, stats := (fdwTail s3 x).stats, schedule := (fdwTail s3 x).schedule,
      watches := fvW (fdwTail s3 x) } ∧
    actF (fdwTail s3 x).flags = actF ((INC! (INC! s3 eliminated) fast_eliminated).markEliminatedVariable x).flags ∧
    fxS (fdwTail s3 x).flags = fxS ((INC! (INC! s3 eliminated) fast_eliminated).markEliminatedVariable x).flags ∧
    (fdwTail s3 x).watches =
      (s3.watches.modify (LIT x).toNat (fun _ => WVec.empty)).modify (NOT (LIT x)).toNat (fun _ => WVec.empty) := by
  have hLN : (NOT (LIT x)).toNat ≠ (LIT x).toNat := fun e => NOT_ne' (LIT x) (UInt32.toNat_inj.mp e)
  have hVL : (fv s3).watchesOf (LIT x) = s3.watchesOf (LIT x) := by
    rw [fv_watchesOf_lo s3 hL]; exact fvL_self (hk _ (IDX_LIT' x hx31))
  have hVN : (fv s3).watchesOf (NOT (LIT x)) = s3.watchesOf (NOT (LIT x)) := by
    rw [fv_watchesOf_lo s3 hN]; exact fvL_self (hk _ (by rw [IDX_NOT]; exact IDX_LIT' x hx31))
  have hS2 : wS2 (fv s3) (LIT x) =
      (weakenLoop (LIT x) false ((fv s3).watchesOf (LIT x)) 0 (fv s3)).modifyWatches (LIT x) (fun _ => WVec.empty) := rfl
  have hP : fePushes (fv s3) (LIT x) =
      ((wcs (LIT x) ((fv s3).watchesOf (LIT x)) 0 (fv s3)).map (eblock ((fv s3).exportLiteral (LIT x)))).flatten ++
      ((wcs (NOT (LIT x)) ((wS2 (fv s3) (LIT x)).watchesOf (NOT (LIT x))) 0 (wS2 (fv s3) (LIT x))).map
        (eblock ((fv s3).exportLiteral (NOT (LIT x))))).flatten := rfl
  have hW4 : weakenPF (fv s3) (LIT x) = (weakenLoop (NOT (LIT x)) false ((wS2 (fv s3) (LIT x)).watchesOf (NOT (LIT x))) 0
      (wS2 (fv s3) (LIT x))).modifyWatches (NOT (LIT x)) (fun _ => WVec.empty) := rfl
  rw [hW4]
  have hA0 := markElim_fields (INC! (INC! s3 eliminated) fast_eliminated) x
  generalize hA0e : (INC! (INC! s3 eliminated) fast_eliminated).markEliminatedVariable x = A0 at hA0
  obtain ⟨hw0, ha0, hv0, hx0, he0⟩ := hA0
  have hT0 : TR A0 (fv s3) := ⟨ha0, hv0, hx0⟩
  unfold fdwTail
  rw [hA0e]
  unfold fastDeleteAndWeakenClauses
  dsimp only
  have e1 : A0.watchesOf (LIT x) = (fv s3).watchesOf (LIT x) := by
    rw [hVL]; unfold watchesOf; rw [hw0]
  rw [e1]
  obtain ⟨T1, X1⟩ := fdw_sim (LIT x) ((fv s3).watchesOf (LIT x)) _ 0 A0 (fv s3) rfl hT0
  have AF1 := fdwLoop_afs (LIT x) ((fv s3).watchesOf (LIT x)) _ 0 A0 rfl
  have BF1 := weakenLoop_bfs (LIT x) ((fv s3).watchesOf (LIT x)) _ 0 (fv s3) rfl
  generalize fastDeleteAndWeakenLoop (LIT x) ((fv s3).watchesOf (LIT x)) 0 A0 = A1 at T1 X1 AF1 ⊢
  generalize weakenLoop (LIT x) false ((fv s3).watchesOf (LIT x)) 0 (fv s3) = B1 at T1 BF1 hS2
  rw [hS2] at hn2 hP ⊢
  have hT2 : TR (A1.modifyWatches (LIT x) (fun _ => WVec.empty)) (B1.modifyWatches (LIT x) (fun _ => WVec.empty)) :=
    ⟨T1.arena, T1.vals, T1.exp⟩
  have e2 : (A1.modifyWatches (LIT x) (fun _ => WVec.empty)).watchesOf (NOT (LIT x)) =
      (B1.modifyWatches (LIT x) (fun _ => WVec.empty)).watchesOf (NOT (LIT x)) := by
    rw [hn2, hVN]
    show (A1.watches.modify (LIT x).toNat (fun _ => WVec.empty))[(NOT (LIT x)).toNat]! = s3.watches[(NOT (LIT x)).toNat]!
    rw [modify_get_ne _ _ _ _ hLN, AF1.watches, hw0]
  rw [e2]
  obtain ⟨T3, X3⟩ := fdw_sim (NOT (LIT x)) ((B1.modifyWatches (LIT x) (fun _ => WVec.empty)).watchesOf (NOT (LIT x)))
    _ 0 _ _ rfl hT2
  have AF3 := fdwLoop_afs (NOT (LIT x)) ((B1.modifyWatches (LIT x) (fun _ => WVec.empty)).watchesOf (NOT (LIT x)))
    _ 0 (A1.modifyWatches (LIT x) (fun _ => WVec.empty)) rfl
  have BF3 := weakenLoop_bfs (NOT (LIT x)) ((B1.modifyWatches (LIT x) (fun _ => WVec.empty)).watchesOf (NOT (LIT x)))
    _ 0 (B1.modifyWatches (LIT x) (fun _ => WVec.empty)) rfl
  generalize fastDeleteAndWeakenLoop (NOT (LIT x)) ((B1.modifyWatches (LIT x) (fun _ => WVec.empty)).watchesOf (NOT (LIT x)))
    0 (A1.modifyWatches (LIT x) (fun _ => WVec.empty)) = A3 at T3 X3 AF3 ⊢
  generalize weakenLoop (NOT (LIT x)) false ((B1.modifyWatches (LIT x) (fun _ => WVec.empty)).watchesOf (NOT (LIT x))) 0
    (B1.modifyWatches (LIT x) (fun _ => WVec.empty)) = B3 at T3 BF3 ⊢
  have BF4 : BFS (B3.modifyWatches (NOT (LIT x)) (fun _ => WVec.empty)) (fv s3) :=
    (BFS.modifyWatches _ _ _).trans (BF3.trans ((BFS.modifyWatches _ _ _).trans BF1))
  obtain ⟨b, g, stb, hb, Wb, eB, -, -, -⟩ := BF4
  have eB' : B3.modifyWatches (NOT (LIT x)) (fun _ => WVec.empty) =
      ({ (INC! (INC! s3 eliminated) fast_eliminated) with
        arena := b, flags := g, stats := stb, schedule := hb, watches := Wb, extend := s3.extend } : Solver) := by rw [eB]; rfl
  have hab : A3.arena = b := T3.arena.trans (congrArg Solver.arena eB)
  have hbx : (B1.modifyWatches (LIT x) (fun _ => WVec.empty)).exportLiteral (NOT (LIT x)) =
      (fv s3).exportLiteral (NOT (LIT x)) := by
    unfold exportLiteral; rw [show (B1.modifyWatches (LIT x) (fun _ => WVec.empty)).exportMap = B1.exportMap from rfl,
      BF1.exportMap]
  have hE : A3.extend = ⟨s3.extend.toList ++ fePushes (fv s3) (LIT x)⟩ := by
    apply Array.ext'
    rw [X3, show (A1.modifyWatches (LIT x) (fun _ => WVec.empty)).extend = A1.extend from rfl, X1, he0, hP, hbx]
    simp
  rw [eB', markElim_with, hA0e]
  have ha4 : actF (A3.modifyWatches (NOT (LIT x)) (fun _ => WVec.empty)).flags = actF A0.flags :=
    AF3.actF.trans AF1.actF
  have hx4 : fxS (A3.modifyWatches (NOT (LIT x)) (fun _ => WVec.empty)).flags = fxS A0.flags :=
    AF3.fxS.trans AF1.fxS
  have hw4 : (A3.modifyWatches (NOT (LIT x)) (fun _ => WVec.empty)).watches =
      (s3.watches.modify (LIT x).toNat (fun _ => WVec.empty)).modify (NOT (LIT x)).toNat (fun _ => WVec.empty) := by
    unfold modifyWatches
    dsimp only
    rw [AF3.watches]
    unfold modifyWatches
    dsimp only
    rw [AF1.watches, hw0]
  refine ⟨?_, ha4, hx4, hw4⟩
  obtain ⟨a3, f3, st3, E3, eA3, -, -⟩ := AF3
  obtain ⟨a1, f1, st1, E1, eA1, -, -⟩ := AF1
  subst eA3
  subst eA1
  have hab' : a3 = b := hab
  have hE' : E3 = ⟨s3.extend.toList ++ fePushes (fv s3) (LIT x)⟩ := hE
  subst hab' hE'
  rfl

/-! ### The invariant after `do_fast_eliminate` -/

theorem markElim_bits {t u : Solver} (x : UInt32) (ha : actF t.flags = actF u.flags) (hx : fxS t.flags = fxS u.flags)
    (hxt : x.toNat < t.flags.size) :
    actF (t.markEliminatedVariable x).flags = actF (u.markEliminatedVariable x).flags ∧
    fxS (t.markEliminatedVariable x).flags = fxS (u.markEliminatedVariable x).flags := by
  have hft : (t.markEliminatedVariable x).flags = (meF t x).flags := by rw [markElim_eq]
  have hfu : (u.markEliminatedVariable x).flags = (meF u x).flags := by rw [markElim_eq]
  have hsz : t.flags.size = u.flags.size := congrArg Prod.snd hx
  have hk : fxK t.flags = fxK u.flags := congrArg Prod.fst hx
  have hxu : x.toNat < u.flags.size := hsz ▸ hxt
  rw [hft, hfu]
  obtain ⟨a1, f1, e1⟩ := meF_self t x hxt
  obtain ⟨a2, f2, e2⟩ := meF_self u x hxu
  refine ⟨funext fun v => ?_, ?_⟩
  · by_cases hv : v = x.toNat
    · subst hv; rw [a1, a2]
    · rw [(meF_ne t x v hv).1, (meF_ne u x v hv).1]; exact congrFun ha v
  · show (fxK (meF t x).flags, (meF t x).flags.size) = (fxK (meF u x).flags, (meF u x).flags.size)
    rw [meF_size, meF_size, hsz]
    congr 1
    funext v
    unfold fxK
    by_cases hv : v = x.toNat
    · subst hv
      rw [f1, e1, f2, e2]
      have := congrArg Prod.fst (congrFun hk x.toNat)
      simp only [fxK] at this
      rw [this]
    · rw [(meF_ne t x v hv).2.1, (meF_ne t x v hv).2.2, (meF_ne u x v hv).2.1, (meF_ne u x v hv).2.2]
      exact congrFun hk v

theorem BFS.wsize {a b : Solver} (h : BFS a b) : a.watches.size = b.watches.size := by
  obtain ⟨_, _, _, _, W, rfl, -, -, e⟩ := h; exact e

theorem weakenPF_bfs (V : Solver) (L : Lit) : BFS (weakenPF V L) V := by
  unfold weakenPF
  exact (BFS.modifyWatches _ _ _).trans ((weakenLoop_bfs _ _ _ 0 _ rfl).trans
    ((BFS.modifyWatches _ _ _).trans (weakenLoop_bfs _ _ _ 0 V rfl)))

theorem gset_live {V B : Solver} (hl : V.arena.Layout) (g : GSet V.arena B.arena) {r : Ref} (hr : B.LiveRef r) :
    V.LiveRef r ∧ B.clauseL r = V.clauseL r ∧ B.arena.redundant r = V.arena.redundant r := by
  have hr1 : r ∈ V.refsL := by unfold refsL; rw [← g.chain hl]; exact hr.1
  exact ⟨⟨hr1, garbage_back g hr1 hr.2⟩, by rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (g.size hl hr1).2.2,
    (g.flags hr1).1⟩

theorem modify_get_self (A : Array WVec) (i : Nat) (f : WVec → WVec) (h : i < A.size) :
    (A.modify i f)[i]! = f (A[i]!) := by
  rw [getElem!_pos (A.modify i f) i (by simpa using h), Array.getElem_modify, ite_eq_left rfl, getElem!_pos A i h]

/-- The watch lists of the view after `do_fast_eliminate`. -/
theorem fdw_w {s3 A : Solver} {x : UInt32} (hx31 : x.toNat < 2 ^ 31)
    (hwat : A.watches =
      (s3.watches.modify (LIT x).toNat (fun _ => WVec.empty)).modify (NOT (LIT x)).toNat (fun _ => WVec.empty))
    (hv : A.vars = s3.vars) (hsz : 2 * s3.vars.toNat ≤ s3.watches.size)
    (hLv : (LIT x).toNat < 2 * s3.vars.toNat ∧ (NOT (LIT x)).toNat < 2 * s3.vars.toNat) (l : Lit) :
    (IDX l = x → (fvW A)[l.toNat]! = WVec.empty) ∧
    (IDX l ≠ x → (fvW A)[l.toNat]! =
      if l.toNat < 2 * s3.vars.toNat then fvL A.flags (s3.watchesOf l) else s3.watchesOf l) := by
  have hIL : IDX (LIT x) = x := IDX_LIT' x hx31
  have hLN : (NOT (LIT x)).toNat ≠ (LIT x).toNat := fun e => NOT_ne' (LIT x) (UInt32.toNat_inj.mp e)
  rw [fvW_get, hv]
  constructor
  · intro hl
    rcases (IDX_eq_iff l (LIT x)).mp (by rw [hl, hIL]) with rfl | rfl
    · rw [ite_eq_left hLv.1, hwat, modify_get_ne _ _ _ _ (Ne.symm hLN), modify_get_self _ _ _ (by omega)]; rfl
    · rw [ite_eq_left hLv.2, hwat, modify_get_self _ _ _ (by simp; omega)]; rfl
  · intro hl
    have h1 : l.toNat ≠ (LIT x).toNat := fun e => hl (by rw [UInt32.toNat_inj.mp e, hIL])
    have h2 : l.toNat ≠ (NOT (LIT x)).toNat := fun e => hl (by rw [UInt32.toNat_inj.mp e, IDX_NOT, hIL])
    rw [hwat, modify_get_ne _ _ _ _ h2, modify_get_ne _ _ _ _ h1]
    rfl

theorem bcnt_nil (y : Lit) : bcnt [] y = 0 := by simp [bcnt]

theorem bcnt_cons (w : UInt32) (L : List UInt32) (y : Lit) :
    bcnt (w :: L) y = bcnt L y + (if watchIsBinary w = true ∧ watchLit w = y then 1 else 0) := by
  have := bcnt_append [w] L y
  rw [show w :: L = [w] ++ L from rfl, this, Nat.add_comm]
  congr 1
  unfold bcnt
  by_cases hb : watchIsBinary w = true
  · rw [List.filter_cons_of_pos hb]
    by_cases e : watchLit w = y
    · simp [hb, e]
    · simp [hb, e]
  · rw [List.filter_cons_of_neg hb]; simp [hb]

theorem bcnt_filter_congr {f g : U32Vec} {b : Lit} (h : elimF f (IDX b).toNat = elimF g (IDX b).toNat) :
    ∀ L : List UInt32, bcnt (L.filter (keepW f)) b = bcnt (L.filter (keepW g)) b
  | [] => rfl
  | w :: L => by
    have ih := bcnt_filter_congr h L
    by_cases hc : watchIsBinary w = true ∧ watchLit w = b
    · have e : keepW f w = keepW g w := by unfold keepW; rw [hc.2, h]
      rw [List.filter_cons, List.filter_cons, e]
      split
      · rw [bcnt_cons, bcnt_cons, ih]
      · exact ih
    · rw [List.filter_cons, List.filter_cons]
      split <;> split <;> simp only [bcnt_cons, ite_eq_right hc, Nat.add_zero, ih]

theorem bcnt_filter_elim {f : U32Vec} {b : Lit} (h : elimF f (IDX b).toNat = true) :
    ∀ L : List UInt32, bcnt (L.filter (keepW f)) b = 0
  | [] => rfl
  | w :: L => by
    have ih := bcnt_filter_elim h L
    rw [List.filter_cons]
    split
    · rename_i hk
      rw [bcnt_cons, ih, ite_eq_right]
      rintro ⟨hb, hw⟩
      unfold keepW at hk; rw [hb, hw, h] at hk; simp at hk
    · exact ih

/-- The entries pushed by the deletion loops: the witnesses `±w` and literals of the removed
  clauses. -/
theorem fe_pushes_cases {S : Solver → Prop} {P : Nat} {V : Solver} (DV : DI Φ S P true V) {L : Lit}
    (hvL : V.ValidLit L) : ∀ e ∈ fePushes V L,
      e = ⟨true, V.exportLiteral L⟩ ∨ e = ⟨true, V.exportLiteral (NOT L)⟩ ∨
      ∃ y, e = ⟨false, V.exportLiteral y⟩ ∧ V.ValidLit y ∧ nvF V.flags V.asg (IDX y).toNat = false ∧
        IDX y ≠ IDX L := by
  intro e he
  have hblk : ∀ (l : Lit), (l = L ∨ l = NOT L) → ∀ C, (∃ w0 ∈ (V.watchesOf l).data.toList, wlive V w0 ∧ C = ecl V l w0) →
      ∀ e ∈ eblock (V.exportLiteral l) C, e = ⟨true, V.exportLiteral l⟩ ∨
        ∃ y, e = ⟨false, V.exportLiteral y⟩ ∧ V.ValidLit y ∧ nvF V.flags V.asg (IDX y).toNat = false ∧
          IDX y ≠ IDX L := by
    intro l hl C ⟨w0, hw0, hlw, hC⟩ e he
    unfold eblock at he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl rfl
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
      rw [hC] at hz
      obtain ⟨hb, -, hf⟩ := wfacts DV hvL l hl w0 hw0 hlw
      obtain ⟨y, hy, hne, rfl⟩ := ecl_mem_inv hb hz
      obtain ⟨f1, f2, f3⟩ := hf y hy
      refine Or.inr ⟨y, rfl, f1, f2, ?_⟩
      rcases hl with rfl | rfl
      · exact f3 hne
      · have := f3 hne; rwa [IDX_NOT] at this
  unfold fePushes at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨C, hC, heC⟩ := List.mem_flatten.mp he
    obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hC
    rcases hblk L (Or.inl rfl) C' (cs_facts DV hvL C' hC') e heC with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · obtain ⟨C, hC, heC⟩ := List.mem_flatten.mp he
    obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hC
    rcases hblk (NOT L) (Or.inr rfl) C' (ds_facts DV hvL C' hC') e heC with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- The entries pushed by the deletion loops are valid once the pivot is eliminated. -/
theorem fe_pushOK {V : Solver} (DV : DI Φ (fun _ => True) V.propagate true V) {L : Lit} (hvL : V.ValidLit L)
    (_hun : asgF V.asg (IDX L).toNat = false) (hact : actF V.flags (IDX L).toNat = true) :
    ∀ e ∈ fePushes V L, PushOK ((V.weakenPF L).markEliminatedVariable (IDX L)) e := by
  obtain ⟨DW, kW, -, aW, -⟩ := weakenPF_spec DV hvL
  simp only [EBKey, Prod.mk.injEq] at kW
  obtain ⟨-, kexp, -, -, kasg, kvars, -⟩ := kW
  have hv30 : V.vars.toNat < 2 ^ 30 := DV.shd.inv.ws.varsBound
  have hx31 : (IDX L).toNat < 2 ^ 31 := by have := hvL; unfold ValidLit at this; omega
  have hcases := fe_pushes_cases DV hvL
  generalize V.weakenPF L = Y at DW kexp kasg kvars aW
  have hYnv : ∀ v, nvF Y.flags Y.asg v = nvF V.flags V.asg v := fun v => by unfold nvF asgF; rw [aW, kasg]
  have hactY : actF Y.flags (IDX L).toNat = true := by rw [aW]; exact hact
  have hxY : (IDX L).toNat < Y.vars.toNat := by rw [kvars]; exact hvL
  have MI := markElim_imp (Y := Y) DW.shd.imp DW.shd.act.units DW.shd.act.core hxY hx31 hactY
  obtain ⟨-, -, -, -, -, -, -, hEl, -, -, -, -, -, -, hMx, hMv, -⟩ := MI
  have hMex : ∀ l, (Y.markEliminatedVariable (IDX L)).exportLiteral l = V.exportLiteral l := fun l => by
    unfold exportLiteral; rw [hMx, kexp]
  have hwit : ∀ l, IDX l = IDX L → PushOK (Y.markEliminatedVariable (IDX L)) ⟨true, V.exportLiteral l⟩ := by
    intro l hl
    refine ⟨l, by rw [hMex], by unfold ValidLit; rw [hMv, kvars, hl]; exact hvL, fun _ => ?_, fun hi => ?_⟩
    · rw [hMx, hl]; exact (hEl _).mpr (Or.inr rfl)
    · exfalso
      have := (hEl ((Y.markEliminatedVariable (IDX L)).exportMap.get! (IDX l).toNat).toNat).mpr
        (Or.inr (by rw [hMx, hl]))
      exact this.2 hi.2
  intro e he
  rcases hcases e he with rfl | rfl | ⟨y, rfl, hy1, hy2, hy3⟩
  · exact hwit L rfl
  · exact hwit (NOT L) (IDX_NOT L)
  · refine ⟨y, by rw [hMex], by unfold ValidLit; rw [hMv, kvars]; exact hy1, fun h => absurd h (by simp), fun _ => ?_⟩
    rw [markElim_nv _ _ _ (fun e => hy3 (UInt32.toNat_inj.mp e)), hYnv]
    exact hy2

end Tail

end Solver
end LeanKissat
