import LeanKissat.Proofs.FactorInv

/-!
# The start and the end of the dense mode of factorization

`factorStart_spec`: after `INC (factorizations)`, `kissat_enter_dense_mode` (`flushLargeWatches`,
which keeps only the binary watches, without duplicates) and `connect_clauses_to_factor`, which
connects the candidate clauses, the state satisfies the invariant `FI` of factorization with the
entry state as coverage reference.

`factor_resume`: `kissat_resume_sparse_mode (solver, false, 0)` at the end of `run_factorization`
removes the large watches, watches every live large clause again (`kissat_watch_large_clauses`) and
propagates from the start of the trail, which is empty; the result is a propagated search state at
the root, covered by the binary view of the dense state. Unlike after elimination, no clause is
collected: a satisfied clause has a true root-level literal, the others two non-false literals,
which `kissat_watch_large_clauses` moves to the front.
-/

namespace LeanKissat
namespace Solver

/-! ### `connect_clause` -/

/-- The watch lists of `connect_clause` while connecting the first `k` literals of `ref`: the large
  watch of `ref` is appended once to the list of every literal among them. -/
def CCL (s : Solver) (ref : Ref) (k : Nat) (t : Solver) : Prop :=
  t = { s with watches := t.watches } ∧ t.watches.size = s.watches.size ∧
  ∀ l : Lit, (t.watchesOf l).data.toList = (s.watchesOf l).data.toList ++
    (if l ∈ (List.range k).map (s.arena.lit ref) then [largeWatch ref] else [])

/-- `kissat_inlined_connect_clause` on a clause without repeated literals. -/
theorem connectClause_list (s : Solver) (ref : Ref)
    (hv : ∀ i < (s.arena.size ref).toNat, (s.arena.lit ref i).toNat < s.watches.size)
    (hinj : ∀ i < (s.arena.size ref).toNat, ∀ j < (s.arena.size ref).toNat,
      s.arena.lit ref i = s.arena.lit ref j → i = j) :
    CCL s ref (s.arena.size ref).toNat (s.connectClause ref) := by
  have H := forIn_range_all (β := Solver) (CCL s ref) (s.arena.size ref).toNat
    (fun i u => ForInStep.yield (u.connectLiteral (u.arena.lit ref i) ref)) ?_ s
    ⟨rfl, rfl, fun l => by simp⟩
  · unfold connectClause; exact H
  intro j t hj ⟨h1, h2, h3⟩
  refine ⟨_, rfl, ?_⟩
  have ha : t.arena = s.arena := by rw [h1]
  have hlt : (s.arena.lit ref j).toNat < t.watches.size := by rw [h2]; exact hv j hj
  rw [ha]
  have hmod := modifyWatches_watchesOf t (s.arena.lit ref j) (·.push (largeWatch ref)) hlt
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [h1]; rfl
  · show (t.modifyWatches _ _).watches.size = _
    rw [modifyWatches_size, h2]
  · show ((t.modifyWatches _ _).watchesOf l).data.toList = _
    rw [hmod l, List.range_succ, List.map_append, List.map_singleton]
    by_cases e : l = s.arena.lit ref j
    · subst e
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      show ((t.watchesOf (s.arena.lit ref j)).data.push (largeWatch ref)).toList = _
      rw [Array.toList_push, h3]
      have hn : s.arena.lit ref j ∉ (List.range j).map (s.arena.lit ref) := by
        intro hm
        obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
        have := hinj i (by rw [List.mem_range] at hi; omega) j hj e
        rw [List.mem_range] at hi; omega
      simp [hn]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false e), h3]
      congr 2
      apply propext
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | h)
        · exact h
        · exact absurd h e

/-! ### The candidate clauses -/

/-- A candidate of `connect_clauses_to_factor` is a live irredundant clause. -/
theorem factorCandidate_true {a : Arena} {last : Ref} {n : Nat} {c : Ref}
    (h : factorCandidate a last n c = some true) : a.garbage c = false ∧ a.redundant c = false := by
  unfold factorCandidate at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 _ h3 _
  exact ⟨by simpa using h1, by simpa using h3⟩

/-- The invariant of `connect_clauses_to_factor` (factor.c) on the dense state `t0` with the
  candidates `L` still to examine: the invariant of the dense state, watch lists without duplicates
  whose large watches are occurrences of connected live irredundant clauses not in `L`, and only
  the large watches added to `t0`. -/
structure CCI (Φ : (Nat → Bool) → Prop) (t0 : Solver) (L : List Ref) (s : Solver) : Prop where
  di : DI Φ (fun _ => True) 0 false s
  shape : ∃ W, s = { t0 with watches := W }
  bin : s.watches.map binOnly = t0.watches.map binOnly
  wl : FWL s
  fresh : ∀ (l : Lit) w, w ∈ (s.watchesOf l).data.toList → watchIsBinary w = false → watchRef w ∉ L

/-- Connecting the next live irredundant candidate. -/
theorem CCI.connect {Φ : (Nat → Bool) → Prop} {t0 : Solver} {c : Ref} {cs : List Ref} {s : Solver}
    (h : CCI Φ t0 (c :: cs) s) (hnd : c ∉ cs) (hr : s.LiveRef c) (hred : s.arena.redundant c = false) :
    CCI Φ t0 cs (s.connectClause c) := by
  obtain ⟨D, ⟨W0, hW0⟩, hb, hF, hfr⟩ := h
  have hW := D.watchesSize
  have hval := (D.live c hr).2.2
  have hv : ∀ i < (s.arena.size c).toNat, (s.arena.lit c i).toNat < s.watches.size := fun i hi => by
    have := validLit_lt (hval _ (mem_clauseL_iff.mpr ⟨i, hi, rfl⟩)); omega
  have hinj : ∀ i < (s.arena.size c).toNat, ∀ j < (s.arena.size c).toNat,
      s.arena.lit c i = s.arena.lit c j → i = j := fun i hi j hj e =>
    inj_of_nodup_map (s.arena.lit c) _ (D.live c hr).2.1 i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) e
  have hc31 : watchRef (largeWatch c) = c := watchRef_largeWatch c (ref_lt_of_mem D.lay hr.1)
  obtain ⟨D', c1, hm⟩ := D.connect hr hred
  obtain ⟨-, -, c3, -⟩ := connectClause_spec s c hv
  obtain ⟨-, -, hL⟩ := connectClause_list s c hv hinj
  generalize s.connectClause c = s' at D' c1 hm c3 hL ⊢
  generalize hW : s'.watches = W at c1
  subst c1
  subst hW0
  refine ⟨D', ⟨W, rfl⟩, c3.trans hb, ⟨fun l => ?_, fun l w hw hwb => ?_⟩, fun l w hw hwb => ?_⟩
  · rw [hL l]
    split
    · rw [List.nodup_append]
      refine ⟨hF.nodup l, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb' e => ?_⟩
      rw [List.mem_singleton] at hb'
      subst hb'; subst e
      exact hfr l _ ha (largeWatch_not_binary c) (by rw [hc31]; exact List.mem_cons_self)
    · rw [List.append_nil]; exact hF.nodup l
  · rcases (hm l w).mp hw with a | ⟨rfl, hx⟩
    · obtain ⟨o1, o2, o3, o4⟩ := hF.occ l w a hwb
      exact ⟨o1, o2, o3, fun y hy => (hm y w).mpr (Or.inl (o4 y hy))⟩
    · rw [hc31]
      exact ⟨hr, hred, hx, fun y hy => (hm y _).mpr (Or.inr ⟨rfl, hy⟩)⟩
  · rcases (hm l w).mp hw with a | ⟨rfl, -⟩
    · exact fun hc => hfr l w a hwb (List.mem_cons_of_mem _ hc)
    · rw [hc31]; exact hnd

/-- The candidate loop of `connect_clauses_to_factor` over distinct clauses of the arena. -/
theorem connectCands_cci {Φ : (Nat → Bool) → Prop} {t0 : Solver} (last : Ref) (n : Nat) (bc lc : Array Nat) :
    ∀ (L : List Ref) (s : Solver), L.Nodup → (∀ c ∈ L, c ∈ t0.refsL) → CCI Φ t0 L s →
      CCI Φ t0 [] (connectCands last n bc lc L s)
  | [], s, _, _, h => h
  | c :: cs, s, hnd, hin, h => by
    have hnd' := List.nodup_cons.mp hnd
    have hin' : ∀ x ∈ cs, x ∈ t0.refsL := fun x hx => hin x (List.mem_cons_of_mem _ hx)
    have hweak : ∀ u, CCI Φ t0 (c :: cs) u → CCI Φ t0 cs u := fun u hu =>
      ⟨hu.di, hu.shape, hu.bin, hu.wl, fun l w hw hwb hc => hu.fresh l w hw hwb (List.mem_cons_of_mem _ hc)⟩
    unfold connectCands
    split
    · exact connectCands_cci last n bc lc cs s hnd'.2 hin' (hweak s h)
    · exact ⟨h.di, h.shape, h.bin, h.wl, fun _ _ _ _ hc => by simp at hc⟩
    · rename_i hcand
      obtain ⟨hg, hred⟩ := factorCandidate_true hcand
      have hr : s.LiveRef c := by
        obtain ⟨W, rfl⟩ := h.shape
        exact ⟨hin c List.mem_cons_self, hg⟩
      split
      · exact connectCands_cci last n bc lc cs _ hnd'.2 hin' (h.connect hnd'.1 hr hred)
      · exact connectCands_cci last n bc lc cs s hnd'.2 hin' (hweak s h)

/-! ### Entering dense mode -/

/-- After `flushLargeWatches` all watches are binary. -/
theorem flushLargeWatches_bin {Φ : (Nat → Bool) → Prop} {E : Solver} (hS : SearchInv Φ E) :
    AllBinW E.flushLargeWatches := by
  obtain ⟨-, -, F2, F3, -, -⟩ := flushLargeWatches_spec hS.inv hS.marks
  have hW := hS.inv.ws
  intro l
  by_cases hl' : l.toNat < 2 * E.vars.toNat
  · obtain ⟨g1, g2⟩ := F2 l.toNat hl'
    apply allBin_of_parse _ g2
    rw [g1]
    intro e he; obtain ⟨o, -, rfl⟩ := List.mem_map.mp he; exact ⟨o, rfl⟩
  · have e3 := F3 l.toNat (by omega)
    have hw := hW.words l
    have hh := hW.high l (by omega)
    unfold watchesOf at hw ⊢; rw [e3]
    apply allBin_of_parse _ hw
    intro e he; unfold entries watchesOf at hh; rw [hh] at he; simp at he

/-- The watch lists of `kissat_enter_dense_mode` (`flushLargeWatches`) have no duplicates. -/
theorem flushLargeWatches_nodup {Φ : (Nat → Bool) → Prop} {E : Solver} (hS : SearchInv Φ E) (l : Lit) :
    (E.flushLargeWatches.watchesOf l).data.toList.Nodup := by
  obtain ⟨F0, -, F2, F3, -, -⟩ := flushLargeWatches_spec hS.inv hS.marks
  have hB := flushLargeWatches_bin hS l
  by_cases hl' : l.toNat < 2 * E.vars.toNat
  · obtain ⟨g1, -⟩ := F2 l.toNat hl'
    have e : (E.flushLargeWatches.watchesOf l).data.toList.map (fun w => WEntry.bin (watchLit w)) =
        (dd [] (parseWatches (E.watches[l.toNat]!).data.toList)).map WEntry.bin := by
      rw [← parse_eq_map_of_allBin hB]; exact g1
    apply nodup_of_map (fun w => WEntry.bin (watchLit w))
    rw [e]
    exact List.pairwise_map.mpr ((nodup_dd _ [] List.nodup_nil).imp (fun h e => h (by cases e; rfl)))
  · have hh := hS.inv.ws.high l (by omega)
    unfold entries at hh
    have e3 := F3 l.toNat (by omega)
    have hw : (E.flushLargeWatches.watchesOf l).data.toList = (E.watchesOf l).data.toList := by
      unfold watchesOf; rw [e3]
    rw [hw]
    have hB' : ∀ w ∈ (E.watchesOf l).data.toList, watchIsBinary w = true := by rw [← hw]; exact hB
    rw [parse_eq_map_of_allBin hB'] at hh
    rw [List.map_eq_nil_iff.mp hh]
    exact List.nodup_nil

/-- The state of `factorStart`. -/
theorem factorStart_cci {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : PGood Φ s0 t)
    (hc : t.inconsistent = false) :
    CCI Φ ({ (INC! t factorizations).flushLargeWatches with watching := false } : Solver) [] t.factorStart ∧
    DI Φ (CovRel (INC! t factorizations)) 0 false
      ({ (INC! t factorizations).flushLargeWatches with watching := false } : Solver) := by
  obtain ⟨hS, -, hl, hp, hu⟩ := h.2 hc
  have hS1 : SFr (INC! t factorizations) t := by sf_rfl
  have hT1 := hS1.searchInv hS
  obtain ⟨D0, -, -⟩ := di_entry hT1 hl hp hu hc hT1.x
  have hB : AllBinW ({ (INC! t factorizations).flushLargeWatches with watching := false } : Solver) :=
    flushLargeWatches_bin hT1
  have hN : ∀ l : Lit,
      (({ (INC! t factorizations).flushLargeWatches with watching := false } : Solver).watchesOf l).data.toList.Nodup :=
    flushLargeWatches_nodup hT1
  refine ⟨?_, D0⟩
  unfold factorStart
  dsimp only
  generalize ({ (INC! t factorizations).flushLargeWatches with watching := false } : Solver) = d at D0 hB hN ⊢
  have C0 : CCI Φ d d.refsL d := by
    refine ⟨{ D0 with cov := CovP.of trivial }, ⟨d.watches, rfl⟩, rfl, ⟨hN, fun l w hw hwb => ?_⟩,
      fun l w hw hwb => ?_⟩
    · rw [hB l w hw] at hwb; cases hwb
    · rw [hB l w hw] at hwb; cases hwb
  have hnd : d.refsL.Nodup := (Arena.layoutFrom_iff.mp D0.lay.chain).nodup
  unfold connectClausesToFactor
  dsimp only
  split
  · exact ⟨C0.di, C0.shape, C0.bin, C0.wl, fun _ _ _ _ hc => by simp at hc⟩
  · rw [Arena.clauseRefsFrom_eq0 D0.lay, List.toList_toArray]
    exact connectCands_cci _ _ _ _ d.refsL d hnd (fun _ h => h) C0

/-- `factorStart`: after `INC (factorizations)`, `kissat_enter_dense_mode` and
  `connect_clauses_to_factor` (factor.c) the state satisfies the invariant of factorization, with
  the entry state as coverage reference, and cleared marks. -/
theorem factorStart_spec {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : PGood Φ s0 t) (hc : t.inconsistent = false) :
    FI Φ t Φ t.factorStart ∧ (∀ j, t.factorStart.marks.get! j = 0) ∧ t.factorStart.vars = t.vars ∧
    t.factorStart.notPorted = t.notPorted ∧ t.factorStart.outOfResources = t.outOfResources ∧
    t.factorStart.options = t.options ∧ t.factorStart.active = t.active := by
  obtain ⟨R, D0⟩ := factorStart_cci h hc
  obtain ⟨hS, -, hl, -, hu⟩ := h.2 hc
  have hS1 : SFr (INC! t factorizations) t := by sf_rfl
  have hT1 := hS1.searchInv hS
  obtain ⟨F0, -, -, -, F4, -⟩ := flushLargeWatches_spec hT1.inv hT1.marks
  have ht := trail_empty_root hS.inv hu hl
  have hcov1 : CovRel t (INC! t factorizations) := hS1.imono.cov hT1.inv.core
  generalize (INC! t factorizations).flushLargeWatches = u at F0 F4 R D0
  have hasg : u.asg = t.asg := by rw [F0]
  have har : u.arena = t.arena := by rw [F0]
  have hv : u.vars = t.vars := by rw [F0]
  have hmk : u.marks = t.marks := by rw [F0]
  have hnp : u.notPorted = t.notPorted := by rw [F0]
  have hoor : u.outOfResources = t.outOfResources := by rw [F0]
  have hopt : u.options = t.options := by rw [F0]
  have hact : u.active = t.active := by rw [F0]
  have hnv : nvF u.flags u.asg = nvF t.flags t.asg := by
    funext v; unfold nvF; rw [F4, hasg]
  generalize t.factorStart = r at R ⊢
  obtain ⟨W, rfl⟩ := R.shape
  have hb : W.map binOnly = u.watches.map binOnly := R.bin
  have hbv : bv ({ ({ u with watching := false } : Solver) with watches := W } : Solver) =
      bv ({ u with watching := false } : Solver) := by
    unfold bv; dsimp only; rw [hb]
  refine ⟨⟨R.di, R.wl, fun r' hr' x hx => ?_, by show u.asg.trail.view = []; rw [hasg]; exact ht, id,
    fun _ => hcov1.trans (hbv ▸ D0.cov.covRel)⟩, fun j => by show u.marks.get! j = 0; rw [hmk]; exact hS.marks.1 j,
    hv, hnp, hoor, hopt, hact⟩
  have hr : t.LiveRef r' := by
    have : u.LiveRef r' := hr'
    unfold LiveRef refsL at this ⊢; rw [har] at this; exact this
  have hx' : x ∈ t.clauseL r' := by
    have : x ∈ u.clauseL r' := hx
    unfold clauseL at this ⊢; rw [har] at this; exact this
  have hval : (IDX x).toNat < t.vars.toNat := by
    have := (R.di.live r' hr').2.2 x hx
    unfold ValidLit at this; rw [← hv]; exact this
  show nvF u.flags u.asg (IDX x).toNat = false
  rw [hnv]
  exact hS.act.db _ (Or.inl ⟨r', hr, rfl⟩) x hx' hval

/-! ### Watching the large clauses again -/

section Resume
variable {Φ : (Nat → Bool) → Prop}
open _root_.LeanKissat.Arena

/-- The state `T` after `kissat_watch_large_clauses` (watch.c), with the propagation position reset,
  on the dense state `t` with only binary watches: every live clause stays live with its literals
  permuted, the first two literals are not false unless at most one literal is not false, and the
  two large watches of every live clause are added. -/
structure RKW (t T : Solver) : Prop where
  shape : T = { t with watching := true, propagate := 0, arena := T.arena, watches := T.watches }
  lay : T.arena.Layout
  refs : T.refsL = t.refsL
  live : ∀ r, T.LiveRef r ↔ t.LiveRef r
  kept : ∀ r, T.LiveRef r → T.arena.size r = t.arena.size r ∧ T.arena.redundant r = t.arena.redundant r ∧
    T.arena.searched r = 2 ∧ (T.clauseL r).Perm (t.clauseL r) ∧
    ((∃ x ∈ t.clauseL r, ¬ t.IsFalse x) → ¬ t.IsFalse (T.arena.lit r 0)) ∧
    ((∃ x ∈ t.clauseL r, ∃ y ∈ t.clauseL r, x ≠ y ∧ ¬ t.IsFalse x ∧ ¬ t.IsFalse y) →
      ¬ t.IsFalse (T.arena.lit r 1))
  ent : ∀ l, ∃ E, T.entries l = t.entries l ++ E ∧
    (∀ e ∈ E, ∃ n, T.LiveRef n ∧ ((e = .large (T.arena.lit n 1) n ∧ l = T.arena.lit n 0) ∨
      (e = .large (T.arena.lit n 0) n ∧ l = T.arena.lit n 1))) ∧
    (∀ r, countRef r E = if r ∈ T.refsL ∧ T.arena.garbage r = false then
      (if l = T.arena.lit r 0 then 1 else 0) + (if l = T.arena.lit r 1 then 1 else 0) else 0)
  words : ∀ l, WordsOK (T.watchesOf l).data.toList
  wsz : T.watches.size = t.watches.size
  rsn : ∀ r, T.LiveRef r → T.arena.reason r = t.arena.reason r

/-- `kissat_watch_large_clauses` (watch.c) on a dense state with only binary watches. -/
theorem resumeW_rk {S : Solver → Prop} {P : Nat} {t : Solver} (D : DI Φ S P false t) (hB : AllBinW t) :
    RKW t { ({ t with watching := true } : Solver).watchLargeClauses with propagate := 0 } := by
  have hWS0 := D.shd.inv.ws
  have hc : t.Core := core_congr (v := dsh t) rfl rfl D.shd.inv.core
  have hWeq : ∀ l, (dsh t).watchesOf l = t.watchesOf l := fun l => by rw [dsh_watchesOf, binOnly_of_all _ (hB l)]
  have hlay := D.lay
  have hwsz : 2 * t.vars.toNat ≤ t.watches.size := by
    have := hWS0.watchesSize; simpa [dsh] using this
  have hvb : t.vars.toNat < 2 ^ 30 := hWS0.varsBound
  have hval : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31 := by
    intro n hn hg x hx
    have := validLit_lt ((D.live n ⟨hn, hg⟩).2.2 x hx)
    constructor <;> omega
  have h2 : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat :=
    fun n hn hg => by have := (D.live n ⟨hn, hg⟩).1; omega
  have hW : ∀ l, WordsOK (t.watchesOf l).data.toList := fun l => by rw [← hWeq]; exact hWS0.words l
  have hI : WLI ({ t with watching := true } : Solver) ({ t with watching := true } : Solver).watchLargeClauses
      (t.arena.chain 0 t.arena.sizeWards) [] :=
    watchLargeClauses_spec (t := ({ t with watching := true } : Solver)) hlay hval h2 hW
  generalize ({ t with watching := true } : Solver).watchLargeClauses = R at hI ⊢
  obtain ⟨A1, A2, A3⟩ := WLI.arena (t := ({ t with watching := true } : Solver)) hI hlay
  have hR : ({ ({ t with watching := true } : Solver) with watches := R.watches, arena := R.arena } : Solver) = R :=
    eq_of_stripRW hI.frame
  have hliveT : ∀ r, ({ R with propagate := 0 } : Solver).LiveRef r ↔ t.LiveRef r := by
    intro r
    show r ∈ R.arena.chain 0 R.arena.sizeWards ∧ R.arena.garbage r = false ↔
      r ∈ t.arena.chain 0 t.arena.sizeWards ∧ t.arena.garbage r = false
    rw [A2]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← (A3 r h1).1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [(A3 r h1).1]; exact h2⟩
  refine ⟨?_, A1, A2, hliveT, fun r hr => ?_, fun l => ?_, hI.words, hI.wsz,
    fun r hr => WLI.reason hI r ((hliveT r).mp hr).1⟩
  · rw [← hR]
  · obtain ⟨hrN, hgr⟩ := (hliveT r).mp hr
    obtain ⟨d1, d2, d3, d4, -⟩ := hI.done r hrN hgr
    have h3r : 3 ≤ (t.arena.size r).toNat := (D.live r ⟨hrN, hgr⟩).1
    refine ⟨(A3 r hrN).2.2, (A3 r hrN).2.1, d1, d2, fun ⟨x, hx, hnf⟩ => ?_, fun ⟨x, hx, y, hy, hxy, hnx, hny⟩ => ?_⟩
    · apply not_false_of_vNeg (u := t)
      exact d3 ⟨x, hx, vNeg_false_of_not_false hc hnf⟩
    · apply not_false_of_vNeg (u := t)
      exact d4 (show 2 < (t.arena.size r).toNat by omega)
        ⟨x, hx, y, hy, hxy, vNeg_false_of_not_false hc hnx, vNeg_false_of_not_false hc hny⟩
  · obtain ⟨E, hE, hEm, hcnt⟩ := hI.ent l
    refine ⟨E, hE, fun e he => ?_, fun r => ?_⟩
    · obtain ⟨n, hn, hgn, hc'⟩ := hEm e he
      exact ⟨n, (hliveT n).mpr ⟨hn, hgn⟩, hc'⟩
    · rw [hcnt r]
      by_cases h : r ∈ t.arena.chain 0 t.arena.sizeWards ∧ t.arena.garbage r = false
      · rw [ite_eq_left h]
        exact (ite_eq_left ((hliveT r).mpr h)).symm
      · rw [ite_eq_right h]
        exact (ite_eq_right (fun h' => h ((hliveT r).mp h'))).symm

/-- The rewatched state of factorization (empty trail, propagation position reset) is a search
  state with fewer models than the binary view of the dense state: the satisfied clauses have a
  true root-level literal, the others two non-false watched literals. -/
theorem resumeW_inv {S : Solver → Prop} {t T : Solver} (D : DI Φ S 0 false t) (ht : t.trailL = [])
    (hB : AllBinW t) (hmk : ∀ j, t.marks.get! j = 0) (hnv : NV t) (K : RKW t T) :
    SearchInv Φ T ∧ TRel (bv t) T := by
  have hY : SearchInv Φ { dsh t with propagate := 0 } := SearchInv.lowerProp D.shd D.level (Nat.zero_le _)
  have hc : t.Core := core_congr (v := dsh t) rfl rfl D.shd.inv.core
  have hWS0 := D.shd.inv.ws
  have hLv : (dsh t).LevelOK := D.shd.inv.levelOK
  have hWeq : ∀ l, (dsh t).watchesOf l = t.watchesOf l := fun l => by rw [dsh_watchesOf, binOnly_of_all _ (hB l)]
  have hEeq : ∀ l, (dsh t).entries l = t.entries l := fun l => by unfold entries; rw [hWeq]
  have hwsz : 2 * t.vars.toNat ≤ t.watches.size := by
    have := hWS0.watchesSize; simpa [dsh] using this
  have hm : T.marks = t.marks := by rw [K.shape]
  have hTa : T.asg = t.asg := by rw [K.shape]
  have hTv : T.vars = t.vars := by rw [K.shape]
  have hTp : T.propagate = 0 := by rw [K.shape]
  have hTf : T.frameTrail = t.frameTrail := by rw [K.shape]
  have hTfl : T.flags = t.flags := by rw [K.shape]
  have hTst : T.stats = t.stats := by rw [K.shape]
  have hIF : ∀ x, T.IsFalse x ↔ t.IsFalse x := fun x => by unfold IsFalse; rw [hTa]
  have hIT : ∀ x, T.IsTrue x ↔ t.IsTrue x := fun x => by unfold IsTrue; rw [hTa]
  have hTr : T.trailL = t.trailL := by unfold trailL; rw [hTa]
  have hS : T = { ({ dsh t with propagate := 0 } : Solver) with
      watches := T.watches, arena := T.arena, flags := T.flags, stats := T.stats, marks := T.marks } := by
    conv => lhs; rw [K.shape]
    rw [hm, hTfl, hTst]; rfl
  have hdl : ∀ l b r, WEntry.large b r ∉ t.entries l := fun l b r => by rw [← hEeq]; exact dsh_noLarge t l b r
  have hlv0 : ∀ x, t.IsTrue x → t.lvl x = 0 := fun x hx => by
    have := hLv.trueLe x hx
    have h0 : (dsh t).level = 0 := D.level
    rw [h0] at this
    exact Nat.le_zero.mp this
  -- the binary watches
  have hbinE : ∀ l y, WEntry.bin y ∈ T.entries l ↔ WEntry.bin y ∈ t.entries l := by
    intro l y
    obtain ⟨E, hE, hEm, _⟩ := K.ent l
    rw [hE, List.mem_append]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · obtain ⟨n, _, e⟩ := hEm _ h1; rcases e with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e
    · exact Or.inl
  have hbin : ∀ a b, T.BinWatched a b ↔ (dsh t).BinWatched a b := fun a b => by
    unfold BinWatched; rw [hEeq]; exact hbinE a b
  have hcntB : ∀ l y, (T.entries l).count (.bin y) = ((dsh t).entries l).count (.bin y) := by
    intro l y
    obtain ⟨E, hE, hEm, _⟩ := K.ent l
    rw [hE, List.count_append, hEeq]
    have : E.count (.bin y) = 0 := List.count_eq_zero.mpr (fun hm' => by
      obtain ⟨n, _, e⟩ := hEm _ hm'; rcases e with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e)
    omega
  -- the live clauses
  have h3 : ∀ r, T.LiveRef r → 3 ≤ (T.arena.size r).toNat := fun r hr => by
    obtain ⟨hsz, -⟩ := K.kept r hr
    rw [hsz]; exact (D.live r ((K.live r).mp hr)).1
  have hlitmem : ∀ r, T.LiveRef r → ∀ k, k < (T.arena.size r).toNat → T.arena.lit r k ∈ t.clauseL r := by
    intro r hr k hk
    obtain ⟨-, -, -, hperm, -⟩ := K.kept r hr
    exact hperm.subset (lit_mem_clauseL' hk)
  have hWS : T.WatchStruct := by
    refine ⟨K.words, fun l b r hm' => ?_, fun r hr => ?_, fun a b hab => ?_, ?_, by rw [K.wsz, hTv]; exact hwsz,
      by rw [hTv]; exact hWS0.varsBound, fun a b => by rw [hcntB, hcntB]; exact hWS0.binCnt a b, fun l hl => ?_⟩
    · obtain ⟨E, hE, hEm, _⟩ := K.ent l
      rw [hE] at hm'
      rcases List.mem_append.mp hm' with hm' | hm'
      · exact absurd hm' (hdl l b r)
      · obtain ⟨n, hn, e⟩ := hEm _ hm'
        have hs3 := h3 n hn
        rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · obtain ⟨eb, er⟩ := WEntry.large.inj e1
          subst er; subst eb
          exact ⟨hn.1, fun _ => ⟨Or.inl e2, lit_mem_clauseL' (by omega)⟩⟩
        · obtain ⟨eb, er⟩ := WEntry.large.inj e1
          subst er; subst eb
          exact ⟨hn.1, fun _ => ⟨Or.inr e2, lit_mem_clauseL' (by omega)⟩⟩
    · have hl := (K.live r).mp hr
      obtain ⟨hsz, -, hse, hperm, -⟩ := K.kept r hr
      obtain ⟨l3, lnd, lval⟩ := D.live r hl
      have hs3 := h3 r hr
      have hnd : (T.clauseL r).Nodup := hperm.nodup_iff.mpr lnd
      have hne : T.arena.lit r 0 ≠ T.arena.lit r 1 := nodup_lit01 hnd (by omega)
      have hcnt : ∀ l, countRef r (T.entries l) =
          (if l = T.arena.lit r 0 then 1 else 0) + (if l = T.arena.lit r 1 then 1 else 0) := by
        intro l
        obtain ⟨E, hE, _, hc'⟩ := K.ent l
        rw [hE, countRef_append, countRef_zero r _ (fun b => hdl l b r), hc' r,
          ite_eq_left (show r ∈ T.refsL ∧ T.arena.garbage r = false from hr), Nat.zero_add]
      refine ⟨hs3, hnd, by rw [hse]; decide, by rw [hse]; simp; omega, ?_, ?_, fun x hx => ?_⟩
      · show countRef r (T.entries (T.arena.lit r 0)) = 1
        rw [hcnt, ite_eq_left rfl, ite_eq_right hne]
      · show countRef r (T.entries (T.arena.lit r 1)) = 1
        rw [hcnt, ite_eq_left rfl, ite_eq_right (Ne.symm hne)]
      · unfold ValidLit; rw [hTv]; exact lval x (hperm.subset hx)
    · obtain ⟨k1, k2, k3, k4⟩ := hWS0.bin a b ((hbin a b).mp hab)
      exact ⟨(hbin b a).mpr k1, by unfold ValidLit; rw [hTv]; exact k2, by unfold ValidLit; rw [hTv]; exact k3, k4⟩
    · rw [show T.delayed = t.delayed by rw [K.shape]]; exact hWS0.delayed
    · obtain ⟨E, hE, hEm, _⟩ := K.ent l
      rw [hTv] at hl
      have h0 : t.entries l = [] := by rw [← hEeq]; exact hWS0.high l hl
      rw [hE, h0, List.nil_append]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨n, hn, e1⟩ := hEm _ he
      have hln := (K.live n).mp hn
      have hs3 := h3 n hn
      have hmem : l ∈ t.clauseL n := by
        rcases e1 with ⟨_, e2⟩ | ⟨_, e2⟩ <;> rw [e2]
        · exact hlitmem n hn 0 (by omega)
        · exact hlitmem n hn 1 (by omega)
      have := validLit_lt ((D.live n hln).2.2 l hmem); omega
  have hInDB : ∀ c, T.InDB c → (∃ r, T.LiveRef r ∧ c = T.clauseL r) ∨ (∃ a b, (dsh t).BinWatched a b ∧ c = [a, b]) := by
    intro c hc'
    rcases hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr ⟨a, b, (hbin a b).mp hab, rfl⟩
  have hYdb : ∀ a b, (dsh t).BinWatched a b → ({ dsh t with propagate := 0 } : Solver).InDB [a, b] :=
    fun a b hab => Or.inr ⟨a, b, hab, rfl⟩
  -- the database facts: the live clauses of `t` up to the order of their literals
  have hX : XInv T := by
    have hk1 : T.lastIrredundant = t.lastIrredundant := by rw [K.shape]
    have hk2 : T.firstReducible = t.firstReducible := by rw [K.shape]
    have hLS : LiveSub t T := fun r hr => ⟨(K.live r).mp hr, (K.kept r hr).2.1⟩
    refine ⟨D.li.mono hk1 hLS, ⟨D.fr.mono hk2 hLS, ?_⟩, fun r hr => ?_,
      fun a b hab => D.shd.x.btaut a b ((hbin a b).mp hab),
      D.rclr.mono (fun r hr => ⟨(K.live r).mp hr, K.rsn r hr⟩)⟩
    · rw [hk2, K.refs]
      rcases D.shd.x.fr.bnd with g | g
      · exact Or.inl g
      · refine Or.inr ?_
        have e : (dsh t).refsL = t.refsL := (gAll_spec _ D.lay).2.2.1
        rw [e] at g; exact g
    · obtain ⟨-, -, -, hperm, -⟩ := K.kept r hr
      exact fun x hx hn => D.taut r ((K.live r).mp hr) x (hperm.subset hx) (hperm.subset hn)
  have hsz : SzMono T { dsh t with propagate := 0 } := by
    rw [K.shape]
    exact SzMono.of_eq rfl rfl rfl rfl rfl (by simp only [dsh, Array.size_map]; exact K.wsz)
      (zm_size _).symm rfl rfl rfl rfl
  refine ⟨searchInv_live hY D.level hS (by rw [hTfl]; rfl) (by rw [hTfl]; rfl) (by rw [hm]; exact hmk)
    hsz K.lay ?_ hWS ?_ ?_ ?_ hX, ?_⟩
  · refine LLOK.congr (s := ({ dsh t with propagate := 0 } : Solver)) (by rw [K.shape]; rfl) ?_ hY.ll
    rw [K.refs]
    show t.arena.chain 0 t.arena.sizeWards = (gAll t.arena).chain 0 (gAll t.arena).sizeWards
    rw [(gAll_spec _ D.lay).2.2.1]
  · intro c hc'
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · obtain ⟨-, -, -, hperm, -⟩ := K.kept r hr
      exact (D.db r ((K.live r).mp hr)).perm (fun x hx => hperm.symm.subset hx)
    · exact hY.inv.db _ (hYdb a b hab)
  · intro c hc' x hx hxv
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · obtain ⟨-, -, -, hperm, -⟩ := K.kept r hr
      exact hnv r ((K.live r).mp hr) x (hperm.subset hx)
    · exact hY.act.db _ (hYdb a b hab) x hx (by rw [hTv] at hxv; exact hxv)
  · intro c hc'
    show T.InvSAt T.propagate c
    rw [hTp]
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hl := (K.live r).mp hr
      obtain ⟨hsz', hred, -, hperm, hnf0, hsec⟩ := K.kept r hr
      have hs3 := h3 r hr
      by_cases hsat : ∃ x ∈ t.clauseL r, t.IsTrue x
      · -- a satisfied clause: its true literal is on the root level
        obtain ⟨x, hx, hxt⟩ := hsat
        have hx' : x ∈ T.clauseL r := hperm.symm.subset hx
        have hxt' : T.IsTrue x := (hIT x).mpr hxt
        have hxl : T.lvl x = 0 := by unfold lvl; rw [hTa]; exact hlv0 x hxt
        exact ⟨fun _ _ _ _ _ _ _ _ => ⟨x, hx', hxt', by rw [hxl]; exact Nat.zero_le _⟩,
          fun _ _ _ _ _ _ _ => ⟨x, hx', hxt', by rw [hxl]; exact Nat.zero_le _⟩,
          fun _ _ _ _ _ _ _ _ => ⟨x, hx', hxt', by rw [hxl]; exact Nat.zero_le _⟩⟩
      have hFF : ∀ w k, T.PropFalseAt 0 w k → t.IsFalse w := by
        rintro w k ⟨hf, ⟨p, -, hp, -⟩ | ⟨-, -, -⟩⟩
        · omega
        · exact (hIF w).mp hf
      -- an unsatisfied clause has two non-false literals
      have htwo : ∃ x ∈ t.clauseL r, ∃ y ∈ t.clauseL r, x ≠ y ∧ ¬ t.IsFalse x ∧ ¬ t.IsFalse y := by
        cases hrd : t.arena.redundant r
        · rcases D.good r hl hrd with ⟨x, hx, hxt⟩ | h2 | ⟨x, hx, p, hp, hpt⟩
          · exact absurd ⟨x, hx, hxt⟩ hsat
          · exact h2
          · rw [ht] at hpt; cases hpt
        · rcases D.red r hl hrd with ⟨x, hx, hxt⟩ | ⟨n0, n1⟩
          · exact absurd ⟨x, hx, hxt⟩ hsat
          · have h3t : 3 ≤ (t.arena.size r).toNat := (D.live r hl).1
            refine ⟨t.arena.lit r 0, lit_mem_clauseL' (by omega), t.arena.lit r 1, lit_mem_clauseL' (by omega),
              nodup_lit01 (D.live r hl).2.1 (by omega), fun hf => n0 ⟨hf, by rw [ht]; simp⟩,
              fun hf => n1 ⟨hf, by rw [ht]; simp⟩⟩
      have hno0 : ¬ t.IsFalse (T.arena.lit r 0) := by
        obtain ⟨x, hx, -, -, -, hnx, -⟩ := htwo
        exact hnf0 ⟨x, hx, hnx⟩
      have hno1 : ¬ t.IsFalse (T.arena.lit r 1) := hsec htwo
      refine ⟨fun w0 w1 rest he k0 k1 f0 _ => ?_, fun w0 w1 rest he k f1 _ => ?_,
        fun w0 w1 x rest he k f0 _ => ?_⟩
      · obtain ⟨e0, -⟩ := litsL_cons2 he
        exact absurd (by rw [e0]; exact hFF _ _ f0) hno0
      · obtain ⟨-, e1⟩ := litsL_cons2 he
        exact absurd (by rw [e1]; exact hFF _ _ f1) hno1
      · obtain ⟨e0, -⟩ := litsL_cons2 he
        exact absurd (by rw [e0]; exact hFF _ _ f0) hno0
    · rw [invSAt_congr (t := T) (s := ({ dsh t with propagate := 0 } : Solver)) (by rw [hTa]; rfl) (by rw [hTf]; rfl)]
      exact hY.invS _ (hYdb a b hab)
  · -- coverage
    refine TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y ?_⟩)
      (by rw [K.shape]; rfl) (by rw [K.shape]; rfl) (by rw [K.shape]; rfl)
    · rcases hd with ⟨x, hx, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
      · have hT : T.LiveRef x := (K.live x).mpr hx
        obtain ⟨-, hred', -, hperm, -⟩ := K.kept x hT
        obtain ⟨y, hy, hyt⟩ := hτ.irr (T.clauseL x) (Or.inl ⟨x, hT, by rw [hred']; exact hred, rfl⟩)
        exact ⟨y, hperm.subset hy, hyt⟩
      · exact hτ.irr [a, b] (Or.inr ⟨a, b, (hbin a b).mpr ((dsh_bin t a b).mpr ((bv_bin t a b).mp hab)), rfl⟩)
    · exact (rootTrue_congr hTa y).mpr hy

end Resume

/-! ### `kissat_resume_sparse_mode` at the end of `run_factorization` -/

/-- Removing the large watches keeps the binary view. -/
theorem flushLargeConnected_bv (t : Solver) : bv t.flushLargeConnected = bv t := by
  obtain ⟨W, e, hs, hlow, hhigh⟩ := flushLargeConnected_bin t
  rw [e]
  show ({ t with watches := W.map binOnly } : Solver) = { t with watches := t.watches.map binOnly }
  have hW : W.map binOnly = t.watches.map binOnly := by
    apply Array.ext (by simp [hs])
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
  rw [hW]

/-- `kissat_resume_sparse_mode` of a consistent state is the final propagation of the rewatched
  state. -/
theorem resumeSparseModeG_eq_propRoot (t : Solver) (irr : U32Vec) (hc : t.inconsistent = false) :
    t.resumeSparseModeG irr = propRoot (t.resumeState irr) := by
  unfold resumeSparseModeG
  rw [ite_eq_right (by rw [hc]; simp)]
  rfl

/-- The rewatched state of `kissat_resume_sparse_mode (solver, false, 0)` on the dense state of
  factorization, before the propagation: a search state at the root with the empty trail, covered
  by the binary view of the dense state, with the binary watches before the large ones. -/
theorem factor_rewatch {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {t : Solver}
    (hI : FI Φ0 E Φ t) (hm : ∀ j, t.marks.get! j = 0) :
    SearchInv Φ (t.resumeState .empty) ∧ TRel (bv t) (t.resumeState .empty) ∧
    (t.resumeState .empty).level = 0 ∧ (t.resumeState .empty).asg = t.asg ∧
    (t.resumeState .empty).overflowed = t.overflowed ∧
    (t.resumeState .empty).outOfResources = t.outOfResources ∧ (t.resumeState .empty).notPorted = t.notPorted ∧
    (t.resumeState .empty).vars = t.vars ∧
    AllBF (2 * (t.resumeState .empty).vars.toNat) (t.resumeState .empty).watches := by
  obtain ⟨D0, e0, hB0⟩ := hI.di.flushLarge
  have hbv := flushLargeConnected_bv t
  have hrwb : ∀ u : Solver, u.resumeWatchingIrredundantBinaries .empty = u := fun u => by
    rw [resumeWatchingIrredundantBinaries_eq]; rfl
  have hvb : t.vars.toNat < 2 ^ 30 := hI.di.shd.inv.ws.varsBound
  unfold resumeState
  rw [hrwb]
  generalize t.flushLargeConnected = t0 at D0 e0 hB0 hbv
  have K := resumeW_rk D0 hB0
  have ht0 : t0.trailL = [] := by
    have : t0.trailL = t.trailL := by unfold trailL; rw [e0]
    rw [this]; exact hI.trail
  have hm0 : ∀ j, t0.marks.get! j = 0 := fun j => by
    have : t0.marks = t.marks := by rw [e0]
    rw [this]; exact hm j
  have hnv0 : NV t0 := by
    rw [e0]; exact hI.nv
  obtain ⟨hS, hTR⟩ := resumeW_inv D0 ht0 hB0 hm0 hnv0 K
  have hbf : AllBF (2 * t0.vars.toNat) ({ t0 with watching := true } : Solver).watches := by
    intro j hj
    apply bfl_bin
    have hv0 : t0.vars = t.vars := by rw [e0]
    have := hB0 (UInt32.ofNat j)
    unfold watchesOf at this
    rwa [UInt32.toNat_ofNat_of_lt' (by rw [hv0] at hj; show j < 4294967296; omega)] at this
  obtain ⟨wb, wv⟩ := watchLargeClauses_bf ({ t0 with watching := true } : Solver) D0.lay hbf
  generalize hT : ({ ({ t0 with watching := true } : Solver).watchLargeClauses with propagate := 0 } : Solver) = T
    at K hS hTR
  have eT : ∀ {α : Type} (g : Solver → α), g T = g ({ t0 with
      watching := true, propagate := 0, arena := T.arena, watches := T.watches } : Solver) := fun g => by
    rw [← K.shape]
  have et : ∀ {α : Type} (g : Solver → α), g t0 = g ({ t with watches := t0.watches } : Solver) :=
    fun g => by rw [← e0]
  refine ⟨hS, hbv ▸ hTR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eT Solver.level]; exact D0.level
  · rw [eT Solver.asg]; exact et Solver.asg
  · rw [eT Solver.overflowed]; exact et Solver.overflowed
  · rw [eT Solver.outOfResources]; exact et Solver.outOfResources
  · rw [eT Solver.notPorted]; exact et Solver.notPorted
  · rw [eT Solver.vars]; exact et Solver.vars
  · rw [← hT]
    show AllBF (2 * ({ t0 with watching := true } : Solver).watchLargeClauses.vars.toNat)
      ({ t0 with watching := true } : Solver).watchLargeClauses.watches
    rw [wv]; exact wb

/-- The certificate of `kissat_resume_sparse_mode (solver, false, 0)` at the end of
  `run_factorization`. -/
theorem factor_resumePre {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {t : Solver}
    (hI : FI Φ0 E Φ t) (hm : ∀ j, t.marks.get! j = 0) : ResumePre t .empty := fun _ => by
  have hS := (factor_rewatch hI hm).1
  exact propPre_of_sinv hS.inv hS.invS

/-- `kissat_resume_sparse_mode (solver, false, 0)` at the end of `run_factorization` (factor.c):
  the trail is empty, so the propagation changes nothing; the result is a propagated search state
  at the root covered by the binary view of the dense state, with the binary watches before the
  large ones. -/
theorem factor_resume {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {t : Solver}
    (hI : FI Φ0 E Φ t) (hm : ∀ j, t.marks.get! j = 0) (h : ResumePre t .empty) :
    ((t.resumeSparseMode .empty h).inconsistent = true → ¬ ∃ β, Φ β) ∧
    ((t.resumeSparseMode .empty h).inconsistent = false → SearchInv Φ (t.resumeSparseMode .empty h) ∧
      (t.resumeSparseMode .empty h).propagate = (t.resumeSparseMode .empty h).trailL.length ∧
      (t.resumeSparseMode .empty h).asg.unflushed = 0 ∧ CovRel (bv t) (t.resumeSparseMode .empty h) ∧
      AllBF (2 * (t.resumeSparseMode .empty h).vars.toNat) (t.resumeSparseMode .empty h).watches) ∧
    (t.resumeSparseMode .empty h).level = 0 ∧
    (t.resumeSparseMode .empty h).outOfResources = t.outOfResources ∧
    (t.resumeSparseMode .empty h).notPorted = t.notPorted := by
  obtain ⟨hS, hTR, hl, ha, -, ho, hn, -, hbf⟩ := factor_rewatch hI hm
  rw [resumeSparseMode_eqG, resumeSparseModeG_eq_propRoot t .empty hI.di.incons]
  generalize t.resumeState .empty = T at hS hTR hl ha ho hn hbf
  obtain ⟨r1, r2, r3, -, r5, r6⟩ := propRoot_spec hS hl
  have hTt : T.trailL = [] := by unfold trailL; rw [ha]; exact hI.trail
  have htr : T.asg.trail.size = 0 := by rw [← length_trailL, hTt]; rfl
  have huf : T.asg.unflushed = 0 := by
    have hcnt := (ufCount_iff T).mp hS.inv.rsizes.ufc
    rw [hTt] at hcnt
    exact UInt32.toNat_inj.mp (by rw [← hcnt]; rfl)
  have hsf : SFr (propRoot T) T := by
    unfold propRoot
    split
    · exact probingPropagate_empty _ htr huf
    · exact searchPropagate_empty _ htr huf
  refine ⟨r1, fun hi => ?_, r3, r5.trans ho, r6.trans hn⟩
  obtain ⟨g1, g2, g3⟩ := r2 hi
  refine ⟨g1, g2, by rw [hsf.same.asg]; exact huf, hTR.covRel.trans (g3.cov g1.inv.core), ?_⟩
  rw [hsf.same.watches, hsf.same.vars]; exact hbf

end Solver
end LeanKissat
