import LeanKissat.Proofs.Justify

/-!
# `determine_representatives`: the strongly connected components

The binary implication graph of a solver state: an edge `u → v` for every binary watch `v` in
the watch list of `NOT u` (the clause `NOT u ∨ v`) between active literals. `drWork` is Tarjan's
algorithm with an explicit work stack. This file shows that the representatives it computes are
the smallest literals of the strongly connected components.
-/

namespace LeanKissat
namespace Solver

/-! ### The graph -/

/-- The binary others of parsed watch entries. -/
def binOthers : List WEntry → List Lit
  | [] => []
  | .bin o :: es => o :: binOthers es
  | .large _ _ :: es => binOthers es

theorem mem_binOthers {es : List WEntry} {o : Lit} : o ∈ binOthers es ↔ WEntry.bin o ∈ es := by
  induction es with
  | nil => simp [binOthers]
  | cons e es ih =>
    cases e with
    | bin o' => simp only [binOthers, List.mem_cons, ih, WEntry.bin.injEq]
    | large b r => simp only [binOthers, List.mem_cons, ih, reduceCtorEq, false_or]

/-- The successors of `lit`: the active binary others of the watches of `NOT lit`. -/
def succ (s : Solver) (lit : Lit) : List Lit :=
  (binOthers (s.entries (NOT lit))).filter (fun o => s.isActive (IDX o))

/-- An edge of the binary implication graph. -/
def Edge (s : Solver) (u v : Lit) : Prop := s.isActive (IDX u) = true ∧ v ∈ s.succ u

/-- Reachability in the binary implication graph. -/
inductive Reach (s : Solver) : Lit → Lit → Prop where
  | refl (u : Lit) : Reach s u u
  | step {u v w : Lit} : Edge s u v → Reach s v w → Reach s u w

theorem Reach.trans {s : Solver} {u v w : Lit} (h1 : Reach s u v) (h2 : Reach s v w) : Reach s u w := by
  induction h1 with
  | refl => exact h2
  | step e _ ih => exact .step e (ih h2)

theorem Reach.single {s : Solver} {u v : Lit} (e : Edge s u v) : Reach s u v := .step e (.refl v)

theorem mem_succ {s : Solver} {u v : Lit} : v ∈ s.succ u ↔ s.BinWatched (NOT u) v ∧ s.isActive (IDX v) = true := by
  unfold succ BinWatched; rw [List.mem_filter, mem_binOthers]

/-- With symmetric binary watches, edges contrapose. -/
theorem Edge.contra {s : Solver} (hsym : ∀ a b, s.BinWatched a b → s.BinWatched b a) {u v : Lit} (e : Edge s u v) :
    Edge s (NOT v) (NOT u) := by
  obtain ⟨hu, hv⟩ := e
  obtain ⟨hw, ha⟩ := mem_succ.mp hv
  refine ⟨by rw [IDX_NOT]; exact ha, mem_succ.mpr ⟨by rw [NOT_NOT]; exact hsym _ _ hw, by rw [IDX_NOT]; exact hu⟩⟩

theorem Reach.contra {s : Solver} (hsym : ∀ a b, s.BinWatched a b → s.BinWatched b a) {u v : Lit} (h : Reach s u v) :
    Reach s (NOT v) (NOT u) := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact ih.trans (.single (e.contra hsym))

/-- Reachability is implication under every model of `Φ` implying the binary clauses. -/
theorem Reach.implied {Φ : (Nat → Bool) → Prop} {s : Solver} (hdb : ∀ a b, s.BinWatched a b → Implied Φ [a, b])
    {u v : Lit} (h : Reach s u v) : Implied Φ [NOT u, v] := by
  induction h with
  | refl u =>
    intro β _
    cases e : litVal β u
    · exact ⟨NOT u, by simp, by rw [litVal_NOT, e]; rfl⟩
    · exact ⟨u, by simp, e⟩
  | @step u w v e _ ih =>
    intro β hβ
    obtain ⟨x, hx, hxv⟩ := ih β hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · obtain ⟨y, hy, hyv⟩ := hdb _ _ (mem_succ.mp e.2).1 β hβ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨_, by simp, hyv⟩
      · rw [litVal_NOT] at hxv; rw [hyv] at hxv; simp at hxv
    · exact ⟨_, by simp, hxv⟩

/-! ### The loops over a watch list -/

theorem parseWatches_bin {w : UInt32} {rest : List UInt32} (h : watchIsBinary w = true) :
    parseWatches (w :: rest) = .bin (watchLit w) :: parseWatches rest := by
  rw [parseWatches.eq_def]; simp only [h, ite_true]

theorem parseWatches_large {w t : UInt32} {rest : List UInt32} (h : watchIsBinary w = false) :
    parseWatches (w :: t :: rest) = .large (watchLit w) (watchRef t) :: parseWatches rest := by
  rw [parseWatches.eq_def]; simp only [h, Bool.false_eq_true, ite_false]

theorem wordsOK_bin {w : UInt32} {rest : List UInt32} (h : watchIsBinary w = true) :
    WordsOK (w :: rest) ↔ WordsOK rest := by
  rw [WordsOK.eq_def]; simp only [h, ite_true]

theorem wordsOK_large {w t : UInt32} {rest : List UInt32} (h : watchIsBinary w = false) :
    WordsOK (w :: t :: rest) ↔ watchIsBinary t = false ∧ WordsOK rest := by
  rw [WordsOK.eq_def]; simp only [h, Bool.false_eq_true, ite_false]

theorem wordsOK_large_nil {w : UInt32} (h : watchIsBinary w = false) : ¬ WordsOK [w] := by
  rw [WordsOK.eq_def]; simp only [h, Bool.false_eq_true, ite_false]; exact id

theorem drop_eq_cons_getElem {L : List UInt32} {j : Nat} (hj : j < L.length) : L.drop j = L[j] :: L.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons hj]

theorem drPushOthers_eq (s : Solver) (mark : Array UInt32) (ws : WVec) :
    ∀ j work, WordsOK (ws.data.toList.drop j) →
      (drPushOthers s mark ws j work).toList =
        work.toList ++ (binOthers (parseWatches (ws.data.toList.drop j))).filter
          (fun o => s.isActive (IDX o) && mark[o.toNat]! == 0) := by
  intro j work hW
  fun_induction drPushOthers s mark ws j work with
  | case1 j work h w hb other work' ih =>
    have hj : j < ws.data.toList.length := by rw [Array.length_toList]; exact h
    have hw : ws.data.toList[j] = w := by simp only [Array.getElem_toList]; rfl
    rw [drop_eq_cons_getElem hj, hw] at hW
    rw [drop_eq_cons_getElem hj, hw, parseWatches_bin hb]
    rw [wordsOK_bin hb] at hW
    rw [ih hW]
    simp only [binOthers, List.filter_cons, work']
    split
    · simp [other]
    · rfl
  | case2 j work h w hb ih =>
    have hj : j < ws.data.toList.length := by rw [Array.length_toList]; exact h
    have hw : ws.data.toList[j] = w := by simp only [Array.getElem_toList]; rfl
    have hb' : watchIsBinary w = false := by simpa using hb
    rw [drop_eq_cons_getElem hj, hw] at hW
    have hj1 : j + 1 < ws.data.toList.length := by
      apply Classical.byContradiction; intro hn
      rw [List.drop_eq_nil_of_le (by omega)] at hW
      exact wordsOK_large_nil hb' hW
    rw [drop_eq_cons_getElem hj1] at hW
    rw [drop_eq_cons_getElem hj, hw, drop_eq_cons_getElem hj1, parseWatches_large hb']
    rw [wordsOK_large hb'] at hW
    rw [ih (by rw [show j + 2 = j + 1 + 1 by omega]; exact hW.2)]
    simp only [binOthers]
  | case3 j work h =>
    have : ws.data.toList.length ≤ j := by rw [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le this]; simp [parseWatches, binOthers]

/-- The smallest `reach` over the active binary others (and `r`). -/
theorem drMinReach_spec (s : Solver) (reach : Array UInt32) (ws : WVec) :
    ∀ j r, WordsOK (ws.data.toList.drop j) →
      let L := (binOthers (parseWatches (ws.data.toList.drop j))).filter (fun o => s.isActive (IDX o))
      drMinReach s reach ws j r ≤ r ∧ (∀ o ∈ L, drMinReach s reach ws j r ≤ reach[o.toNat]!) ∧
        (drMinReach s reach ws j r = r ∨ ∃ o ∈ L, drMinReach s reach ws j r = reach[o.toNat]!) := by
  intro j r hW
  fun_induction drMinReach s reach ws j r with
  | case1 j r h w hb other r' ih =>
    have hj : j < ws.data.toList.length := by rw [Array.length_toList]; exact h
    have hw : ws.data.toList[j] = w := by simp only [Array.getElem_toList]; rfl
    rw [drop_eq_cons_getElem hj, hw] at hW
    rw [wordsOK_bin hb] at hW
    obtain ⟨i1, i2, i3⟩ := ih hW
    dsimp only
    rw [drop_eq_cons_getElem hj, hw, parseWatches_bin hb]
    simp only [binOthers, List.filter_cons]
    have hr' : r' ≤ r ∧ (s.isActive (IDX other) = true → r' ≤ reach[other.toNat]!) ∧
        (r' = r ∨ (s.isActive (IDX other) = true ∧ r' = reach[other.toNat]!)) := by
      simp only [r']
      split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨UInt32.le_of_lt hc.2, fun _ => UInt32.le_refl _, Or.inr ⟨hc.1, rfl⟩⟩
      · rename_i hc
        refine ⟨UInt32.le_refl _, fun ha => ?_, Or.inl rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
        exact UInt32.not_lt.mp (hc ha)
    obtain ⟨r1, r2, r3⟩ := hr'
    refine ⟨UInt32.le_trans i1 r1, fun o ho => ?_, ?_⟩
    · split at ho
      · rcases List.mem_cons.mp ho with rfl | ho
        · rename_i hc; exact UInt32.le_trans i1 (r2 hc)
        · exact i2 o ho
      · exact i2 o ho
    · rcases i3 with e | ⟨o, ho, e⟩
      · rcases r3 with e' | ⟨ha, e'⟩
        · exact Or.inl (e.trans e')
        · right; refine ⟨other, ?_, e.trans e'⟩; rw [ite_eq_left ha]; exact List.mem_cons_self
      · right; refine ⟨o, ?_, e⟩; split
        · exact List.mem_cons_of_mem _ ho
        · exact ho
  | case2 j r h w hb ih =>
    have hj : j < ws.data.toList.length := by rw [Array.length_toList]; exact h
    have hw : ws.data.toList[j] = w := by simp only [Array.getElem_toList]; rfl
    have hb' : watchIsBinary w = false := by simpa using hb
    rw [drop_eq_cons_getElem hj, hw] at hW
    have hj1 : j + 1 < ws.data.toList.length := by
      apply Classical.byContradiction; intro hn
      rw [List.drop_eq_nil_of_le (by omega)] at hW
      exact wordsOK_large_nil hb' hW
    rw [drop_eq_cons_getElem hj1] at hW
    rw [wordsOK_large hb'] at hW
    have := ih (by rw [show j + 2 = j + 1 + 1 by omega]; exact hW.2)
    dsimp only at this ⊢
    rw [drop_eq_cons_getElem hj, hw, drop_eq_cons_getElem hj1, parseWatches_large hb']
    simp only [binOthers]
    rw [show j + 2 = j + 1 + 1 by omega] at this
    exact this
  | case3 j r h =>
    have : ws.data.toList.length ≤ j := by rw [Array.length_toList]; exact Nat.le_of_not_lt h
    dsimp only
    rw [List.drop_eq_nil_of_le this]
    simp [parseWatches, binOthers]

/-! ### The state of the search -/

/-- The hypotheses on the graph of `s` (literals below `n`). -/
structure GHyp (s : Solver) (n : Nat) : Prop where
  words : ∀ l, WordsOK (s.watchesOf l).data.toList
  sym : ∀ a b, s.BinWatched a b → s.BinWatched b a
  lt : ∀ a b, s.BinWatched a b → a.toNat < n ∧ b.toNat < n
  act : ∀ l : Lit, s.isActive (IDX l) = true → l.toNat < n
  small : n < 2 ^ 31
  even : n % 2 = 0

theorem GHyp.succ_lt {s : Solver} {n : Nat} (h : GHyp s n) {u v : Lit} (hv : v ∈ s.succ u) : v.toNat < n :=
  (h.lt _ _ (mem_succ.mp hv).1).2

theorem succ_act {s : Solver} {u v : Lit} (hv : v ∈ s.succ u) : s.isActive (IDX v) = true :=
  (mem_succ.mp hv).2

theorem pushOthers_toList {s : Solver} {n : Nat} (h : GHyp s n) (mark : Array UInt32) (lit : Lit)
    (work : Array UInt32) :
    (drPushOthers s mark (s.watchesOf (NOT lit)) 0 work).toList =
      work.toList ++ (s.succ lit).filter (fun o => mark[o.toNat]! == 0) := by
  rw [drPushOthers_eq s mark _ 0 work (by simpa using h.words (NOT lit))]
  unfold succ entries
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro o _; rw [Bool.and_comm]

theorem minReach_spec {s : Solver} {n : Nat} (h : GHyp s n) (reach : Array UInt32) (lit : Lit) (r : UInt32) :
    drMinReach s reach (s.watchesOf (NOT lit)) 0 r ≤ r ∧
    (∀ o ∈ s.succ lit, drMinReach s reach (s.watchesOf (NOT lit)) 0 r ≤ reach[o.toNat]!) ∧
    (drMinReach s reach (s.watchesOf (NOT lit)) 0 r = r ∨
      ∃ o ∈ s.succ lit, drMinReach s reach (s.watchesOf (NOT lit)) 0 r = reach[o.toNat]!) := by
  have := drMinReach_spec s reach (s.watchesOf (NOT lit)) 0 r (by simpa using h.words (NOT lit))
  simp only [List.drop_zero] at this
  exact this

/-- The mark (discovery time, `0` if not visited) of `l`. -/
def mkD (d : SubstDR) (l : Lit) : Nat := (d.mark[l.toNat]!).toNat
/-- The reach (lowlink) of `l`. -/
def rcD (d : SubstDR) (l : Lit) : Nat := (d.reach[l.toNat]!).toNat
/-- The representative of `l`. -/
def rpD (d : SubstDR) (l : Lit) : Lit := d.repr[l.toNat]!

/-- `l` is visited. -/
def Vis (d : SubstDR) (l : Lit) : Prop := mkD d l ≠ 0
/-- `l` is visited and its component is complete. -/
def Pop (d : SubstDR) (l : Lit) : Prop := Vis d l ∧ l ∉ d.scc.toList

/-- A frame of the depth-first search: an active literal, its pending successors and the finished
  literals above it on the component stack. -/
abbrev Blk := Lit × List Lit × List Lit

/-- The work stack of the frames `bs` above the pending roots `Q0`. -/
def wOf (Q0 : List Lit) (bs : List Blk) : List Lit := Q0 ++ bs.flatMap (fun b => b.1 :: INVALID_LIT :: b.2.1)
/-- The component stack of the frames `bs`. -/
def sOf (bs : List Blk) : List Lit := bs.flatMap (fun b => b.1 :: b.2.2)

/-- Every literal of the list is a successor of the previous one. -/
def ChainL (s : Solver) : List Lit → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ∈ s.succ a ∧ ChainL s (b :: rest)

theorem chainL_concat (s : Solver) : ∀ (L : List Lit) (x : Lit),
    ChainL s (L ++ [x]) ↔ ChainL s L ∧ ∀ a ∈ L.getLast?, x ∈ s.succ a
  | [], x => by simp [ChainL]
  | [a], x => by simp [ChainL]
  | a :: b :: rest, x => by
    have := chainL_concat s (b :: rest) x
    simp only [List.cons_append, ChainL] at this ⊢
    rw [this]
    simp only [List.getLast?_cons_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- A unit of the search: implied, below `n` and of an active variable. -/
def UOK (Φ : (Nat → Bool) → Prop) (s : Solver) (n : Nat) (x : Lit) : Prop :=
  Implied Φ [x] ∧ x.toNat < n ∧ s.isActive (IDX x) = true

/-- The invariant of the search across roots: visited literals have distinct marks, the completed
  components (`pc` numbers them in completion order) are closed under successors and mutually
  reachable with their representative, the smallest member; units are implied. -/
structure DG (Φ : (Nat → Bool) → Prop) (s : Solver) (n : Nat) (d : SubstDR) (pc : Lit → Nat) (P : Nat) : Prop where
  szm : d.mark.size = n
  szr : d.reach.size = n
  szp : d.repr.size = n
  cnt : d.reached.toNat = (List.range n).countP (fun i => mkD d (UInt32.ofNat i) ≠ 0)
  mkle : ∀ l, mkD d l ≤ d.reached.toNat
  inj : ∀ l l', l.toNat < n → l'.toNat < n → Vis d l → mkD d l = mkD d l' → l = l'
  vact : ∀ l, Vis d l → s.isActive (IDX l) = true
  pop : ∀ l, Pop d l → rcD d l = UINT_MAX.toNat ∧ Reach s l (rpD d l) ∧ Reach s (rpD d l) l ∧ Pop d (rpD d l) ∧
    pc (rpD d l) = pc l
  cls : ∀ l l', Pop d l → Pop d l' → (pc l = pc l' ↔ rpD d l = rpD d l')
  min : ∀ l l', Pop d l → Pop d l' → pc l = pc l' → rpD d l ≤ l'
  clos : ∀ l, Pop d l → ∀ y ∈ s.succ l, Pop d y ∧ pc y ≤ pc l
  pcb : ∀ l, Pop d l → pc l < P
  npop : ∀ l : Lit, l.toNat < n → ¬ Pop d l → rpD d l = INVALID_LIT
  compl : ∀ l, Pop d l → Pop d (NOT l) → rpD d l ≠ rpD d (NOT l)
  units : ∀ x ∈ d.units.toList, UOK Φ s n x

/-- The invariant of the search from `root` (marks of this search are at least `M`): the frames
  `bs` describe the work and component stacks. -/
structure DFr (s : Solver) (n : Nat) (root : Lit) (M : Nat) (d : SubstDR) (Q0 : List Lit) (bs : List Blk) : Prop where
  w : d.work.toList = wOf Q0 bs
  sc : d.scc.toList = sOf bs
  q0 : (bs = [] ∧ ((Q0 = [] ∧ Vis d root) ∨ (Q0 = [root] ∧ ¬ Vis d root))) ∨ (bs ≠ [] ∧ Q0 = [])
  hd : ∀ b rest, bs = b :: rest → b.1 = root
  ch : ChainL s (bs.map (·.1))
  b1 : ∀ b ∈ bs, ∀ y ∈ b.2.1, y ∈ s.succ b.1
  b2 : ∀ b ∈ bs, ∀ y ∈ s.succ b.1, Vis d y ∨ y ∈ b.2.1
  b3 : ∀ b ∈ bs, rcD d b.1 = mkD d b.1
  b4 : ∀ b ∈ bs, ∀ v ∈ b.2.2, rcD d v < mkD d v
  b5 : ∀ b ∈ bs, ∀ v ∈ b.2.2, ∃ y ∈ s.succ b.1, y ∈ b.2.2 ∧ rcD d y ≤ rcD d v
  l1 : ∀ b ∈ bs, ∀ v ∈ b.2.2, ∀ y ∈ s.succ v, Pop d y ∨ (y ∈ sOf bs ∧ rcD d v ≤ mkD d y)
  srt : (sOf bs).Pairwise (fun u v => mkD d u < mkD d v)
  rch : (sOf bs).Pairwise (Reach s)
  s3 : ∀ v ∈ sOf bs, M ≤ mkD d v ∧ rcD d v ≤ mkD d v ∧ ∃ w ∈ sOf bs, mkD d w = rcD d v ∧ Reach s v w
  rt : ∀ v, M ≤ mkD d v → Reach s root v
  cur : ∀ v, Vis d v → mkD d v < M → Pop d v
  rootAct : s.isActive (IDX root) = true
  Mpos : 1 ≤ M
  Mle : M ≤ d.reached.toNat + 1

/-! ### Bookkeeping -/

theorem arr_get_set (a : Array UInt32) (i : Nat) (v : UInt32) (j : Nat) :
    (a.set! i v)[j]! = if j = i ∧ i < a.size then v else a[j]! := by
  by_cases h : j = i
  · subst h
    by_cases hi : j < a.size
    · rw [Array.getElem!_set!_self _ _ _ hi]; simp [hi]
    · simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi]
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h)]; simp [h]

theorem arr_get_oob (a : Array UInt32) (j : Nat) (h : a.size ≤ j) : a[j]! = 0 := by
  rw [getElem!_neg a j (by omega)]; rfl

theorem back!_of_toList {a : Array UInt32} {l : List UInt32} {x : UInt32} (h : a.toList = l ++ [x]) :
    a.back! = x := by
  have hs : a.size = l.length + 1 := by rw [← Array.length_toList, h]; simp
  rw [Array.back!_eq_back?]; simp only [Array.back?, hs, Nat.add_sub_cancel]
  rw [← Array.getElem?_toList, h]; simp

theorem wOf_concat (Q0 : List Lit) (bs : List Blk) (b : Blk) :
    wOf Q0 (bs ++ [b]) = wOf Q0 bs ++ b.1 :: INVALID_LIT :: b.2.1 := by
  unfold wOf; rw [List.flatMap_append]; simp

theorem sOf_concat (bs : List Blk) (b : Blk) : sOf (bs ++ [b]) = sOf bs ++ b.1 :: b.2.2 := by
  unfold sOf; rw [List.flatMap_append]; simp

theorem mem_sOf {bs : List Blk} {v : Lit} : v ∈ sOf bs ↔ ∃ b ∈ bs, v = b.1 ∨ v ∈ b.2.2 := by
  unfold sOf; rw [List.mem_flatMap]; simp only [List.mem_cons]

theorem countP_range_succ_one (f g : Nat → Bool) (k N : Nat) (hfg : ∀ i, i < N → i ≠ k → f i = g i) (hf : f k = false)
    (hg : g k = true) : ∀ n, n ≤ N → k < n → (List.range n).countP g = (List.range n).countP f + 1 := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro hN h
    rw [List.range_succ, List.countP_append, List.countP_append]
    by_cases hk : k = n
    · subst hk
      have e : (List.range k).countP g = (List.range k).countP f :=
        List.countP_congr (fun i hi => by rw [hfg i (by simp at hi; omega) (by simp at hi; omega)])
      simp [e, hf, hg]
    · rw [ih (by omega) (by omega)]
      have : List.countP g [n] = List.countP f [n] := by simp [hfg n (by omega) (Ne.symm hk)]
      omega

theorem vis_lt {d : SubstDR} {n : Nat} (hm : d.mark.size = n) {l : Lit} (h : Vis d l) : l.toNat < n := by
  apply Classical.byContradiction; intro hn
  apply h; unfold mkD; rw [arr_get_oob _ _ (by omega)]; rfl

theorem ofNat_toNat_lit {n : Nat} (hn : n < 2 ^ 31) {i : Nat} (hi : i < n) : (UInt32.ofNat i).toNat = i :=
  UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)

theorem reached_le {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} {d : SubstDR} {pc : Lit → Nat} {P : Nat}
    (h : DG Φ s n d pc P) : d.reached.toNat ≤ n := by
  rw [h.cnt]; have := List.countP_le_length (p := fun i => Decidable.decide (mkD d (UInt32.ofNat i) ≠ 0)) (l := List.range n)
  simpa using this

theorem invalid_ne_lt {n : Nat} (hn : n < 2 ^ 31) {y : Lit} (hy : y.toNat < n) : y ≠ INVALID_LIT := by
  intro e; subst e; simp [INVALID_LIT] at hy; omega

/-- The top of a non-empty work stack. -/
theorem top_cases {s : Solver} {n : Nat} {root : Lit} {M : Nat} {d : SubstDR} {Q0 : List Lit} {bs : List Blk}
    (hl : DFr s n root M d Q0 bs) {Wp : List Lit} {y : Lit} (hw : d.work.toList = Wp ++ [y]) :
    (bs = [] ∧ Q0 = [root] ∧ y = root ∧ ¬ Vis d root) ∨
    (y = INVALID_LIT ∧ ∃ pre a F, bs = pre ++ [(a, [], F)]) ∨
    (∃ pre a Q F, bs = pre ++ [(a, Q ++ [y], F)]) := by
  have hw' := hl.w; rw [hw] at hw'
  rcases hl.q0 with ⟨hb, ⟨hq, -⟩ | ⟨hq, hv⟩⟩ | ⟨hb, hq⟩
  · subst hb hq; simp [wOf] at hw'
  · subst hb hq; left
    have e : Wp ++ [y] = [] ++ [root] := by rw [hw']; simp [wOf]
    have := (List.append_inj' e rfl).2; simp at this
    exact ⟨rfl, rfl, this, hv⟩
  · right
    rcases List.eq_nil_or_concat bs with h | ⟨pre, b, rfl⟩
    · exact absurd h hb
    obtain ⟨a, Q, F⟩ := b
    rw [List.concat_eq_append, wOf_concat, hq] at hw'
    rcases List.eq_nil_or_concat Q with hQ | ⟨Q', z, rfl⟩
    · subst hQ
      left
      have e : Wp ++ [y] = (wOf [] pre ++ [a]) ++ [INVALID_LIT] := by rw [hw']; simp
      have := (List.append_inj' e rfl).2; simp at this
      exact ⟨this, pre, a, F, by simp⟩
    · right
      have e : Wp ++ [y] = (wOf [] pre ++ a :: INVALID_LIT :: Q') ++ [z] := by rw [hw']; simp
      have := (List.append_inj' e rfl).2; simp at this
      subst this
      exact ⟨pre, a, Q', F, by simp⟩

/-- Every literal of the top frame reaches the active literal of that frame. -/
theorem reach_top {s : Solver} {n : Nat} {root : Lit} {M : Nat} {d : SubstDR} {Q0 : List Lit} {pre : List Blk}
    {a : Lit} {Q F : List Lit} (hl : DFr s n root M d Q0 (pre ++ [(a, Q, F)])) :
    ∀ u ∈ sOf (pre ++ [(a, Q, F)]), Reach s u a := by
  have hS : sOf (pre ++ [(a, Q, F)]) = sOf pre ++ a :: F := sOf_concat _ _
  have hR := hl.rch; rw [hS, List.pairwise_append] at hR
  have hpre : ∀ u ∈ sOf pre, Reach s u a := fun u hu => hR.2.2 u hu a (by simp)
  have hF4 : ∀ v ∈ F, rcD d v < mkD d v := fun v hv =>
    hl.b4 (a, Q, F) (List.mem_append_right _ (List.mem_singleton_self _)) v hv
  have key : ∀ k, ∀ u ∈ F, mkD d u < k → Reach s u a := by
    intro k
    induction k with
    | zero => intro u _ h; omega
    | succ k ih =>
      intro u hu hk
      obtain ⟨_, _, w, hwS, hwm, hwr⟩ := hl.s3 u (by rw [hS]; simp [hu])
      rw [hS] at hwS
      rcases List.mem_append.mp hwS with hw | hw
      · exact hwr.trans (hpre w hw)
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact hwr
        · exact hwr.trans (ih w hw (by have := hF4 u hu; omega))
  intro u hu
  rw [hS] at hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hpre u hu
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact .refl _
    · exact key _ u hu (Nat.lt_succ_self _)

/-! ### Visiting a literal -/

/-- The state after visiting `y` (`ticks` aside). -/
def dPush (s : Solver) (d : SubstDR) (y : Lit) (t : UInt64) : SubstDR :=
  { d with
    work := drPushOthers s (d.mark.set! y.toNat (d.reached + 1)) (s.watchesOf (NOT y)) 0 (d.work.push INVALID_LIT)
    scc := d.scc.push y, reached := d.reached + 1, mark := d.mark.set! y.toNat (d.reached + 1)
    reach := d.reach.set! y.toNat (d.reached + 1), ticks := t }

section Push
variable {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} {d : SubstDR} {pc : Lit → Nat} {P : Nat} {y : Lit}
  {t : UInt64}

theorem push_R (hg : DG Φ s n d pc P) (hy : y.toNat < n) (hu : ¬ Vis d y) : d.reached.toNat < n := by
  rw [hg.cnt, List.countP_eq_length_filter]
  have hlt := (List.length_filter_lt_length_iff_exists (p := fun i => Decidable.decide (mkD d (UInt32.ofNat i) ≠ 0))
    (l := List.range n)).mpr ⟨y.toNat, by simp [hy], by
      rw [show UInt32.ofNat y.toNat = y by simp]
      simp only [decide_eq_true_eq, ne_eq, Decidable.not_not]; exact Classical.byContradiction hu⟩
  simpa using hlt

theorem push_mk (hg : DG Φ s n d pc P) (hy : y.toNat < n) (hu : ¬ Vis d y) (hn : n < 2 ^ 31) (z : Lit) :
    mkD (dPush s d y t) z = if z = y then d.reached.toNat + 1 else mkD d z := by
  have hR := push_R hg hy hu
  unfold mkD dPush; dsimp only
  rw [arr_get_set]
  by_cases hz : z = y
  · subst hz; rw [ite_eq_left ⟨rfl, by rw [hg.szm]; exact hy⟩, ite_eq_left rfl]
    rw [UInt32.toNat_add]; simp; omega
  · rw [ite_eq_right (fun h => hz (UInt32.toNat_inj.mp h.1)), ite_eq_right hz]

theorem push_rc (hg : DG Φ s n d pc P) (hy : y.toNat < n) (hu : ¬ Vis d y) (hn : n < 2 ^ 31) (z : Lit) :
    rcD (dPush s d y t) z = if z = y then d.reached.toNat + 1 else rcD d z := by
  have hR := push_R hg hy hu
  unfold rcD dPush; dsimp only
  rw [arr_get_set]
  by_cases hz : z = y
  · subst hz; rw [ite_eq_left ⟨rfl, by rw [hg.szr]; exact hy⟩, ite_eq_left rfl]
    rw [UInt32.toNat_add]; simp; omega
  · rw [ite_eq_right (fun h => hz (UInt32.toNat_inj.mp h.1)), ite_eq_right hz]

theorem push_vis (hg : DG Φ s n d pc P) (hy : y.toNat < n) (hu : ¬ Vis d y) (hn : n < 2 ^ 31) (z : Lit) :
    Vis (dPush s d y t) z ↔ z = y ∨ Vis d z := by
  unfold Vis; rw [push_mk hg hy hu hn]
  by_cases hz : z = y
  · subst hz; simp
  · simp [hz]

theorem push_pop (hg : DG Φ s n d pc P) (hy : y.toNat < n) (hu : ¬ Vis d y) (hn : n < 2 ^ 31) (z : Lit) :
    Pop (dPush s d y t) z ↔ Pop d z := by
  unfold Pop
  rw [push_vis hg hy hu hn]
  have hs : (dPush s d y t).scc.toList = d.scc.toList ++ [y] := by simp [dPush]
  rw [hs, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd (Or.inr h1) h2
    · exact ⟨h1, fun h => h2 (Or.inl h)⟩
  · rintro ⟨h1, h2⟩
    have : z ≠ y := fun e => hu (e ▸ h1)
    exact ⟨Or.inr h1, fun h => h.elim h2 this⟩

theorem push_rp (z : Lit) : rpD (dPush s d y t) z = rpD d z := rfl

theorem push_dg (hG : GHyp s n) (hg : DG Φ s n d pc P) (hy : y.toNat < n) (hu : ¬ Vis d y)
    (ha : s.isActive (IDX y) = true) : DG Φ s n (dPush s d y t) pc P := by
  have hn := hG.small
  have hR := push_R hg hy hu
  have hP := push_pop (t := t) hg hy hu hn
  have hm := push_mk (t := t) hg hy hu hn
  have hc := push_rc (t := t) hg hy hu hn
  have hRt : (dPush s d y t).reached.toNat = d.reached.toNat + 1 := by
    simp only [dPush]; rw [UInt32.toNat_add]; simp; omega
  refine ⟨by simp [dPush, hg.szm], by simp [dPush, hg.szr], hg.szp, ?_, fun l => ?_, fun l l' hl hl' hv he => ?_,
    fun l hv => ?_, fun l hp => ?_, fun l l' h1 h2 => ?_, fun l l' h1 h2 => ?_, fun l h1 y' hy' => ?_,
    fun l h1 => hg.pcb l ((hP l).mp h1), fun l hl h1 => ?_, fun l h1 h2 => ?_, hg.units⟩
  · rw [hRt, hg.cnt]
    have := countP_range_succ_one (fun i => Decidable.decide (mkD d (UInt32.ofNat i) ≠ 0))
      (fun i => Decidable.decide (mkD (dPush s d y t) (UInt32.ofNat i) ≠ 0)) y.toNat n (fun i hi hne => by
        rw [hm, ite_eq_right (fun e => hne (by rw [← e, ofNat_toNat_lit hn hi]))])
      (by simp [show UInt32.ofNat y.toNat = y by simp]; exact Classical.byContradiction hu)
      (by simp [hm]) n (Nat.le_refl _) hy
    exact this.symm
  · rw [hm, hRt]; split
    · exact Nat.le_refl _
    · have := hg.mkle l; omega
  · rw [hm, hm] at he
    by_cases h1 : l = y
    · by_cases h2 : l' = y
      · rw [h1, h2]
      · rw [ite_eq_left h1, ite_eq_right h2] at he; have := hg.mkle l'; omega
    · rw [ite_eq_right h1] at he
      by_cases h2 : l' = y
      · rw [ite_eq_left h2] at he; have := hg.mkle l; omega
      · rw [ite_eq_right h2] at he
        exact hg.inj l l' hl hl' (by unfold Vis at hv ⊢; rw [hm, ite_eq_right h1] at hv; exact hv) he
  · rcases (push_vis hg hy hu hn l).mp hv with rfl | hv
    · exact ha
    · exact hg.vact l hv
  · have hp' := (hP l).mp hp
    obtain ⟨a1, a2, a3, a4, a5⟩ := hg.pop l hp'
    have hly : l ≠ y := fun e => hu (e ▸ hp'.1)
    exact ⟨by rw [hc, ite_eq_right hly]; exact a1, a2, a3, (hP _).mpr a4, a5⟩
  · exact hg.cls l l' ((hP l).mp h1) ((hP l').mp h2)
  · exact hg.min l l' ((hP l).mp h1) ((hP l').mp h2)
  · obtain ⟨c1, c2⟩ := hg.clos l ((hP l).mp h1) y' hy'
    exact ⟨(hP y').mpr c1, c2⟩
  · exact hg.npop l hl (fun h => h1 ((hP l).mpr h))
  · exact hg.compl l ((hP l).mp h1) ((hP _).mp h2)

end Push

/-- The literals on the component stack are visited. -/
theorem DFr.vis {s : Solver} {n : Nat} {root : Lit} {M : Nat} {d : SubstDR} {Q0 : List Lit} {bs : List Blk}
    (hl : DFr s n root M d Q0 bs) {v : Lit} (hv : v ∈ sOf bs) : Vis d v := by
  have := (hl.s3 v hv).1; have := hl.Mpos; unfold Vis; omega

/-- The pending successors of the visited literal `y` (after marking it). -/
def newQ (s : Solver) (d : SubstDR) (y : Lit) : List Lit :=
  (s.succ y).filter (fun o => (d.mark.set! y.toNat (d.reached + 1))[o.toNat]! == 0)

section PushL
variable {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} {d : SubstDR} {pc : Lit → Nat} {P : Nat} {y : Lit}
  {t : UInt64} {root : Lit} {M : Nat}

theorem push_work (hG : GHyp s n) : (dPush s d y t).work.toList = d.work.toList ++ INVALID_LIT :: newQ s d y := by
  unfold dPush newQ; dsimp only
  rw [pushOthers_toList hG]; simp

theorem push_newQ :
    (∀ o ∈ newQ s d y, o ∈ s.succ y) ∧ (∀ o ∈ s.succ y, Vis (dPush s d y t) o ∨ o ∈ newQ s d y) := by
  refine ⟨fun o ho => (List.mem_filter.mp ho).1, fun o ho => ?_⟩
  by_cases h0 : (d.mark.set! y.toNat (d.reached + 1))[o.toNat]! = 0
  · right; exact List.mem_filter.mpr ⟨ho, by rw [h0]; rfl⟩
  · left; unfold Vis mkD dPush; dsimp only
    intro h; apply h0; exact UInt32.toNat_inj.mp (by rw [h]; rfl)

theorem push_dl {bs : List Blk} (hG : GHyp s n) (hg : DG Φ s n d pc P) (hl : DFr s n root M d [] bs)
    {pre : List Blk} {a : Lit} {Q F : List Lit} (hbs : bs = pre ++ [(a, Q ++ [y], F)]) (hu : ¬ Vis d y) :
    DFr s n root M (dPush s d y t) [] (pre ++ [(a, Q, F), (y, newQ s d y, [])]) := by
  subst hbs
  have hn := hG.small
  have hyS : y ∈ s.succ a := hl.b1 _ (List.mem_append_right _ (List.mem_singleton_self _)) y (by simp)
  have hy : y.toNat < n := hG.succ_lt hyS
  have ha : s.isActive (IDX y) = true := succ_act hyS
  have hR := push_R hg hy hu
  have hm := push_mk (t := t) hg hy hu hn
  have hc := push_rc (t := t) hg hy hu hn
  have hP := push_pop (t := t) hg hy hu hn
  have hV := push_vis (t := t) hg hy hu hn
  obtain ⟨nq1, nq2⟩ := push_newQ (s := s) (d := d) (y := y) (t := t)
  have hS : sOf (pre ++ [(a, Q ++ [y], F)]) = sOf pre ++ a :: F := sOf_concat _ _
  have hS' : sOf (pre ++ [(a, Q, F), (y, newQ s d y, [])]) = sOf (pre ++ [(a, Q ++ [y], F)]) ++ [y] := by
    rw [hS, show pre ++ [(a, Q, F), (y, newQ s d y, [])] = (pre ++ [(a, Q, F)]) ++ [(y, newQ s d y, [])] by simp,
      sOf_concat, sOf_concat]
  have hne : ∀ v ∈ sOf (pre ++ [(a, Q ++ [y], F)]), v ≠ y := fun v hv e => hu (e ▸ hl.vis hv)
  have hmS : ∀ v ∈ sOf (pre ++ [(a, Q ++ [y], F)]), mkD (dPush s d y t) v = mkD d v ∧ rcD (dPush s d y t) v = rcD d v :=
    fun v hv => ⟨by rw [hm, ite_eq_right (hne v hv)], by rw [hc, ite_eq_right (hne v hv)]⟩
  have hFS : ∀ b ∈ pre ++ [(a, Q ++ [y], F)], b.1 ∈ sOf (pre ++ [(a, Q ++ [y], F)]) ∧
      ∀ v ∈ b.2.2, v ∈ sOf (pre ++ [(a, Q ++ [y], F)]) :=
    fun b hb => ⟨mem_sOf.mpr ⟨b, hb, Or.inl rfl⟩, fun v hv => mem_sOf.mpr ⟨b, hb, Or.inr hv⟩⟩
  -- the frames other than the new one, as members of the old frames
  have hmemK : ∀ b ∈ pre ++ [(a, Q, F)], (b ∈ pre ++ [(a, Q ++ [y], F)]) ∨ b = (a, Q, F) := by
    intro b hb; simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact Or.inl (List.mem_append_left _ hb)
    · exact Or.inr rfl
  have hold : (a, Q ++ [y], F) ∈ pre ++ [(a, Q ++ [y], F)] := List.mem_append_right _ (List.mem_singleton_self _)
  have hmem' : ∀ b ∈ pre ++ [(a, Q, F), (y, newQ s d y, [])],
      (b ∈ pre ∨ b = (a, Q, F)) ∨ b = (y, newQ s d y, []) := by
    intro b hb; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with hb | hb | hb
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr hb)
    · exact Or.inr hb
  have hpre : ∀ b ∈ pre, b ∈ pre ++ [(a, Q ++ [y], F)] := fun b hb => List.mem_append_left _ hb
  have hRt : (dPush s d y t).reached.toNat = d.reached.toNat + 1 := by
    simp only [dPush]; rw [UInt32.toNat_add]; simp; omega
  have haS : a ∈ sOf (pre ++ [(a, Q ++ [y], F)]) := (hFS _ hold).1
  refine ⟨?_, ?_, Or.inr ⟨by simp, rfl⟩, fun b rest h => ?_, ?_, ?_, fun b hb o ho => ?_, fun b hb => ?_,
    fun b hb v hv => ?_, fun b hb v hv => ?_, fun b hb v hv o ho => ?_, ?_, ?_, fun v hv => ?_, fun v hv => ?_,
    fun v hv hv' => ?_, hl.rootAct, hl.Mpos, by rw [hRt]; have := hl.Mle; omega⟩
  · rw [push_work hG, hl.w, wOf_concat]
    rw [show pre ++ [(a, Q, F), (y, newQ s d y, [])] = (pre ++ [(a, Q, F)]) ++ [(y, newQ s d y, [])] by simp,
      wOf_concat, wOf_concat]; simp
  · rw [hS']; simp [dPush, hl.sc]
  · have h0 := hl.hd
    cases pre with
    | nil => simp at h; obtain ⟨rfl, -⟩ := h; exact h0 (a, Q ++ [y], F) [] (by simp)
    | cons p0 pre' => simp at h; obtain ⟨rfl, -⟩ := h; exact h0 _ _ rfl
  · have h0 := hl.ch
    rw [show pre ++ [(a, Q, F), (y, newQ s d y, [])] = (pre ++ [(a, Q, F)]) ++ [(y, newQ s d y, [])] by simp,
      List.map_append, List.map_cons, List.map_nil, chainL_concat]
    refine ⟨by simpa using h0, fun a' ha' => ?_⟩
    simp at ha'; rw [← ha']; exact hyS
  · intro b hb o ho
    rcases hmem' b hb with (hb | rfl) | rfl
    · exact hl.b1 b (hpre b hb) o ho
    · exact hl.b1 _ hold o (List.mem_append_left _ ho)
    · exact nq1 o ho
  · rcases hmem' b hb with (hb | rfl) | rfl
    · rcases hl.b2 b (hpre b hb) o ho with h | h
      · exact Or.inl ((hV o).mpr (Or.inr h))
      · exact Or.inr h
    · rcases hl.b2 _ hold o ho with h | h
      · exact Or.inl ((hV o).mpr (Or.inr h))
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact Or.inr h
        · exact Or.inl ((hV o).mpr (Or.inl rfl))
    · exact nq2 o ho
  · rcases hmem' b hb with (hb | rfl) | rfl
    · have := hl.b3 b (hpre b hb); rw [(hmS _ (hFS b (hpre b hb)).1).1, (hmS _ (hFS b (hpre b hb)).1).2]; exact this
    · have := hl.b3 _ hold; rw [(hmS _ haS).1, (hmS _ haS).2]; exact this
    · rw [hm, hc]; simp
  · rcases hmem' b hb with (hb | rfl) | rfl
    · have hvS := (hFS b (hpre b hb)).2 v hv
      rw [(hmS _ hvS).1, (hmS _ hvS).2]; exact hl.b4 b (hpre b hb) v hv
    · have hvS := (hFS _ hold).2 v hv
      rw [(hmS _ hvS).1, (hmS _ hvS).2]; exact hl.b4 _ hold v hv
    · simp at hv
  · rcases hmem' b hb with (hb | rfl) | rfl
    · obtain ⟨o, ho, hoF, hle⟩ := hl.b5 b (hpre b hb) v hv
      have h1 := (hFS b (hpre b hb)).2
      refine ⟨o, ho, hoF, ?_⟩; rw [(hmS _ (h1 o hoF)).2, (hmS _ (h1 v hv)).2]; exact hle
    · obtain ⟨o, ho, hoF, hle⟩ := hl.b5 _ hold v hv
      have h1 := (hFS _ hold).2
      refine ⟨o, ho, hoF, ?_⟩; rw [(hmS _ (h1 o hoF)).2, (hmS _ (h1 v hv)).2]; exact hle
    · simp at hv
  · have key : ∀ b' ∈ pre ++ [(a, Q ++ [y], F)], v ∈ b'.2.2 →
        Pop (dPush s d y t) o ∨ (o ∈ sOf (pre ++ [(a, Q, F), (y, newQ s d y, [])]) ∧
          rcD (dPush s d y t) v ≤ mkD (dPush s d y t) o) := by
      intro b' hb' hv'
      have hvS := (hFS b' hb').2 v hv'
      rcases hl.l1 b' hb' v hv' o ho with h | ⟨h1, h2⟩
      · exact Or.inl ((hP o).mpr h)
      · right; refine ⟨by rw [hS']; exact List.mem_append_left _ h1, ?_⟩
        rw [(hmS _ hvS).2, (hmS _ h1).1]; exact h2
    rcases hmem' b hb with (hb | rfl) | rfl
    · exact key b (hpre b hb) hv
    · exact key _ hold hv
    · simp at hv
  · rw [hS', List.pairwise_append]
    refine ⟨hl.srt.imp_of_mem (fun {u v} hu hv h => by rw [(hmS u hu).1, (hmS v hv).1]; exact h),
      List.pairwise_singleton _ _, fun u hu v hv => ?_⟩
    simp at hv; subst hv
    rw [(hmS u hu).1, hm, ite_eq_left rfl]; have := hg.mkle u; omega
  · rw [hS', List.pairwise_append]
    refine ⟨hl.rch, List.pairwise_singleton _ _, fun u hu v hv => ?_⟩
    simp at hv; subst hv
    exact (reach_top hl u hu).trans (.single ⟨hg.vact a (hl.vis haS), hyS⟩)
  · rw [hS'] at hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨a1, a2, w, hw, hw1, hw2⟩ := hl.s3 v hv
      refine ⟨by rw [(hmS v hv).1]; exact a1, by rw [(hmS v hv).1, (hmS v hv).2]; exact a2, w,
        by rw [hS']; exact List.mem_append_left _ hw, by rw [(hmS w hw).1, (hmS v hv).2]; exact hw1, hw2⟩
    · simp at hv; subst hv
      refine ⟨by rw [hm, ite_eq_left rfl]; exact hl.Mle, by rw [hm, hc]; simp, v, by rw [hS']; simp,
        by rw [hm, hc]; simp, .refl _⟩
  · by_cases hvy : v = y
    · subst hvy
      have := hl.rt a (by have := (hl.s3 a haS).1; exact this)
      exact this.trans (.single ⟨hg.vact a (hl.vis haS), hyS⟩)
    · rw [hm, ite_eq_right hvy] at hv; exact hl.rt v hv
  · by_cases hvy : v = y
    · subst hvy; rw [hm, ite_eq_left rfl] at hv'; have := hl.Mle; omega
    · rw [hm, ite_eq_right hvy] at hv'
      have hv0 : Vis d v := by unfold Vis at hv ⊢; rw [hm, ite_eq_right hvy] at hv; exact hv
      exact (hP v).mpr (hl.cur v hv0 hv')

theorem push_dl_root (hG : GHyp s n) (hg : DG Φ s n d pc P) (hl : DFr s n root M d [root] [])
    (hu : ¬ Vis d root) :
    DFr s n root M (dPush s d root t) [] [(root, newQ s d root, [])] := by
  have hn := hG.small
  have hy : root.toNat < n := hG.act _ hl.rootAct
  have hR := push_R hg hy hu
  have hm := push_mk (t := t) hg hy hu hn
  have hc := push_rc (t := t) hg hy hu hn
  have hP := push_pop (t := t) hg hy hu hn
  obtain ⟨nq1, nq2⟩ := push_newQ (s := s) (d := d) (y := root) (t := t)
  have hRt : (dPush s d root t).reached.toNat = d.reached.toNat + 1 := by
    simp only [dPush]; rw [UInt32.toNat_add]; simp; omega
  have hS : sOf [(root, newQ s d root, [])] = [root] := by simp [sOf]
  refine ⟨?_, ?_, Or.inr ⟨by simp, rfl⟩, fun b rest h => ?_, by simp [ChainL], fun b hb o ho => ?_,
    fun b hb o ho => ?_, fun b hb => ?_, fun b hb v hv => ?_, fun b hb v hv => ?_, fun b hb v hv o ho => ?_,
    by rw [hS]; exact List.pairwise_singleton _ _, by rw [hS]; exact List.pairwise_singleton _ _,
    fun v hv => ?_, fun v hv => ?_, fun v hv hv' => ?_, hl.rootAct, hl.Mpos, by rw [hRt]; have := hl.Mle; omega⟩
  · rw [push_work hG, hl.w]; simp [wOf]
  · rw [hS]; have := hl.sc; simp [sOf] at this; simp [dPush, this]
  · simp at h; rw [← h.1]
  · simp at hb; subst hb; exact nq1 o ho
  · simp at hb; subst hb; exact nq2 o ho
  · simp at hb; subst hb; rw [hm, hc]; simp
  · simp at hb; subst hb; simp at hv
  · simp at hb; subst hb; simp at hv
  · simp at hb; subst hb; simp at hv
  · rw [hS] at hv; simp at hv; subst hv
    refine ⟨by rw [hm, ite_eq_left rfl]; exact hl.Mle, by rw [hm, hc]; simp, v, by rw [hS]; simp,
      by rw [hm, hc]; simp, .refl _⟩
  · by_cases hvy : v = root
    · subst hvy; exact .refl _
    · rw [hm, ite_eq_right hvy] at hv; exact hl.rt v hv
  · by_cases hvy : v = root
    · subst hvy; rw [hm, ite_eq_left rfl] at hv'; have := hl.Mle; omega
    · rw [hm, ite_eq_right hvy] at hv'
      have hv0 : Vis d v := by unfold Vis at hv ⊢; rw [hm, ite_eq_right hvy] at hv; exact hv
      exact (hP v).mpr (hl.cur v hv0 hv')

end PushL

/-! ### Skipping a visited literal -/

theorem dl_skip {s : Solver} {n : Nat} {root : Lit} {M : Nat} {d : SubstDR} {pre : List Blk} {a y : Lit}
    {Q F : List Lit} (hl : DFr s n root M d [] (pre ++ [(a, Q ++ [y], F)])) (hv : Vis d y) :
    DFr s n root M { d with work := d.work.pop } [] (pre ++ [(a, Q, F)]) := by
  have hS : sOf (pre ++ [(a, Q, F)]) = sOf (pre ++ [(a, Q ++ [y], F)]) := by rw [sOf_concat, sOf_concat]
  have hold : (a, Q ++ [y], F) ∈ pre ++ [(a, Q ++ [y], F)] := List.mem_append_right _ (List.mem_singleton_self _)
  have hmem : ∀ b ∈ pre ++ [(a, Q, F)], b ∈ pre ∨ b = (a, Q, F) := by
    intro b hb; simpa using hb
  have hpre : ∀ b ∈ pre, b ∈ pre ++ [(a, Q ++ [y], F)] := fun b hb => List.mem_append_left _ hb
  -- the frames with the same active literal and finished literals in the old frames
  have hcor : ∀ b ∈ pre ++ [(a, Q, F)], ∃ b' ∈ pre ++ [(a, Q ++ [y], F)], b'.1 = b.1 ∧ b'.2.2 = b.2.2 := by
    intro b hb
    rcases hmem b hb with hb | rfl
    · exact ⟨b, hpre b hb, rfl, rfl⟩
    · exact ⟨_, hold, rfl, rfl⟩
  refine ⟨?_, by rw [hS]; exact hl.sc, Or.inr ⟨by simp, rfl⟩, fun b rest h => ?_, ?_, fun b hb o ho => ?_,
    fun b hb o ho => ?_, fun b hb => ?_, fun b hb v hv' => ?_, fun b hb v hv' => ?_, fun b hb v hv' o ho => ?_,
    by rw [hS]; exact hl.srt, by rw [hS]; exact hl.rch, fun v hv' => by rw [hS]; rw [hS] at hv'; exact hl.s3 v hv',
    hl.rt, hl.cur, hl.rootAct, hl.Mpos, hl.Mle⟩
  · show d.work.pop.toList = _
    rw [Array.toList_pop, hl.w, wOf_concat, wOf_concat]
    rw [show wOf [] pre ++ a :: INVALID_LIT :: (Q ++ [y]) = (wOf [] pre ++ a :: INVALID_LIT :: Q) ++ [y] by simp,
      List.dropLast_concat]
  · have h0 := hl.hd
    cases pre with
    | nil => simp at h; obtain ⟨rfl, -⟩ := h; exact h0 (a, Q ++ [y], F) [] (by simp)
    | cons p0 pre' => simp at h; obtain ⟨rfl, -⟩ := h; exact h0 _ _ rfl
  · have := hl.ch; simpa using this
  · rcases hmem b hb with hb | rfl
    · exact hl.b1 b (hpre b hb) o ho
    · exact hl.b1 _ hold o (List.mem_append_left _ ho)
  · rcases hmem b hb with hb | rfl
    · exact hl.b2 b (hpre b hb) o ho
    · rcases hl.b2 _ hold o ho with h | h
      · exact Or.inl h
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact Or.inr h
        · exact Or.inl hv
  · obtain ⟨b', hb', e1, -⟩ := hcor b hb; rw [← e1]; exact hl.b3 b' hb'
  · obtain ⟨b', hb', -, e2⟩ := hcor b hb; rw [← e2] at hv'; exact hl.b4 b' hb' v hv'
  · obtain ⟨b', hb', e1, e2⟩ := hcor b hb; rw [← e2] at hv' ⊢; rw [← e1]; exact hl.b5 b' hb' v hv'
  · obtain ⟨b', hb', -, e2⟩ := hcor b hb; rw [← e2] at hv'; rw [hS]; exact hl.l1 b' hb' v hv' o ho

theorem dl_skip_root {s : Solver} {n : Nat} {root : Lit} {M : Nat} {d : SubstDR}
    (hl : DFr s n root M d [root] []) : ¬ Vis d root := by
  rcases hl.q0 with ⟨_, ⟨h, -⟩ | ⟨_, h⟩⟩ | ⟨h, _⟩
  · simp at h
  · exact h
  · exact absurd rfl h

/-! ### Finishing a literal that is not the root of its component -/

theorem dg_of_reach {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} {d d2 : SubstDR} {pc : Lit → Nat} {P : Nat}
    (hg : DG Φ s n d pc P) (hm : d2.mark = d.mark) (hs : d2.scc = d.scc) (hr : d2.repr = d.repr)
    (hu : d2.units = d.units) (hR : d2.reached = d.reached) (hsz : d2.reach.size = n)
    (hrc : ∀ l, Pop d l → rcD d2 l = rcD d l) : DG Φ s n d2 pc P := by
  have hmk : mkD d2 = mkD d := by funext l; unfold mkD; rw [hm]
  have hV : Vis d2 = Vis d := by funext l; unfold Vis; rw [hmk]
  have hP : Pop d2 = Pop d := by funext l; unfold Pop; rw [hV, hs]
  have hrp : rpD d2 = rpD d := by funext l; unfold rpD; rw [hr]
  refine ⟨by rw [hm]; exact hg.szm, hsz, by rw [hr]; exact hg.szp, by rw [hR, hmk]; exact hg.cnt,
    by rw [hmk, hR]; exact hg.mkle, by rw [hV, hmk]; exact hg.inj, by rw [hV]; exact hg.vact, ?_,
    by rw [hP, hrp]; exact hg.cls, by rw [hP, hrp]; exact hg.min, by rw [hP]; exact hg.clos,
    by rw [hP]; exact hg.pcb, by rw [hP, hrp]; exact hg.npop, by rw [hP, hrp]; exact hg.compl,
    by rw [hu]; exact hg.units⟩
  intro l hl
  rw [hP] at hl
  rw [hP, hrp, hrc l hl]; exact hg.pop l hl

theorem uint_max_toNat : UINT_MAX.toNat = 4294967295 := rfl

section Low
variable {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} {d : SubstDR} {pc : Lit → Nat} {P : Nat}
  {root : Lit} {M : Nat} {pre0 : List Blk} {a : Lit} {F : List Lit} {t : UInt64}

/-- The new reach of the finished literal `a`. -/
abbrev lowOf (s : Solver) (d : SubstDR) (a : Lit) : UInt32 :=
  drMinReach s d.reach (s.watchesOf (NOT a)) 0 d.reach[a.toNat]!

/-- The state after finishing `a` with a smaller reach. -/
def dLow (s : Solver) (d : SubstDR) (a : Lit) (t : UInt64) : SubstDR :=
  { d with work := d.work.pop.pop, ticks := t, reach := d.reach.set! a.toNat (lowOf s d a) }

theorem low_facts (hG : GHyp s n) (hg : DG Φ s n d pc P) (hl : DFr s n root M d [] (pre0 ++ [(a, [], F)]))
    (hne : lowOf s d a ≠ d.mark[a.toNat]!) :
    (lowOf s d a).toNat < mkD d a ∧ (∀ o ∈ s.succ a, (lowOf s d a).toNat ≤ rcD d o) ∧
    ∃ o ∈ s.succ a, o ∈ sOf (pre0 ++ [(a, [], F)]) ∧ rcD d o = (lowOf s d a).toNat := by
  have hold : (a, ([] : List Lit), F) ∈ pre0 ++ [(a, [], F)] := List.mem_append_right _ (List.mem_singleton_self _)
  have hb3 := hl.b3 _ hold
  have hr : d.reach[a.toNat]! = d.mark[a.toNat]! := UInt32.toNat_inj.mp hb3
  obtain ⟨m1, m2, m3⟩ := minReach_spec hG d.reach a d.reach[a.toNat]!
  have hlt : (lowOf s d a).toNat < mkD d a := by
    have h1 : (lowOf s d a).toNat ≤ (d.mark[a.toNat]!).toNat := by rw [← hr]; exact UInt32.le_iff_toNat_le.mp m1
    have h2 : (lowOf s d a).toNat ≠ (d.mark[a.toNat]!).toNat := fun e => hne (UInt32.toNat_inj.mp e)
    unfold mkD; omega
  refine ⟨hlt, fun o ho => UInt32.le_iff_toNat_le.mp (m2 o ho), ?_⟩
  rcases m3 with e | ⟨o, ho, e⟩
  · exact absurd (e.trans hr) hne
  refine ⟨o, ho, ?_, by unfold rcD; rw [← e]⟩
  have hvo : Vis d o := by
    rcases hl.b2 _ hold o ho with h | h
    · exact h
    · simp at h
  apply Classical.byContradiction; intro hno
  have hpop : Pop d o := ⟨hvo, by rw [hl.sc]; exact hno⟩
  have h1 := (hg.pop o hpop).1
  have h2 : rcD d o = (lowOf s d a).toNat := by unfold rcD; rw [← e]
  have := hg.mkle a; have := reached_le hg; have := hG.small
  rw [uint_max_toNat] at h1; omega

theorem low_split (hG : GHyp s n) (hg : DG Φ s n d pc P) (hl : DFr s n root M d [] (pre0 ++ [(a, [], F)]))
    (hne : lowOf s d a ≠ d.mark[a.toNat]!) : ∃ pre a' Q' F', pre0 = pre ++ [(a', Q', F')] := by
  obtain ⟨hlt, -, o, ho, hoS, hro⟩ := low_facts hG hg hl hne
  rcases List.eq_nil_or_concat pre0 with h | ⟨pre, ⟨a', Q', F'⟩, rfl⟩
  · exfalso
    subst h
    obtain ⟨-, -, w, hw, hw1, -⟩ := hl.s3 o hoS
    have hS : sOf ([] ++ [(a, [], F)]) = a :: F := by simp [sOf]
    rw [hS] at hw
    have hsrt := hl.srt; rw [hS] at hsrt
    rcases List.mem_cons.mp hw with rfl | hw
    · omega
    · have := List.rel_of_pairwise_cons hsrt hw; omega
  · exact ⟨pre, a', Q', F', by simp⟩

theorem low_rc (hg : DG Φ s n d pc P) (ha : a.toNat < n) (z : Lit) :
    rcD (dLow s d a t) z = if z = a then (lowOf s d a).toNat else rcD d z := by
  unfold rcD dLow; dsimp only
  rw [arr_get_set]
  by_cases hz : z = a
  · subst hz; rw [ite_eq_left ⟨rfl, by rw [hg.szr]; exact ha⟩, ite_eq_left rfl]
  · rw [ite_eq_right (fun h => hz (UInt32.toNat_inj.mp h.1)), ite_eq_right hz]

theorem low_dg (hg : DG Φ s n d pc P) (hl : DFr s n root M d [] (pre0 ++ [(a, [], F)])) :
    DG Φ s n (dLow s d a t) pc P := by
  have haS : a ∈ sOf (pre0 ++ [(a, [], F)]) := by rw [sOf_concat]; simp
  have ha : a.toNat < n := vis_lt hg.szm (hl.vis haS)
  refine dg_of_reach hg rfl rfl rfl rfl rfl (by simp [dLow, hg.szr]) (fun l hp => ?_)
  rw [low_rc hg ha, ite_eq_right]
  intro e; subst e; exact hp.2 (by rw [hl.sc]; exact haS)

theorem low_dl (hG : GHyp s n) (hg : DG Φ s n d pc P) {pre : List Blk} {a' : Lit} {Q' F' : List Lit}
    (hl : DFr s n root M d [] (pre ++ [(a', Q', F'), (a, [], F)]))
    (hne : lowOf s d a ≠ d.mark[a.toNat]!) :
    DFr s n root M (dLow s d a t) [] (pre ++ [(a', Q', F' ++ a :: F)]) := by
  have hlx : DFr s n root M d [] ((pre ++ [(a', Q', F')]) ++ [(a, [], F)]) := by simpa using hl
  obtain ⟨hlt, hle, o, ho, hoS, hro⟩ := low_facts hG hg hlx hne
  have hS0 : sOf (pre ++ [(a', Q', F'), (a, [], F)]) = sOf pre ++ a' :: F' ++ a :: F := by
    rw [show pre ++ [(a', Q', F'), (a, [], F)] = (pre ++ [(a', Q', F')]) ++ [(a, [], F)] by simp, sOf_concat, sOf_concat]
  have hS1 : sOf (pre ++ [(a', Q', F' ++ a :: F)]) = sOf (pre ++ [(a', Q', F'), (a, [], F)]) := by
    rw [hS0, sOf_concat]; simp
  have haS : a ∈ sOf (pre ++ [(a', Q', F'), (a, [], F)]) := by rw [hS0]; simp
  have ha : a.toNat < n := vis_lt hg.szm (hl.vis haS)
  have hrc := low_rc (t := t) hg ha
  have hmk : mkD (dLow s d a t) = mkD d := rfl
  have hP : Pop (dLow s d a t) = Pop d := rfl
  have hVd : Vis (dLow s d a t) = Vis d := rfl
  -- the old frames
  have hmemO : ∀ b ∈ pre ++ [(a', Q', F'), (a, [], F)], b ∈ pre ∨ b = (a', Q', F') ∨ b = (a, [], F) := by
    intro b hb; simpa using hb
  have hA : (a', Q', F') ∈ pre ++ [(a', Q', F'), (a, [], F)] := by simp
  have hB : (a, ([] : List Lit), F) ∈ pre ++ [(a', Q', F'), (a, [], F)] := by simp
  have hpre : ∀ b ∈ pre, b ∈ pre ++ [(a', Q', F'), (a, [], F)] := fun b hb => List.mem_append_left _ hb
  have hmem : ∀ b ∈ pre ++ [(a', Q', F' ++ a :: F)], b ∈ pre ∨ b = (a', Q', F' ++ a :: F) := by
    intro b hb; simpa using hb
  -- nodup facts
  have hsrt := hl.srt; rw [hS0] at hsrt
  have haF' : a ∉ F' := by
    intro h
    have := (List.pairwise_append.mp hsrt).2.2 a (by simp [h]) a (by simp); omega
  have haF : a ∉ F := by
    intro h
    have := List.pairwise_append.mp hsrt
    have h2 := (List.pairwise_cons.mp this.2.1).1 a h; omega
  have hapre : ∀ b ∈ pre, b.1 ≠ a ∧ a ∉ b.2.2 := by
    intro b hb
    have hm : ∀ x, x = b.1 ∨ x ∈ b.2.2 → x ∈ sOf pre := fun x hx => mem_sOf.mpr ⟨b, hb, hx⟩
    have key : ∀ x ∈ sOf pre, x ≠ a := by
      intro x hx e
      have h1 := List.pairwise_append.mp hsrt
      have h2 := (List.pairwise_append.mp h1.1).2.2 x hx a' (by simp)
      have h3 := h1.2.2 a' (by simp) a (by simp)
      rw [e] at h2; omega
    exact ⟨key _ (hm _ (Or.inl rfl)), fun h => key a (hm a (Or.inr h)) rfl⟩
  have ha'a : a' ≠ a := by
    intro e; subst e
    have h1 := List.pairwise_append.mp hsrt
    have h2 := h1.2.2 a' (by simp) a' (by simp); omega
  have hchain := hl.ch
  have hmap : (pre ++ [(a', Q', F'), (a, [], F)]).map (·.1) = (pre.map (·.1) ++ [a']) ++ [a] := by simp
  have haa' : a ∈ s.succ a' := by
    have h := hchain
    rw [hmap, chainL_concat] at h
    exact h.2 a' (by simp)
  refine ⟨?_, ?_, Or.inr ⟨by simp, rfl⟩, fun b rest h => ?_, ?_, fun b hb y hy => ?_, fun b hb y hy => ?_,
    fun b hb => ?_, fun b hb v hv => ?_, fun b hb v hv => ?_, fun b hb v hv y hy => ?_,
    by rw [hS1, hmk]; exact hl.srt, by rw [hS1]; exact hl.rch, fun v hv => ?_, hl.rt, hl.cur, hl.rootAct, hl.Mpos,
    hl.Mle⟩
  · show d.work.pop.pop.toList = _
    rw [Array.toList_pop, Array.toList_pop, hl.w]
    rw [show pre ++ [(a', Q', F'), (a, [], F)] = (pre ++ [(a', Q', F')]) ++ [(a, [], F)] by simp, wOf_concat, wOf_concat]
    rw [wOf_concat]
    rw [show wOf [] pre ++ a' :: INVALID_LIT :: Q' ++ [a, INVALID_LIT] =
      (wOf [] pre ++ a' :: INVALID_LIT :: Q' ++ [a]) ++ [INVALID_LIT] by simp, List.dropLast_concat, List.dropLast_concat]
  · show d.scc.toList = _; rw [hS1]; exact hl.sc
  · have h0 := hl.hd
    cases pre with
    | nil => simp at h; obtain ⟨rfl, -⟩ := h; exact h0 (a', Q', F') [(a, [], F)] (by simp)
    | cons p0 pre' => simp at h; obtain ⟨rfl, -⟩ := h; exact h0 _ _ rfl
  · have h := hchain
    rw [hmap, chainL_concat] at h
    have hmap' : (pre ++ [(a', Q', F' ++ a :: F)]).map (·.1) = pre.map (·.1) ++ [a'] := by simp
    rw [hmap']; exact h.1
  · rcases hmem b hb with hb | rfl
    · exact hl.b1 b (hpre b hb) y hy
    · have := hl.b1 (a', Q', F') hA y hy; exact this
  · rcases hmem b hb with hb | rfl
    · exact hl.b2 b (hpre b hb) y hy
    · have := hl.b2 (a', Q', F') hA y hy; exact this
  · rcases hmem b hb with hb | rfl
    · rw [hrc, ite_eq_right (hapre b hb).1]; exact hl.b3 b (hpre b hb)
    · have := hl.b3 (a', Q', F') hA; rw [hrc, ite_eq_right ha'a]; exact this
  · rcases hmem b hb with hb | rfl
    · have hva : v ≠ a := fun e => (hapre b hb).2 (e ▸ hv)
      rw [hrc, ite_eq_right hva]; exact hl.b4 b (hpre b hb) v hv
    · simp only [List.mem_append, List.mem_cons] at hv
      rcases hv with hv | hva | hv
      · have hva : v ≠ a := fun e => haF' (e ▸ hv)
        rw [hrc, ite_eq_right hva]; exact hl.b4 _ hA v hv
      · subst v; rw [hrc, ite_eq_left rfl]; exact hlt
      · have hva : v ≠ a := fun e => haF (e ▸ hv)
        rw [hrc, ite_eq_right hva]; exact hl.b4 _ hB v hv
  · rcases hmem b hb with hb | rfl
    · obtain ⟨y, hy, hyF, hyle⟩ := hl.b5 b (hpre b hb) v hv
      have hva : v ≠ a := fun e => (hapre b hb).2 (e ▸ hv)
      have hya : y ≠ a := fun e => (hapre b hb).2 (e ▸ hyF)
      exact ⟨y, hy, hyF, by rw [hrc, hrc, ite_eq_right hva, ite_eq_right hya]; exact hyle⟩
    · simp only [List.mem_append, List.mem_cons] at hv
      rcases hv with hv | hva | hv
      · obtain ⟨y, hy, hyF, hyle⟩ := hl.b5 _ hA v hv
        have hva : v ≠ a := fun e => haF' (e ▸ hv)
        have hya : y ≠ a := fun e => haF' (e ▸ hyF)
        exact ⟨y, hy, by simp [hyF], by rw [hrc, hrc, ite_eq_right hva, ite_eq_right hya]; exact hyle⟩
      · subst v; exact ⟨a, haa', by simp, Nat.le_refl _⟩
      · obtain ⟨y, hy, hyF, hyle⟩ := hl.b5 _ hB v hv
        have hva : v ≠ a := fun e => haF (e ▸ hv)
        refine ⟨a, haa', by simp, ?_⟩
        rw [hrc, hrc, ite_eq_left rfl, ite_eq_right hva]
        exact Nat.le_trans (hle y hy) hyle
  · rw [hS1]
    rcases hmem b hb with hb | rfl
    · have hva : v ≠ a := fun e => (hapre b hb).2 (e ▸ hv)
      rw [hrc, ite_eq_right hva]; exact hl.l1 b (hpre b hb) v hv y hy
    · simp only [List.mem_append, List.mem_cons] at hv
      rcases hv with hv | hva | hv
      · have hva : v ≠ a := fun e => haF' (e ▸ hv)
        rw [hrc, ite_eq_right hva]; exact hl.l1 _ hA v hv y hy
      · subst v; rw [hrc, ite_eq_left rfl]
        have hvy : Vis d y := by
          rcases hl.b2 _ hB y hy with h | h
          · exact h
          · simp at h
        by_cases hyS : y ∈ sOf (pre ++ [(a', Q', F'), (a, [], F)])
        · right; refine ⟨hyS, ?_⟩
          have := (hl.s3 y hyS).2.1; have := hle y hy; rw [hmk]; omega
        · left; exact ⟨hvy, by show y ∉ d.scc.toList; rw [hl.sc]; exact hyS⟩
      · have hva : v ≠ a := fun e => haF (e ▸ hv)
        rw [hrc, ite_eq_right hva]; exact hl.l1 _ hB v hv y hy
  · rw [hS1] at hv ⊢
    by_cases hva : v = a
    · subst v
      obtain ⟨-, -, w, hw, hw1, hw2⟩ := hl.s3 o (by simpa using hoS)
      refine ⟨(hl.s3 a haS).1, by rw [hrc, ite_eq_left rfl, hmk]; omega, w, hw, by rw [hrc, ite_eq_left rfl, hmk, hw1, hro],
        (Reach.single ⟨hg.vact a (hl.vis haS), ho⟩).trans hw2⟩
    · obtain ⟨a1, a2, w, hw, hw1, hw2⟩ := hl.s3 v hv
      exact ⟨a1, by rw [hrc, ite_eq_right hva]; exact a2, w, hw, by rw [hrc, ite_eq_right hva, hmk]; exact hw1, hw2⟩

end Low

/-! ### Completing a component -/

theorem arr_get_toList {A : Array UInt32} {j : Nat} (h : j < A.size) : A[j]! = A.toList[j]'(by simpa using h) := by
  rw [getElem!_pos A j h]; simp

theorem sccBegin_eq (A : Array UInt32) (lit : Lit) (b : Nat) (hb : b < A.size) (hlit : A[b]! = lit) :
    ∀ e, b < e → e ≤ A.size → (∀ j, b < j → j < e → A[j]! ≠ lit) → sccBegin A lit e = b := by
  intro e
  induction e with
  | zero => intro h; omega
  | succ e ih =>
    intro h1 h2 h3
    unfold sccBegin
    by_cases he : e = b
    · subst he; rw [ite_eq_left (by simp [hlit])]
    · rw [ite_eq_right (by simp; exact h3 e (by omega) (by omega))]
      exact ih (by omega) (by omega) (fun j hj1 hj2 => h3 j hj1 (by omega))

theorem sccMin_spec (A : Array UInt32) (e : Nat) : ∀ i m, sccMin A e i m ≤ m ∧
    (∀ j, i ≤ j → j < e → sccMin A e i m ≤ A[j]!) ∧ (sccMin A e i m = m ∨ ∃ j, i ≤ j ∧ j < e ∧ sccMin A e i m = A[j]!) := by
  intro i m
  fun_induction sccMin A e i m with
  | case1 i m hi ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have hm : (if A[i]! < m then A[i]! else m) ≤ m ∧ (if A[i]! < m then A[i]! else m) ≤ A[i]! ∧
        ((if A[i]! < m then A[i]! else m) = m ∨ (if A[i]! < m then A[i]! else m) = A[i]!) := by
      split
      · rename_i h; exact ⟨UInt32.le_of_lt h, UInt32.le_refl _, Or.inr rfl⟩
      · rename_i h; exact ⟨UInt32.le_refl _, UInt32.not_lt.mp h, Or.inl rfl⟩
    refine ⟨UInt32.le_trans i1 hm.1, fun j hj1 hj2 => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; exact UInt32.le_trans i1 hm.2.1
      · exact i2 j (by omega) hj2
    · rcases i3 with e1 | ⟨j, hj1, hj2, e1⟩
      · rcases hm.2.2 with e2 | e2
        · exact Or.inl (e1.trans e2)
        · exact Or.inr ⟨i, Nat.le_refl _, hi, e1.trans e2⟩
      · exact Or.inr ⟨j, by omega, hj2, e1⟩
  | case2 i m hi =>
    exact ⟨UInt32.le_refl _, fun j hj1 hj2 => by omega, Or.inl rfl⟩

/-! ### Semantic consequences -/

theorem Implied.cut {Φ : (Nat → Bool) → Prop} {x y : Lit} (h1 : Implied Φ [x, y]) (h2 : Implied Φ [x, NOT y]) :
    Implied Φ [x] := by
  intro β hβ
  obtain ⟨z, hz, hv⟩ := h1 β hβ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨z, by simp, hv⟩
  · obtain ⟨w, hw, hv'⟩ := h2 β hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨w, by simp, hv'⟩
    · rw [litVal_NOT, hv] at hv'; simp at hv'

/-- `u` and `v` are equivalent under `Φ`. -/
def Equiv (Φ : (Nat → Bool) → Prop) (u v : Lit) : Prop := Implied Φ [NOT u, v] ∧ Implied Φ [u, NOT v]

theorem equiv_of_reach {Φ : (Nat → Bool) → Prop} {s : Solver} (hdb : ∀ a b, s.BinWatched a b → Implied Φ [a, b])
    {u v : Lit} (h1 : Reach s u v) (h2 : Reach s v u) : Equiv Φ u v :=
  ⟨h1.implied hdb, (h2.implied hdb).perm (fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl <;> simp)⟩

theorem Equiv.symm {Φ : (Nat → Bool) → Prop} {u v : Lit} (h : Equiv Φ u v) : Equiv Φ v u :=
  ⟨h.2.perm (fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl <;> simp),
   h.1.perm (fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl <;> simp)⟩

theorem Equiv.val {Φ : (Nat → Bool) → Prop} {u v : Lit} (h : Equiv Φ u v) {β : Nat → Bool} (hβ : Φ β) :
    litVal β u = litVal β v := by
  obtain ⟨x, hx, hxv⟩ := h.1 β hβ
  obtain ⟨y, hy, hyv⟩ := h.2 β hβ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [litVal_NOT]

theorem unsat_of_equiv {Φ : (Nat → Bool) → Prop} {u m : Lit} (h1 : Equiv Φ u m) (h2 : Equiv Φ (NOT u) m) :
    ¬ ∃ β, Φ β := by
  rintro ⟨β, hβ⟩
  have e1 := h1.val hβ; have e2 := h2.val hβ
  rw [litVal_NOT, ← e1] at e2; cases litVal β u <;> simp at e2

/-! ### The loop of `drAssign` -/

/-- The units of an inconsistent search end with a literal reaching both literals of a variable
  (the representative of a component containing both). -/
def Clash (s : Solver) (d : SubstDR) : Prop :=
  ∃ U m u, d.units.toList = U ++ [m] ∧ Reach s m u ∧ Reach s m (NOT u)

/-- The hypotheses of the loop of `drAssign` on the component `K` (the end of `A` from `b`), with
  smallest member `minLit`, before which the state was `d`. -/
structure AHyp (Φ : (Nat → Bool) → Prop) (s : Solver) (n : Nat) (d : SubstDR) (root : Lit) (markRoot : UInt32) (minLit : Lit)
    (A : Array UInt32) (b : Nat) : Prop where
  ble : b ≤ A.size
  lt : ∀ u ∈ A.toList.drop b, u.toNat < n
  equiv : ∀ u ∈ A.toList.drop b, Equiv Φ u minLit
  old : ∀ l, Pop d l → Equiv Φ l (rpD d l)
  npop : ∀ l : Lit, l.toNat < n → ¬ Pop d l → rpD d l = INVALID_LIT
  rootImp : ∀ v, markRoot.toNat ≤ mkD d v → Implied Φ [NOT root, v]
  kM : ∀ u ∈ A.toList.drop b, markRoot.toNat ≤ mkD d u
  szr : d.reach.size = n
  szp : d.repr.size = n
  even : n % 2 = 0
  small : n < 2 ^ 31
  minlt : minLit.toNat < n
  mact : s.isActive (IDX minLit) = true
  rlt : root.toNat < n
  ract : s.isActive (IDX root) = true
  rch : ∀ u ∈ A.toList.drop b, Reach s minLit u
  oldR : ∀ l, Pop d l → Reach s (rpD d l) l

/-- The invariant of the loop of `drAssign` after the members from `b` below `i`. -/
structure AInv (Φ : (Nat → Bool) → Prop) (s : Solver) (n : Nat) (d : SubstDR) (minLit : Lit) (A : Array UInt32) (b i : Nat)
    (dd : SubstDR) : Prop where
  mark : dd.mark = d.mark
  scc : dd.scc = d.scc.shrink b
  work : dd.work = d.work
  reached : dd.reached = d.reached
  szr : dd.reach.size = n
  szp : dd.repr.size = n
  rp : ∀ l, rpD dd l = if l ∈ (A.toList.drop b).take (i - b) then minLit else rpD d l
  rc : ∀ l, rcD dd l = if l ∈ (A.toList.drop b).take (i - b) then UINT_MAX.toNat else rcD d l
  units : ∀ x ∈ dd.units.toList, UOK Φ s n x
  ncomp : ∀ u ∈ (A.toList.drop b).take (i - b), NOT u ∉ (A.toList.drop b).take (i - b)
  cons : dd.inconsistent = false

theorem take_succ_drop (A : Array UInt32) (b i : Nat) (hb : b ≤ i) (hi : i < A.size) :
    (A.toList.drop b).take (i + 1 - b) = (A.toList.drop b).take (i - b) ++ [A[i]!] := by
  rw [show i + 1 - b = (i - b) + 1 by omega, List.take_add_one]
  congr 1
  rw [List.getElem?_drop, show b + (i - b) = i by omega, List.getElem?_eq_getElem (by simpa using hi)]
  simp [arr_get_toList hi]

theorem mem_drop_of {A : Array UInt32} {b i : Nat} (hb : b ≤ i) (hi : i < A.size) : A[i]! ∈ A.toList.drop b := by
  rw [arr_get_toList hi]
  have : A.toList[i]'(by simpa using hi) = (A.toList.drop b)[i - b]'(by simp; omega) := by
    simp [List.getElem_drop, show b + (i - b) = i by omega]
  rw [this]; exact List.getElem_mem _

theorem not_lt_even {n : Nat} (he : n % 2 = 0) {u : Lit} (hu : u.toNat < n) : (NOT u).toNat < n := by
  have h1 := IDX_toNat (NOT u); have h2 := IDX_toNat u; rw [IDX_NOT] at h1; omega

theorem NOT_ne_self (u : Lit) : NOT u ≠ u := NOT_ne u

/-- One member of the component gets its representative. -/
theorem AInv.step {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} {d : SubstDR} {root : Lit} {markRoot : UInt32}
    {minLit : Lit} {A : Array UInt32} {b i : Nat} {dd : SubstDR} (H : AHyp Φ s n d root markRoot minLit A b)
    (hI : AInv Φ s n d minLit A b i dd) (hbi : b ≤ i) (hi : i < A.size) :
    let dd' := { dd with repr := dd.repr.set! (A[i]!).toNat minLit, reach := dd.reach.set! (A[i]!).toNat UINT_MAX }
    (NOT A[i]! ∉ (A.toList.drop b).take (i - b) → AInv Φ s n d minLit A b (i + 1) dd') ∧
    dd'.repr[(NOT A[i]!).toNat]! = if NOT A[i]! ∈ (A.toList.drop b).take (i - b) then minLit else rpD d (NOT A[i]!) := by
  intro dd'
  have hmem := mem_drop_of hbi hi
  have hlt := H.lt _ hmem
  have hK := take_succ_drop A b i hbi hi
  have hNx : (NOT A[i]!).toNat ≠ (A[i]!).toNat := fun e => NOT_ne_self _ (UInt32.toNat_inj.mp e)
  have hrp : ∀ l, rpD dd' l = if l = A[i]! then minLit else rpD dd l := by
    intro l; unfold rpD; simp only [dd']; rw [arr_get_set]
    by_cases hl : l = A[i]!
    · subst hl; rw [ite_eq_left ⟨rfl, by rw [hI.szp]; exact hlt⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hl (UInt32.toNat_inj.mp h.1)), ite_eq_right hl]
  have hrc : ∀ l, rcD dd' l = if l = A[i]! then UINT_MAX.toNat else rcD dd l := by
    intro l; unfold rcD; simp only [dd']; rw [arr_get_set]
    by_cases hl : l = A[i]!
    · subst hl; rw [ite_eq_left ⟨rfl, by rw [hI.szr]; exact hlt⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hl (UInt32.toNat_inj.mp h.1)), ite_eq_right hl]
  refine ⟨fun hnx => ⟨hI.mark, hI.scc, hI.work, hI.reached, by simp [dd', hI.szr], by simp [dd', hI.szp],
    fun l => ?_, fun l => ?_, hI.units, ?_, hI.cons⟩, ?_⟩
  · rw [hrp, hI.rp, hK]
    by_cases hl : l = A[i]!
    · subst hl; simp
    · rw [ite_eq_right hl]; simp [hl]
  · rw [hrc, hI.rc, hK]
    by_cases hl : l = A[i]!
    · subst hl; simp
    · rw [ite_eq_right hl]; simp [hl]
  · rw [hK]
    intro u hu
    simp only [List.mem_append, List.mem_singleton, not_or] at hu ⊢
    rcases hu with hu | rfl
    · exact ⟨hI.ncomp u hu, fun e => hnx (by rw [← e, NOT_NOT]; exact hu)⟩
    · exact ⟨hnx, NOT_ne_self _⟩
  · have := hrp (NOT A[i]!); unfold rpD at this; rw [this, ite_eq_right (NOT_ne_self _)]
    have h2 := hI.rp (NOT A[i]!); unfold rpD at h2; exact h2


theorem drAssign_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} {d : SubstDR} {root : Lit} {markRoot : UInt32}
    {minLit : Lit} {A : Array UInt32} {b : Nat} (H : AHyp Φ s n d root markRoot minLit A b) (e : Nat) (he : e = A.size) :
    ∀ i dd failed, b ≤ i → i ≤ e → AInv Φ s n d minLit A b i dd →
      let r := drAssign root markRoot minLit A e i dd failed
      (∀ x ∈ r.1.units.toList, UOK Φ s n x) ∧ (r.1.inconsistent = true → (¬ ∃ β, Φ β) ∧ Clash s r.1) ∧
      (r.1.inconsistent = false → AInv Φ s n d minLit A b e r.1) := by
  intro i dd failed hbi hie hI
  fun_induction drAssign root markRoot minLit A e i dd failed with
  | case1 i dd failed hi other dd' notOther reprNotOther hinv ih =>
    subst he
    obtain ⟨hs1, hs2⟩ := hI.step H hbi hi
    have hminv : minLit ≠ INVALID_LIT := invalid_ne_lt H.small H.minlt
    have hnx : NOT A[i]! ∉ (A.toList.drop b).take (i - b) := by
      intro hx; rw [ite_eq_left hx] at hs2
      simp only [beq_iff_eq] at hinv; exact hminv (hs2.symm.trans hinv)
    exact ih (by omega) (by omega) (hs1 hnx)
  | case2 i dd failed hi other dd' notOther reprNotOther hinv hmin =>
    subst he
    obtain ⟨hs1, hs2⟩ := hI.step H hbi hi
    have hr : reprNotOther = minLit := by simp only [beq_iff_eq] at hmin; exact hmin.symm
    have hxm := mem_drop_of hbi hi
    have e1 := H.equiv _ hxm
    have hlt := not_lt_even H.even (H.lt _ hxm)
    have hs2' : reprNotOther = if NOT A[i]! ∈ (A.toList.drop b).take (i - b) then minLit else rpD d (NOT A[i]!) := hs2
    have hboth : (¬ ∃ β, Φ β) ∧ Reach s minLit (NOT A[i]!) := by
      by_cases hin : NOT A[i]! ∈ (A.toList.drop b).take (i - b)
      · exact ⟨unsat_of_equiv e1 (H.equiv _ (List.mem_of_mem_take hin)), H.rch _ (List.mem_of_mem_take hin)⟩
      · rw [ite_eq_right hin, hr] at hs2'
        have hp : Pop d (NOT A[i]!) := by
          apply Classical.byContradiction; intro hn
          rw [H.npop _ hlt hn] at hs2'
          exact invalid_ne_lt H.small H.minlt hs2'
        have e2 := H.old _ hp; rw [← hs2'] at e2
        have r2 := H.oldR _ hp; rw [← hs2'] at r2
        exact ⟨unsat_of_equiv e1 e2, r2⟩
    have hunsat := hboth.1
    refine ⟨fun x hx => ?_, fun _ => ⟨hunsat, dd.units.toList, minLit, A[i]!,
      by show (dd.units.push minLit).toList = _; exact Array.toList_push, H.rch _ hxm, hboth.2⟩,
      fun h => by simp at h⟩
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hI.units x hx
    · exact ⟨fun β hβ => absurd ⟨β, hβ⟩ hunsat, H.minlt, H.mact⟩
  | case3 i dd hi other dd' notOther reprNotOther hinv hmin ih =>
    subst he
    obtain ⟨hs1, hs2⟩ := hI.step H hbi hi
    have hnx : NOT A[i]! ∉ (A.toList.drop b).take (i - b) := by
      intro hx; rw [ite_eq_left hx] at hs2
      simp only [beq_iff_eq] at hmin; exact hmin hs2.symm
    exact ih (by omega) (by omega) (hs1 hnx)
  | case4 i dd failed hi other dd' notOther reprNotOther hinv hmin hf hmr ih =>
    subst he
    obtain ⟨hs1, hs2⟩ := hI.step H hbi hi
    have hnx : NOT A[i]! ∉ (A.toList.drop b).take (i - b) := by
      intro hx; rw [ite_eq_left hx] at hs2
      simp only [beq_iff_eq] at hmin; exact hmin hs2.symm
    exact ih (by omega) (by omega) (hs1 hnx)
  | case5 i dd failed hi other dd' notOther reprNotOther hinv hmin hf hmr ih =>
    subst he
    obtain ⟨hs1, hs2⟩ := hI.step H hbi hi
    have hnx : NOT A[i]! ∉ (A.toList.drop b).take (i - b) := by
      intro hx; rw [ite_eq_left hx] at hs2
      simp only [beq_iff_eq] at hmin; exact hmin hs2.symm
    have hI' := hs1 hnx
    have hx := mem_drop_of hbi hi
    have hunit : Implied Φ [NOT root] := by
      have h1 := H.rootImp _ (H.kM _ hx)
      have hm : markRoot.toNat ≤ mkD d (NOT A[i]!) := by
        have : ¬ (markRoot > dd'.mark[notOther.toNat]!) := by simpa using hmr
        have h3 : dd'.mark = d.mark := hI.mark
        unfold mkD; rw [← h3]; exact UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp this)
      exact Implied.cut h1 (H.rootImp _ hm)
    refine ih (by omega) (by omega) ⟨hI'.mark, hI'.scc, hI'.work, hI'.reached, hI'.szr, hI'.szp, hI'.rp,
      hI'.rc, fun x hx' => ?_, hI'.ncomp, hI'.cons⟩
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx'
    rcases hx' with hx' | rfl
    · exact hI'.units x hx'
    · exact ⟨hunit, not_lt_even H.even H.rlt, by rw [IDX_NOT]; exact H.ract⟩
  | case6 i dd failed hi =>
    have : i = e := by omega
    subst this
    exact ⟨hI.units, fun h => by rw [hI.cons] at h; simp at h, fun _ => hI⟩

/-! ### Popping a component -/

/-- The state after popping the marker and the finished literal from the work stack. -/
def dW (d : SubstDR) (t : UInt64) : SubstDR := { d with work := d.work.pop.pop, ticks := t }

section PopC
variable {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} {d : SubstDR} {pc : Lit → Nat} {P : Nat}
  {root : Lit} {M : Nat} {pre0 : List Blk} {a : Lit} {F : List Lit} {t : UInt64}

theorem pop_nodup (hl : DFr s n root M d [] (pre0 ++ [(a, [], F)])) :
    a ∉ F ∧ (∀ v ∈ sOf pre0, v ∉ a :: F) ∧ (∀ v ∈ sOf pre0, mkD d v < mkD d a) ∧ (∀ v ∈ F, mkD d a < mkD d v) := by
  have hsrt := hl.srt; rw [sOf_concat] at hsrt
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.mp hsrt
  have h2' := List.pairwise_cons.mp h2
  dsimp only at h2' h3
  refine ⟨fun h => by have := h2'.1 a h; omega, fun v hv hk => ?_, fun v hv => h3 v hv a (by simp), h2'.1⟩
  have := h3 v hv v hk; omega

theorem arr_get_of_some {A : Array UInt32} {j : Nat} {x : UInt32} (h : A.toList[j]? = some x) : A[j]! = x := by
  have hj : j < A.size := by
    apply Classical.byContradiction; intro hn
    rw [List.getElem?_eq_none (by simp; omega)] at h; simp at h
  rw [getElem!_pos A j hj, ← Array.getElem_toList]
  rw [List.getElem?_eq_getElem (by simpa using hj)] at h; simpa using h

theorem DFr.nodup {s : Solver} {n : Nat} {root : Lit} {M : Nat} {d : SubstDR} {Q0 : List Lit} {bs : List Blk}
    (hl : DFr s n root M d Q0 bs) : (sOf bs).Nodup :=
  hl.srt.imp (fun {u v} h e => by subst e; omega)

theorem pop_begin (hl : DFr s n root M d [] (pre0 ++ [(a, [], F)])) :
    sccBegin d.scc a d.scc.size = (sOf pre0).length := by
  have hsc : d.scc.toList = sOf pre0 ++ a :: F := by rw [hl.sc, sOf_concat]
  have hsz : d.scc.size = (sOf pre0).length + 1 + F.length := by rw [← Array.length_toList, hsc]; simp; omega
  have hnd : d.scc.toList.Nodup := by rw [hl.sc]; exact hl.nodup
  have hb : d.scc.toList[(sOf pre0).length]? = some a := by rw [hsc]; simp
  apply sccBegin_eq d.scc a _ (by omega) (arr_get_of_some hb) _ (by omega) (Nat.le_refl _)
  intro j hj1 hj2 e
  rw [arr_get_toList hj2] at e
  have hb' : d.scc.toList[(sOf pre0).length]'(by simp; omega) = a := by
    rw [List.getElem?_eq_getElem (by simp; omega)] at hb; simpa using hb
  have := (List.Nodup.getElem_inj hnd).mp (e.trans hb'.symm)
  omega

/-- The representative of the component: its smallest member. -/
def minOf (A : Array UInt32) (a : Lit) (b : Nat) : Lit := if A.size - b > 1 then sccMin A A.size b a else a

theorem pop_min (hl : DFr s n root M d [] (pre0 ++ [(a, [], F)])) :
    minOf d.scc a (sOf pre0).length ∈ a :: F ∧ ∀ v ∈ a :: F, minOf d.scc a (sOf pre0).length ≤ v := by
  have hsc : d.scc.toList = sOf pre0 ++ a :: F := by rw [hl.sc, sOf_concat]
  have hsz : d.scc.size = (sOf pre0).length + 1 + F.length := by rw [← Array.length_toList, hsc]; simp; omega
  have hdrop : d.scc.toList.drop (sOf pre0).length = a :: F := by rw [hsc]; simp
  have hmemK : ∀ j, (sOf pre0).length ≤ j → j < d.scc.size → d.scc[j]! ∈ a :: F := fun j h1 h2 => by
    rw [← hdrop]; exact mem_drop_of h1 h2
  have hK : ∀ v ∈ a :: F, ∃ j, (sOf pre0).length ≤ j ∧ j < d.scc.size ∧ d.scc[j]! = v := by
    intro v hv
    rw [← hdrop] at hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    refine ⟨(sOf pre0).length + k, by omega, by simp at hk; omega, ?_⟩
    rw [arr_get_toList (by simp at hk; omega)]; simp
  unfold minOf
  split
  · obtain ⟨m1, m2, m3⟩ := sccMin_spec d.scc d.scc.size (sOf pre0).length a
    refine ⟨?_, fun v hv => ?_⟩
    · rcases m3 with e | ⟨j, hj1, hj2, e⟩
      · rw [e]; simp
      · rw [e]; exact hmemK j hj1 hj2
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact m1
      · obtain ⟨j, hj1, hj2, rfl⟩ := hK v (by simp [hv]); exact m2 j hj1 hj2
  · rename_i h
    have hF : F = [] := by apply List.eq_nil_of_length_eq_zero; omega
    subst hF; simp

/-- The successors of the members of a completed component are visited and not below it. -/
theorem pop_succ (hG : GHyp s n) (hl : DFr s n root M d [] (pre0 ++ [(a, [], F)]))
    (heq : lowOf s d a = d.mark[a.toNat]!) {l y : Lit} (hlK : l ∈ a :: F) (hy : y ∈ s.succ l) :
    Vis d y ∧ y ∉ sOf pre0 := by
  have hold : (a, ([] : List Lit), F) ∈ pre0 ++ [(a, [], F)] := List.mem_append_right _ (List.mem_singleton_self _)
  have hS : sOf (pre0 ++ [(a, [], F)]) = sOf pre0 ++ a :: F := sOf_concat _ _
  obtain ⟨-, -, hpre, hF⟩ := pop_nodup hl
  obtain ⟨-, m2, -⟩ := minReach_spec hG d.reach a d.reach[a.toNat]!
  have hlow : (lowOf s d a).toNat = mkD d a := by unfold mkD; rw [heq]
  have hm2 : ∀ o ∈ s.succ a, mkD d a ≤ rcD d o := fun o ho => by
    rw [← hlow]; exact UInt32.le_iff_toNat_le.mp (m2 o ho)
  have hyS : ∀ y, y ∈ sOf pre0 → y ∈ sOf (pre0 ++ [(a, [], F)]) := fun y h => by rw [hS]; exact List.mem_append_left _ h
  rcases List.mem_cons.mp hlK with rfl | hlF
  · have hv : Vis d y := by
      rcases hl.b2 _ hold y hy with h | h
      · exact h
      · simp at h
    refine ⟨hv, fun hyp => ?_⟩
    have h1 := hm2 y hy
    have h2 := (hl.s3 y (hyS y hyp)).2.1
    have h3 := hpre y hyp; omega
  · rcases hl.l1 _ hold l hlF y hy with hp | ⟨hyS', hle⟩
    · exact ⟨hp.1, fun hyp => hp.2 (by rw [hl.sc]; exact hyS y hyp)⟩
    · refine ⟨hl.vis hyS', fun hyp => ?_⟩
      obtain ⟨y', hy', hy'F, hle'⟩ := hl.b5 _ hold l hlF
      have h1 := hm2 y' hy'
      have h3 := hpre y hyp; omega

/-- The members of the component reach each other. -/
theorem pop_reach (hl : DFr s n root M d [] (pre0 ++ [(a, [], F)])) {u v : Lit} (hu : u ∈ a :: F) (hv : v ∈ a :: F) :
    Reach s u v := by
  have hS : sOf (pre0 ++ [(a, [], F)]) = sOf pre0 ++ a :: F := sOf_concat _ _
  have hua : Reach s u a := reach_top hl u (by rw [hS]; exact List.mem_append_right _ hu)
  have hav : Reach s a v := by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .refl _
    · have := hl.rch; rw [hS, List.pairwise_append] at this
      exact List.rel_of_pairwise_cons this.2.1 hv
  exact hua.trans hav

theorem pop_ahyp (hG : GHyp s n) (hg : DG Φ s n d pc P) (hl : DFr s n root M d [] (pre0 ++ [(a, [], F)]))
    (hdb : ∀ x y, s.BinWatched x y → Implied Φ [x, y]) {markRoot : UInt32} (hM : markRoot.toNat = M) :
    AHyp Φ s n (dW d t) root markRoot (minOf d.scc a (sOf pre0).length) d.scc (sOf pre0).length := by
  have hsc : d.scc.toList = sOf pre0 ++ a :: F := by rw [hl.sc, sOf_concat]
  have hdrop : d.scc.toList.drop (sOf pre0).length = a :: F := by rw [hsc]; simp
  have hS : sOf (pre0 ++ [(a, [], F)]) = sOf pre0 ++ a :: F := sOf_concat _ _
  have hKS : ∀ u ∈ a :: F, u ∈ sOf (pre0 ++ [(a, [], F)]) := fun u hu => by rw [hS]; exact List.mem_append_right _ hu
  obtain ⟨hmK, -⟩ := pop_min hl
  refine ⟨by rw [← Array.length_toList, hsc]; simp, fun u hu => ?_, fun u hu => ?_, fun l hp => ?_, hg.npop,
    fun v hv => ?_, fun u hu => ?_, hg.szr, hg.szp, hG.even, hG.small, ?_, hg.vact _ (hl.vis (hKS _ hmK)),
    hG.act _ hl.rootAct, hl.rootAct, fun u hu => ?_, fun l hp => (hg.pop l hp).2.2.1⟩
  · rw [hdrop] at hu; exact vis_lt hg.szm (hl.vis (hKS u hu))
  · rw [hdrop] at hu; exact equiv_of_reach hdb (pop_reach hl hu hmK) (pop_reach hl hmK hu)
  · obtain ⟨-, a2, a3, -, -⟩ := hg.pop l hp; exact equiv_of_reach hdb a2 a3
  · exact (hl.rt v (by rw [← hM]; exact hv)).implied hdb
  · rw [hdrop] at hu; rw [hM]; exact (hl.s3 u (hKS u hu)).1
  · exact vis_lt hg.szm (hl.vis (hKS _ hmK))
  · rw [hdrop] at hu; exact pop_reach hl hmK hu

theorem sccPop_spec (hG : GHyp s n) (hg : DG Φ s n d pc P) (hl : DFr s n root M d [] (pre0 ++ [(a, [], F)]))
    (hdb : ∀ x y, s.BinWatched x y → Implied Φ [x, y]) {markRoot : UInt32} (hM : markRoot.toNat = M)
    (heq : lowOf s d a = d.mark[a.toNat]!) (hcons : d.inconsistent = false) (failed : Bool)
    {b : Nat} (hb : b = (sOf pre0).length) {m : Lit} (hm : m = minOf d.scc a (sOf pre0).length) :
    let r := drAssign root markRoot m d.scc d.scc.size b
      { repr := d.repr, mark := d.mark, reach := d.reach, scc := d.scc.shrink b, work := d.work.pop.pop,
        units := d.units, reached := d.reached, inconsistent := d.inconsistent, ticks := t } failed
    (∀ x ∈ r.1.units.toList, UOK Φ s n x) ∧ (r.1.inconsistent = true → (¬ ∃ β, Φ β) ∧ Clash s r.1) ∧
    (r.1.inconsistent = false → DG Φ s n r.1 (fun v => if v ∈ a :: F then P else pc v) (P + 1) ∧
      DFr s n root M r.1 [] pre0 ∧ r.1.mark = d.mark) := by
  subst hb hm
  intro r
  have H := pop_ahyp (t := t) hG hg hl hdb hM
  have hsc : d.scc.toList = sOf pre0 ++ a :: F := by rw [hl.sc, sOf_concat]
  have hsz : d.scc.size = (sOf pre0).length + (F.length + 1) := by rw [← Array.length_toList, hsc]; simp
  have hdrop : d.scc.toList.drop (sOf pre0).length = a :: F := by rw [hsc]; simp
  have hI0 : AInv Φ s n (dW d t) (minOf d.scc a (sOf pre0).length) d.scc (sOf pre0).length (sOf pre0).length
      { repr := d.repr, mark := d.mark, reach := d.reach, scc := d.scc.shrink (sOf pre0).length, work := d.work.pop.pop,
        units := d.units, reached := d.reached, inconsistent := d.inconsistent, ticks := t } :=
    ⟨rfl, rfl, rfl, rfl, hg.szr, hg.szp, fun l => by simp [rpD, dW], fun l => by simp [rcD, dW],
      hg.units, fun u hu => by simp at hu, hcons⟩
  obtain ⟨r1, r2, r3⟩ := drAssign_spec H d.scc.size rfl (sOf pre0).length _ failed (Nat.le_refl _) (by omega) hI0
  refine ⟨r1, r2, fun hc => ?_⟩
  have hI := r3 hc
  generalize hr : r.1 = R at hI hc
  have hR : r.1 = R := hr
  clear hr r1 r2 r3
  have hK : (d.scc.toList.drop (sOf pre0).length).take (d.scc.size - (sOf pre0).length) = a :: F := by
    rw [hdrop, hsz]; simp
  have hrp : ∀ l, rpD R l = if l ∈ a :: F then minOf d.scc a (sOf pre0).length else rpD d l := by
    intro l; rw [hI.rp, hK]; rfl
  have hrc : ∀ l, rcD R l = if l ∈ a :: F then UINT_MAX.toNat else rcD d l := by
    intro l; rw [hI.rc, hK]; rfl
  have hmk : mkD R = mkD d := by funext l; unfold mkD; rw [hI.mark]; rfl
  have hV : Vis R = Vis d := by funext l; unfold Vis; rw [hmk]
  have hscR : R.scc.toList = sOf pre0 := by rw [hI.scc]; simp [dW, hsc]
  have hS : sOf (pre0 ++ [(a, [], F)]) = sOf pre0 ++ a :: F := sOf_concat _ _
  have hKS : ∀ u ∈ a :: F, u ∈ sOf (pre0 ++ [(a, [], F)]) := fun u hu => by rw [hS]; exact List.mem_append_right _ hu
  obtain ⟨haF, hpreK, hpre, hFm⟩ := pop_nodup hl
  have hPop : ∀ l, Pop R l ↔ Pop d l ∨ l ∈ a :: F := by
    intro l
    unfold Pop; rw [hV, hscR, show d.scc.toList = sOf pre0 ++ a :: F from hsc, List.mem_append]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hk : l ∈ a :: F
      · exact Or.inr hk
      · exact Or.inl ⟨h1, fun h => h.elim h2 hk⟩
    · rintro (⟨h1, h2⟩ | hk)
      · exact ⟨h1, fun h => h2 (Or.inl h)⟩
      · exact ⟨hl.vis (hKS l hk), fun h => hpreK l h hk⟩
  have hoK : ∀ l, Pop d l → l ∉ a :: F := fun l hp hk => hp.2 (by rw [hl.sc]; exact hKS l hk)
  obtain ⟨hmK, hmin⟩ := pop_min hl
  have hrpS : ∀ l, Pop d l → rpD d l ∉ a :: F := fun l hp => hoK _ (hg.pop l hp).2.2.2.1
  refine ⟨⟨by rw [hI.mark]; exact hg.szm, hI.szr, hI.szp, by rw [hI.reached, hmk]; exact hg.cnt,
    by rw [hmk, hI.reached]; exact hg.mkle, by rw [hV, hmk]; exact hg.inj, by rw [hV]; exact hg.vact,
    fun l hp => ?_, fun l l' h1 h2 => ?_, fun l l' h1 h2 hpc => ?_, fun l hp y hy => ?_, fun l hp => ?_,
    fun l hl' hp => ?_, fun l h1 h2 => ?_, hI.units⟩, ?_, hI.mark⟩
  · -- pop
    rcases (hPop l).mp hp with hp | hk
    · have hk := hoK l hp
      obtain ⟨a1, a2, a3, a4, a5⟩ := hg.pop l hp
      rw [hrc, ite_eq_right hk, hrp, ite_eq_right hk]
      refine ⟨a1, a2, a3, (hPop _).mpr (Or.inl a4), ?_⟩
      simp only [ite_eq_right hk, ite_eq_right (hrpS l hp)]; exact a5
    · rw [hrc, ite_eq_left hk, hrp, ite_eq_left hk]
      refine ⟨rfl, pop_reach hl hk hmK, pop_reach hl hmK hk, (hPop _).mpr (Or.inr hmK), ?_⟩
      simp only [ite_eq_left hk, ite_eq_left hmK]
  · -- cls
    rcases (hPop l).mp h1 with h1 | hk1 <;> rcases (hPop l').mp h2 with h2 | hk2
    · rw [hrp, hrp, ite_eq_right (hoK l h1), ite_eq_right (hoK l' h2)]
      simp only [ite_eq_right (hoK l h1), ite_eq_right (hoK l' h2)]; exact hg.cls l l' h1 h2
    · rw [hrp, hrp, ite_eq_right (hoK l h1), ite_eq_left hk2]
      simp only [ite_eq_right (hoK l h1), ite_eq_left hk2]
      have := hg.pcb l h1
      constructor
      · intro h; omega
      · intro h; exact absurd (h ▸ hmK) (hrpS l h1)
    · rw [hrp, hrp, ite_eq_left hk1, ite_eq_right (hoK l' h2)]
      simp only [ite_eq_left hk1, ite_eq_right (hoK l' h2)]
      have := hg.pcb l' h2
      constructor
      · intro h; omega
      · intro h; exact absurd (h ▸ hmK) (hrpS l' h2)
    · rw [hrp, hrp, ite_eq_left hk1, ite_eq_left hk2]
      simp only [ite_eq_left hk1, ite_eq_left hk2]
  · -- min
    rcases (hPop l).mp h1 with h1 | hk1 <;> rcases (hPop l').mp h2 with h2 | hk2
    · simp only [ite_eq_right (hoK l h1), ite_eq_right (hoK l' h2)] at hpc
      rw [hrp, ite_eq_right (hoK l h1)]; exact hg.min l l' h1 h2 hpc
    · simp only [ite_eq_right (hoK l h1), ite_eq_left hk2] at hpc
      have := hg.pcb l h1; omega
    · simp only [ite_eq_left hk1, ite_eq_right (hoK l' h2)] at hpc
      have := hg.pcb l' h2; omega
    · rw [hrp, ite_eq_left hk1]; exact hmin l' hk2
  · -- clos
    rcases (hPop l).mp hp with hp | hk
    · obtain ⟨c1, c2⟩ := hg.clos l hp y hy
      refine ⟨(hPop y).mpr (Or.inl c1), ?_⟩
      simp only [ite_eq_right (hoK l hp), ite_eq_right (hoK y c1)]; exact c2
    · obtain ⟨hvy, hny⟩ := pop_succ hG hl heq hk hy
      by_cases hyK : y ∈ a :: F
      · refine ⟨(hPop y).mpr (Or.inr hyK), ?_⟩; simp only [ite_eq_left hyK, ite_eq_left hk]; exact Nat.le_refl _
      · have hpy : Pop d y := ⟨hvy, by rw [hsc, List.mem_append]; exact fun h => h.elim hny hyK⟩
        refine ⟨(hPop y).mpr (Or.inl hpy), ?_⟩
        simp only [ite_eq_right hyK, ite_eq_left hk]; exact Nat.le_of_lt (hg.pcb y hpy)
  · -- pcb
    rcases (hPop l).mp hp with hp | hk
    · simp only [ite_eq_right (hoK l hp)]; have := hg.pcb l hp; omega
    · simp only [ite_eq_left hk]; omega
  · -- npop
    have h1 : ¬ Pop d l := fun h => hp ((hPop l).mpr (Or.inl h))
    have h2 : l ∉ a :: F := fun h => hp ((hPop l).mpr (Or.inr h))
    rw [hrp, ite_eq_right h2]; exact hg.npop l hl' h1
  · -- compl
    rcases (hPop l).mp h1 with h1 | hk1 <;> rcases (hPop _).mp h2 with h2 | hk2
    · rw [hrp, hrp, ite_eq_right (hoK l h1), ite_eq_right (hoK _ h2)]; exact hg.compl l h1 h2
    · rw [hrp, hrp, ite_eq_right (hoK l h1), ite_eq_left hk2]; exact fun e => hrpS l h1 (e ▸ hmK)
    · rw [hrp, hrp, ite_eq_left hk1, ite_eq_right (hoK _ h2)]; exact fun e => hrpS _ h2 (e ▸ hmK)
    · have hK' : (d.scc.toList.drop (sOf pre0).length).take (d.scc.size - (sOf pre0).length) = a :: F := hK
      have := hI.ncomp l (by rw [hK']; exact hk1); rw [hK'] at this; exact absurd hk2 this
  · -- the frames below
    have hpreM : ∀ b ∈ pre0, b ∈ pre0 ++ [(a, [], F)] := fun b hb => List.mem_append_left _ hb
    have hinS : ∀ b ∈ pre0, b.1 ∈ sOf pre0 ∧ ∀ v ∈ b.2.2, v ∈ sOf pre0 :=
      fun b hb => ⟨mem_sOf.mpr ⟨b, hb, Or.inl rfl⟩, fun v hv => mem_sOf.mpr ⟨b, hb, Or.inr hv⟩⟩
    have hnK : ∀ v ∈ sOf pre0, v ∉ a :: F := fun v hv => hpreK v hv
    have hrcS : ∀ v ∈ sOf pre0, rcD R v = rcD d v := fun v hv => by rw [hrc, ite_eq_right (hnK v hv)]
    have hsrt := hl.srt; rw [hS] at hsrt
    have hrch := hl.rch; rw [hS] at hrch
    refine ⟨?_, hscR, ?_, fun b rest h => hl.hd b (rest ++ [(a, [], F)]) (by rw [h]; rfl), ?_,
      fun b hb y hy => hl.b1 b (hpreM b hb) y hy, fun b hb y hy => by rw [hV]; exact hl.b2 b (hpreM b hb) y hy,
      fun b hb => by rw [hrcS _ (hinS b hb).1, hmk]; exact hl.b3 b (hpreM b hb),
      fun b hb v hv => by rw [hrcS _ ((hinS b hb).2 v hv), hmk]; exact hl.b4 b (hpreM b hb) v hv,
      fun b hb v hv => ?_, fun b hb v hv y hy => ?_, by rw [hmk]; exact (List.pairwise_append.mp hsrt).1,
      (List.pairwise_append.mp hrch).1, fun v hv => ?_, by rw [hmk]; exact hl.rt, fun v hv hv' => ?_, hl.rootAct,
      hl.Mpos, by rw [hI.reached]; exact hl.Mle⟩
    · rw [hI.work]
      show d.work.pop.pop.toList = _
      rw [Array.toList_pop, Array.toList_pop, hl.w, wOf_concat]
      rw [show wOf [] pre0 ++ a :: INVALID_LIT :: [] = (wOf [] pre0 ++ [a]) ++ [INVALID_LIT] by simp,
        List.dropLast_concat, List.dropLast_concat]
    · by_cases h : pre0 = []
      · subst h
        have hra : a = root := hl.hd (a, [], F) [] (by simp)
        refine Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
        rw [hV, ← hra]; exact hl.vis (hKS a (by simp))
      · exact Or.inr ⟨h, rfl⟩
    · have := hl.ch
      rw [List.map_append, List.map_cons, List.map_nil, chainL_concat] at this
      exact this.1
    · obtain ⟨y, hy, hyF, hle⟩ := hl.b5 b (hpreM b hb) v hv
      exact ⟨y, hy, hyF, by rw [hrcS _ ((hinS b hb).2 y hyF), hrcS _ ((hinS b hb).2 v hv)]; exact hle⟩
    · rw [hrcS _ ((hinS b hb).2 v hv), hmk]
      rcases hl.l1 b (hpreM b hb) v hv y hy with hp | ⟨hyS, hle⟩
      · exact Or.inl ((hPop y).mpr (Or.inl hp))
      · rw [hS, List.mem_append] at hyS
        rcases hyS with hyS | hyK
        · exact Or.inr ⟨hyS, hle⟩
        · exact Or.inl ((hPop y).mpr (Or.inr hyK))
    · have hv0 : v ∈ sOf (pre0 ++ [(a, [], F)]) := by rw [hS]; exact List.mem_append_left _ hv
      obtain ⟨a1, a2, w, hw, hw1, hw2⟩ := hl.s3 v hv0
      have hwS : w ∈ sOf pre0 := by
        rw [hS, List.mem_append] at hw
        rcases hw with hw | hwK
        · exact hw
        · exfalso
          have h1 := hpre v hv
          rcases List.mem_cons.mp hwK with rfl | hwF
          · omega
          · have := hFm w hwF; omega
      refine ⟨by rw [hmk]; exact a1, by rw [hrcS v hv, hmk]; exact a2, w, hwS, by rw [hmk, hrcS v hv]; exact hw1, hw2⟩
    · rw [hV] at hv; rw [hmk] at hv'
      exact (hPop v).mpr (Or.inl (hl.cur v hv hv'))

end PopC


/-! ### The search from a root -/

/-- The outcome of the search from `root` (started in state `d0`). -/
def DWOut (Φ : (Nat → Bool) → Prop) (s : Solver) (n : Nat) (root : Lit) (d0 d' : SubstDR) : Prop :=
  (∀ x ∈ d'.units.toList, UOK Φ s n x) ∧ (d'.inconsistent = true → (¬ ∃ β, Φ β) ∧ Clash s d') ∧
  (d'.inconsistent = false → ∃ pc P, DG Φ s n d' pc P ∧ d'.work.toList = [] ∧
    d'.scc.toList = [] ∧ Vis d' root ∧ ∀ l, Vis d0 l → Vis d' l)

/-- Visiting an unmarked literal keeps the bound of the work loop. -/
theorem dwInv_push {s : Solver} {d : SubstDR} {y : Lit} {t : UInt64} (hd : DWInv s d) (hA : DRAct s)
    (hlt : y.toNat < 2 * s.vars.toNat) (h0 : d.mark[y.toNat]! = 0) : DWInv s (dPush s d y t) := by
  have hM := hd.mark hA hlt h0
  refine ⟨by simp only [dPush, Array.size_set!]; exact hd.size, fun x hx => ?_, ?_⟩
  · rcases drPushOthers_mem s _ _ 0 _ x hx with hx | hx
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact hd.work x hx
      · exact Or.inl hx
    · exact Or.inr (hA.1 x hx)
  · show (d.reached + 1).toNat + (d.mark.set! y.toNat (d.reached + 1)).count 0 ≤ (d.mark.set! y.toNat (d.reached + 1)).size
    rw [Array.size_set!]; have := hd.cnt; omega

/-- Assigning the representatives of a component keeps the bound of the work loop. -/
theorem dwInv_assign {s : Solver} {d : SubstDR} (hd : DWInv s d) (root : Lit) (markRoot m : UInt32) (A : Array UInt32)
    (e b : Nat) (sc : Array UInt32) (t : UInt64) (failed : Bool) :
    DWInv s (drAssign root markRoot m A e b
      { repr := d.repr, mark := d.mark, reach := d.reach, scc := sc, work := d.work.pop.pop, units := d.units,
        reached := d.reached, inconsistent := d.inconsistent, ticks := t } failed).1 := by
  have hr := drAssign_keep root markRoot m A e b
    { repr := d.repr, mark := d.mark, reach := d.reach, scc := sc, work := d.work.pop.pop, units := d.units,
      reached := d.reached, inconsistent := d.inconsistent, ticks := t } failed
  exact hd.pop hr.1 hr.2.2 (fun x hx => by rw [hr.2.1] at hx; exact mem_pop_toList (mem_pop_toList hx))

theorem dwOut_if {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} {root : Lit} {d0 : SubstDR} {X Y : SubstDR × Bool}
    (h1 : X.1.inconsistent = true → DWOut Φ s n root d0 X.1) (h2 : X.1.inconsistent = false → DWOut Φ s n root d0 Y.1) :
    DWOut Φ s n root d0 (if X.1.inconsistent then X else Y).1 := by
  cases h : X.1.inconsistent
  · rw [ite_eq_right (by simp)]; exact h2 h
  · rw [ite_eq_left rfl]; exact h1 h

/-- The search from `root`, by induction on the unmarked entries and the size of the work stack. -/
theorem drWork_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} (hG : GHyp s n)
    (hdb : ∀ x y, s.BinWatched x y → Implied Φ [x, y]) {markRoot : UInt32} {M : Nat}
    (hM : markRoot.toNat = M) (d0 : SubstDR) (hA : DRAct s) :
    ∀ (k w : Nat) (root : Lit) (d : SubstDR) (failed : Bool) (hd : DWInv s d) (Q0 : List Lit) (bs : List Blk)
      (pc : Lit → Nat) (P : Nat), d.mark.count 0 = k → d.work.size = w →
      DG Φ s n d pc P → DFr s n root M d Q0 bs → d.inconsistent = false → (∀ l, Vis d0 l → Vis d l) →
      DWOut Φ s n root d0 (drWork s root markRoot hA d failed hd).1 := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro w
  induction w using Nat.strongRecOn with
  | _ w ihw =>
  intro root d failed hd Q0 bs pc P hk hwk hg hl hc hmono
  rw [drWork]
  by_cases hsz : d.work.size = 0
  · rw [dite_eq_left (by simp [hsz])]
    have hw0 : d.work.toList = [] := by
      apply List.eq_nil_of_length_eq_zero; simp [hsz]
    have hw := hl.w; rw [hw0] at hw
    have hQ0 : Q0 = [] := by unfold wOf at hw; exact (List.append_eq_nil_iff.mp hw.symm).1
    have hbs : bs = [] := by
      unfold wOf at hw
      have := (List.append_eq_nil_iff.mp hw.symm).2
      rcases bs with _ | ⟨b, bs⟩
      · rfl
      · simp at this
    refine ⟨hg.units, fun h => by rw [hc] at h; simp at h, fun _ => ⟨pc, P, hg, hw0, by rw [hl.sc, hbs]; rfl, ?_, hmono⟩⟩
    rcases hl.q0 with ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨h, _⟩
    · exact h
    · rw [hQ0] at h; simp at h
    · exact absurd hbs h
  rw [dite_eq_right (by simp [hc, hsz])]
  dsimp only
  have hne : d.work.toList ≠ [] := by
    intro h; apply hsz; rw [← Array.length_toList, h]; rfl
  obtain ⟨Wp, y, hw⟩ : ∃ Wp y, d.work.toList = Wp ++ [y] := by
    rcases List.eq_nil_or_concat d.work.toList with h | ⟨Wp, y, h⟩
    · exact absurd h hne
    · exact ⟨Wp, y, by simpa using h⟩
  have hback : d.work.back! = y := back!_of_toList hw
  subst hback
  have hn := hG.small
  have hsz1 : d.work.pop.size < w := by simp only [Array.size_pop]; omega
  have hsz2 : d.work.pop.pop.size < w := by simp only [Array.size_pop]; omega
  rcases top_cases hl hw with ⟨hbs, hQ, hy, hnv⟩ | ⟨hyI, pre0, a, F, hbs⟩ | ⟨pre, a, Q, F, hbs⟩
  · -- visiting the root
    subst hbs hQ hy
    have hrn : d.work.back!.toNat < n := hG.act _ hl.rootAct
    rw [dite_eq_right (by simpa using invalid_ne_lt hn hrn)]
    have hm0 : d.mark[d.work.back!.toNat]! = 0 := by
      unfold Vis mkD at hnv; exact UInt32.toNat_inj.mp (by simpa using hnv)
    rw [dite_eq_left (by simpa using hm0)]
    have hlt := hA.1 _ hl.rootAct
    have hcnt := (hd.mark hA hlt hm0).2
    exact ihk _ (by show (d.mark.set! d.work.back!.toNat (d.reached + 1)).count 0 < k; omega) _ _
      (dPush s d d.work.back! _) failed (dwInv_push hd hA hlt hm0) [] [(d.work.back!, newQ s d d.work.back!, [])] pc P
      rfl rfl (push_dg hG hg hrn hnv hl.rootAct) (push_dl_root hG hg hl hnv) hc
      (fun l hl' => (push_vis hg hrn hnv hn l).mpr (Or.inr (hmono l hl')))
  · -- finishing the active literal of the top frame
    subst hbs
    rw [dite_eq_left (by simp [hyI])]
    have hQ0 : Q0 = [] := by
      rcases hl.q0 with ⟨h, -⟩ | ⟨-, h⟩
      · simp at h
      · exact h
    subst hQ0
    have hpop : d.work.pop.back! = a := by
      apply back!_of_toList (l := wOf [] pre0)
      rw [Array.toList_pop, hl.w, wOf_concat]
      rw [show wOf [] pre0 ++ a :: INVALID_LIT :: [] = (wOf [] pre0 ++ [a]) ++ [INVALID_LIT] by simp,
        List.dropLast_concat]
    subst hpop
    split
    · rename_i hlow
      have hne' : lowOf s d d.work.pop.back! ≠ d.mark[d.work.pop.back!.toNat]! := by simpa using hlow
      obtain ⟨pre, a', Q', F', rfl⟩ := low_split hG hg hl hne'
      have hl' : DFr s n root M d [] (pre ++ [(a', Q', F'), (d.work.pop.back!, [], F)]) := by simpa using hl
      exact ihw _ hsz2 _ (dLow s d d.work.pop.back! _) failed
        (hd.pop rfl rfl (fun _ hx => mem_pop_toList (mem_pop_toList hx))) []
        (pre ++ [(a', Q', F' ++ d.work.pop.back! :: F)]) pc P hk rfl (low_dg hg hl) (low_dl hG hg hl' hne') hc hmono
    · rename_i hlow
      have heq : lowOf s d d.work.pop.back! = d.mark[d.work.pop.back!.toNat]! := by simpa using hlow
      have hb := pop_begin hl
      obtain ⟨r1, r2, r3⟩ := sccPop_spec
        (t := d.ticks + 1 + cacheLines (UInt64.ofNat (s.watchesOf (NOT d.work.pop.back!)).size))
        hG hg hl hdb hM heq hc failed hb
        (m := if d.scc.size - sccBegin d.scc d.work.pop.back! d.scc.size > 1 then
          sccMin d.scc d.scc.size (sccBegin d.scc d.work.pop.back! d.scc.size) d.work.pop.back! else d.work.pop.back!)
        (by rw [hb]; rfl)
      have hkeep := drAssign_keep root markRoot
        (if d.scc.size - sccBegin d.scc d.work.pop.back! d.scc.size > 1 then
          sccMin d.scc d.scc.size (sccBegin d.scc d.work.pop.back! d.scc.size) d.work.pop.back! else d.work.pop.back!)
        d.scc d.scc.size (sccBegin d.scc d.work.pop.back! d.scc.size)
        { repr := d.repr, mark := d.mark, reach := d.reach, scc := d.scc.shrink (sccBegin d.scc d.work.pop.back! d.scc.size),
          work := d.work.pop.pop, units := d.units, reached := d.reached, inconsistent := d.inconsistent,
          ticks := d.ticks + 1 + cacheLines (UInt64.ofNat (s.watchesOf (NOT d.work.pop.back!)).size) } failed
      refine dwOut_if (fun hci => ⟨r1, r2, fun h => by rw [hci] at h; simp at h⟩) (fun hci' => ?_)
      · obtain ⟨g1, g2, g3⟩ := r3 hci'
        exact ihw _ (by rw [hkeep.2.1]; exact hsz2) _ _ _ (dwInv_assign hd _ _ _ _ _ _ _ _ failed) [] pre0 _ _
          (by rw [g3]; exact hk) rfl g1 g2 hci' (fun l hl' => by unfold Vis mkD; rw [g3]; exact hmono l hl')
  · -- a pending literal
    subst hbs
    have hQ0 : Q0 = [] := by
      rcases hl.q0 with ⟨h, -⟩ | ⟨-, h⟩
      · simp at h
      · exact h
    subst hQ0
    have hyS : d.work.back! ∈ s.succ a := hl.b1 _ (List.mem_append_right _ (List.mem_singleton_self _)) _ (by simp)
    have hyn : d.work.back!.toNat < n := hG.succ_lt hyS
    rw [dite_eq_right (by simpa using invalid_ne_lt hn hyn)]
    by_cases hm0 : d.mark[d.work.back!.toNat]! = 0
    · rw [dite_eq_left (by simpa using hm0)]
      have hnv : ¬ Vis d d.work.back! := by
        unfold Vis mkD; rw [hm0]; simp
      have hlt := hA.1 _ (succ_act hyS)
      have hcnt := (hd.mark hA hlt hm0).2
      exact ihk _ (by show (d.mark.set! d.work.back!.toNat (d.reached + 1)).count 0 < k; omega) _ _
        (dPush s d d.work.back! _) failed (dwInv_push hd hA hlt hm0) []
        (pre ++ [(a, Q, F), (d.work.back!, newQ s d d.work.back!, [])]) pc P rfl rfl
        (push_dg hG hg hyn hnv (succ_act hyS)) (push_dl hG hg hl rfl hnv) hc
        (fun l hl' => (push_vis hg hyn hnv hn l).mpr (Or.inr (hmono l hl')))
    · rw [dite_eq_right (by simpa using hm0)]
      have hv : Vis d d.work.back! := by
        unfold Vis mkD; intro h; apply hm0; exact UInt32.toNat_inj.mp (by simpa using h)
      exact ihw _ hsz1 _ { d with work := d.work.pop } failed (hd.pop rfl rfl (fun _ hx => mem_pop_toList hx)) []
        (pre ++ [(a, Q, F)]) pc P hk rfl
        (dg_of_reach hg rfl rfl rfl rfl rfl hg.szr (fun _ _ => rfl)) (dl_skip hl hv) hc hmono

/-! ### The search over all roots -/

theorem drRoots_stop (s : Solver) (hA : DRAct s) (j : Nat) (d : SubstDR) (hd : DWInv s d) (h : d.inconsistent = true) :
    drRoots s hA j d hd = d := by
  rw [drRoots]; split
  · simp
  · rfl

/-- The outcome of the search over all roots from literal `i` on. -/
def DROut (Φ : (Nat → Bool) → Prop) (s : Solver) (n : Nat) (d : SubstDR) : Prop :=
  (∀ x ∈ d.units.toList, UOK Φ s n x) ∧ (d.inconsistent = true → (¬ ∃ β, Φ β) ∧ Clash s d) ∧
  (d.inconsistent = false → ∃ pc P, DG Φ s n d pc P ∧ d.scc.toList = [] ∧
    ∀ l : Lit, l.toNat < n → s.isActive (IDX l) = true → Vis d l)

theorem dl_start {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} {d : SubstDR} {pc : Lit → Nat} {P : Nat}
    (hg : DG Φ s n d pc P) (hw : d.work.toList = []) (hs : d.scc.toList = []) {root : Lit}
    (hv : ¬ Vis d root) (ha : s.isActive (IDX root) = true) :
    DFr s n root (d.reached.toNat + 1) { d with work := d.work.push root } [root] [] := by
  refine ⟨by simp [hw, wOf], hs, Or.inl ⟨rfl, Or.inr ⟨rfl, hv⟩⟩, fun b rest h => by simp at h, by simp [ChainL],
    fun b hb => by simp at hb, fun b hb => by simp at hb, fun b hb => by simp at hb, fun b hb => by simp at hb,
    fun b hb => by simp at hb, fun b hb => by simp at hb, by simp [sOf], by simp [sOf], fun v hv => by simp [sOf] at hv,
    fun v hv => ?_, fun v hv _ => ⟨hv, by show v ∉ d.scc.toList; rw [hs]; simp⟩, ha, by omega, Nat.le_refl _⟩
  have := hg.mkle v; exact absurd hv (by show ¬ (d.reached.toNat + 1 ≤ mkD d v); omega)

theorem drRoots_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (hG : GHyp s (2 * s.vars.toNat))
    (hdb : ∀ x y, s.BinWatched x y → Implied Φ [x, y]) (hA : DRAct s) :
    ∀ i d (hd : DWInv s d) pc P, DG Φ s (2 * s.vars.toNat) d pc P → d.work.toList = [] → d.scc.toList = [] →
      d.inconsistent = false →
      (∀ l : Lit, l.toNat < i → l.toNat < 2 * s.vars.toNat → s.isActive (IDX l) = true → Vis d l) →
      DROut Φ s (2 * s.vars.toNat) (drRoots s hA i d hd) := by
  intro i d hd pc P hg hw hs hc hall
  induction i, d, hd using drRoots.induct s hA generalizing pc P with
  | case1 i d hd hi hie => rw [hc] at hie; simp at hie
  | case2 i d hd hi hie root hskip ih =>
    rw [drRoots, dite_eq_left hi, ite_eq_right hie]; dsimp only
    rw [ite_eq_left hskip]
    refine ih pc P hg hw hs hc (fun l hl1 hl2 ha => ?_)
    by_cases hli : l.toNat = i
    · have hlr : l = root := by
        apply UInt32.toNat_inj.mp; rw [hli]; exact (ofNat_toNat_lit hG.small hi).symm
      subst hlr
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hskip
      rcases hskip with h | h
      · unfold Vis mkD; rw [hli]; intro h'; exact h (UInt32.toNat_inj.mp (by rw [h']; rfl))
      · rw [ha] at h; simp at h
    · exact hall l (by omega) hl2 ha
  | case3 i d hd hi hie root hskip hw' ih =>
    rw [drRoots, dite_eq_left hi, ite_eq_right hie]; dsimp only
    rw [ite_eq_right hskip]
    have hn := hG.small
    have hrt : root.toNat = i := ofNat_toNat_lit hn hi
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, Decidable.not_not] at hskip
    have hnv : ¬ Vis d root := by unfold Vis mkD; rw [hrt, hskip.1]; simp
    have ha : s.isActive (IDX root) = true := by simpa using hskip.2
    have hR := reached_le hg
    have hRn : d.reached.toNat < 2 * s.vars.toNat := push_R hg (by rw [hrt]; exact hi) hnv
    have hM : (d.reached + 1).toNat = d.reached.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    have hg' : DG Φ s (2 * s.vars.toNat) { d with work := d.work.push root } pc P :=
      dg_of_reach hg rfl rfl rfl rfl rfl hg.szr (fun _ _ => rfl)
    obtain ⟨o1, o2, o3⟩ := drWork_spec hG hdb hM { d with work := d.work.push root } hA _ _ root
      { d with work := d.work.push root } false hw' [root] [] pc P rfl rfl hg' (dl_start hg hw hs hnv ha) hc (fun _ h => h)
    cases hci : (drWork s root (d.reached + 1) hA { d with work := d.work.push root } false hw').1.inconsistent
    · obtain ⟨pc', P', g1, g2, g3, g4, g5⟩ := o3 hci
      refine ih pc' P' g1 g2 g3 hci (fun l hl1 hl2 ha' => ?_)
      by_cases hli : l.toNat = i
      · have hlr : l = root := by
          apply UInt32.toNat_inj.mp; rw [hli, hrt]
        subst hlr; exact g4
      · exact g5 l (hall l (by omega) hl2 ha')
    · rw [drRoots_stop s hA (i + 1) _ (drWork_inv s root (d.reached + 1) hA _ false hw') hci]
      exact ⟨o1, o2, fun h => by rw [hci] at h; simp at h⟩
  | case4 i d hd hi =>
    rw [drRoots, dite_eq_right hi]
    exact ⟨hg.units, fun h => by rw [hc] at h; simp at h, fun _ => ⟨pc, P, hg, hs,
      fun l hl ha => hall l (by omega) hl ha⟩⟩

/-! ### The representatives -/

/-- The initial search state of `determineRepresentatives`. -/
def dInit (n : Nat) : SubstDR :=
  { repr := Array.replicate n INVALID_LIT, mark := Array.replicate n 0, reach := Array.replicate n 0, scc := #[],
    work := #[], units := #[] }

theorem replicate_get (n : Nat) (v : UInt32) (j : Nat) (hj : j < n) : (Array.replicate n v)[j]! = v := by
  rw [getElem!_pos _ j (by simpa using hj)]; simp

theorem dInit_dg {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} : DG Φ s n (dInit n) (fun _ => 0) 0 := by
  have hm : ∀ l, mkD (dInit n) l = 0 := by
    intro l; unfold mkD dInit
    by_cases hl : l.toNat < n
    · rw [replicate_get _ _ _ hl]; rfl
    · rw [arr_get_oob _ _ (by simp; omega)]; rfl
  have hV : ∀ l, ¬ Vis (dInit n) l := fun l h => h (hm l)
  have hP : ∀ l, ¬ Pop (dInit n) l := fun l h => hV l h.1
  refine ⟨by simp [dInit], by simp [dInit], by simp [dInit], ?_, fun l => by rw [hm]; simp,
    fun l l' _ _ h => absurd h (hV l), fun l h => absurd h (hV l), fun l h => absurd h (hP l),
    fun l l' h => absurd h (hP l), fun l l' h => absurd h (hP l), fun l h => absurd h (hP l),
    fun l h => absurd h (hP l), fun l hl _ => ?_, fun l h => absurd h (hP l), fun x hx => by simp [dInit] at hx⟩
  · show (0 : UInt32).toNat = _
    simp only [hm]; simp
  · unfold rpD dInit; exact replicate_get _ _ _ hl

/-- The initial search state satisfies the bound of the work loop. -/
theorem dInit_dw (s : Solver) : DWInv s (dInit (2 * s.vars.toNat)) :=
  ⟨by simp [dInit], by simp [dInit], by simp [dInit]⟩

/-- The representatives computed from the final search state. -/
def repOf (d : SubstDR) : Array UInt32 := d.repr.mapIdx (fun l r => if r == INVALID_LIT then UInt32.ofNat l else r)

/-- The properties of the representatives `rep` of the literals below `n`. -/
structure DRes (s : Solver) (n : Nat) (rep : Lit → Lit) : Prop where
  lt : ∀ l : Lit, l.toNat < n → (rep l).toNat < n
  inact : ∀ l : Lit, l.toNat < n → s.isActive (IDX l) = false → rep l = l
  act : ∀ l : Lit, l.toNat < n → s.isActive (IDX l) = true → s.isActive (IDX (rep l)) = true
  reach1 : ∀ l : Lit, l.toNat < n → Reach s l (rep l)
  reach2 : ∀ l : Lit, l.toNat < n → Reach s (rep l) l
  idem : ∀ l : Lit, l.toNat < n → rep (rep l) = rep l
  dual : ∀ l : Lit, l.toNat < n → rep (NOT l) = NOT (rep l)
  le : ∀ l : Lit, l.toNat < n → rep l ≤ l

theorem idx_of_le_not {x y : Lit} (h1 : x ≤ NOT y) (h2 : y ≤ NOT x) : IDX x = IDX y := by
  have e1 := IDX_toNat x; have e2 := IDX_toNat y
  have e3 := IDX_toNat (NOT x); have e4 := IDX_toNat (NOT y)
  rw [IDX_NOT] at e3 e4
  have h1' := UInt32.le_iff_toNat_le.mp h1; have h2' := UInt32.le_iff_toNat_le.mp h2
  have n1 : (NOT x).toNat ≠ x.toNat := fun e => NOT_ne_self x (UInt32.toNat_inj.mp e)
  have n2 : (NOT y).toNat ≠ y.toNat := fun e => NOT_ne_self y (UInt32.toNat_inj.mp e)
  apply UInt32.toNat_inj.mp; omega

theorem pc_reach {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} {d : SubstDR} {pc : Lit → Nat} {P : Nat}
    (hg : DG Φ s n d pc P) {u v : Lit} (h : Reach s u v) (hu : Pop d u) : Pop d v ∧ pc v ≤ pc u := by
  induction h with
  | refl => exact ⟨hu, Nat.le_refl _⟩
  | step e _ ih =>
    obtain ⟨c1, c2⟩ := hg.clos _ hu _ e.2
    obtain ⟨d1, d2⟩ := ih c1
    exact ⟨d1, Nat.le_trans d2 c2⟩

theorem dr_res {Φ : (Nat → Bool) → Prop} {s : Solver} {n : Nat} {d : SubstDR} {pc : Lit → Nat} {P : Nat}
    (hG : GHyp s n) (hg : DG Φ s n d pc P) (hS : d.scc.toList = [])
    (hall : ∀ l : Lit, l.toNat < n → s.isActive (IDX l) = true → Vis d l) :
    DRes s n (fun l => (repOf d)[l.toNat]!) := by
  have hn := hG.small
  have hPop : ∀ l, Pop d l ↔ Vis d l := fun l => ⟨fun h => h.1, fun h => ⟨h, by rw [hS]; simp⟩⟩
  have hrep : ∀ l : Lit, l.toNat < n → (repOf d)[l.toNat]! = if rpD d l = INVALID_LIT then l else rpD d l := by
    intro l hl
    unfold repOf
    rw [getElem!_pos _ _ (by simp [hg.szp]; exact hl), Array.getElem_mapIdx]
    unfold rpD
    rw [← getElem!_pos d.repr l.toNat (by rw [hg.szp]; exact hl)]
    simp only [beq_iff_eq]
    split <;> simp
  have hact : ∀ l : Lit, l.toNat < n → s.isActive (IDX l) = true →
      (repOf d)[l.toNat]! = rpD d l ∧ Pop d l ∧ Pop d (rpD d l) := by
    intro l hl ha
    have hp : Pop d l := (hPop l).mpr (hall l hl ha)
    have hpr := (hg.pop l hp).2.2.2.1
    have hlt : (rpD d l).toNat < n := vis_lt hg.szm hpr.1
    rw [hrep l hl, ite_eq_right (invalid_ne_lt hn hlt)]
    exact ⟨rfl, hp, hpr⟩
  have hinact : ∀ l : Lit, l.toNat < n → s.isActive (IDX l) = false → (repOf d)[l.toNat]! = l := by
    intro l hl ha
    have hnp : ¬ Pop d l := fun h => by rw [hg.vact l h.1] at ha; simp at ha
    rw [hrep l hl, ite_eq_left (hg.npop l hl hnp)]
  have hrpR : ∀ l, Pop d l → rpD d (rpD d l) = rpD d l := by
    intro l hp
    obtain ⟨-, -, -, hpr, hpc⟩ := hg.pop l hp
    exact (hg.cls _ _ hpr hp).mp hpc
  refine ⟨fun l hl => ?_, hinact, fun l hl ha => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_,
    fun l hl => ?_⟩
  · cases ha : s.isActive (IDX l)
    · rw [hinact l hl ha]; exact hl
    · obtain ⟨e, -, hpr⟩ := hact l hl ha; rw [e]; exact vis_lt hg.szm hpr.1
  · obtain ⟨e, -, hpr⟩ := hact l hl ha; rw [e]; exact hg.vact _ hpr.1
  · cases ha : s.isActive (IDX l)
    · rw [hinact l hl ha]; exact .refl _
    · obtain ⟨e, hp, -⟩ := hact l hl ha; rw [e]; exact (hg.pop l hp).2.1
  · cases ha : s.isActive (IDX l)
    · rw [hinact l hl ha]; exact .refl _
    · obtain ⟨e, hp, -⟩ := hact l hl ha; rw [e]; exact (hg.pop l hp).2.2.1
  · cases ha : s.isActive (IDX l)
    · simp only [hinact l hl ha]
    · obtain ⟨e, hp, hpr⟩ := hact l hl ha
      have hlt : (rpD d l).toNat < n := vis_lt hg.szm hpr.1
      simp only [e]
      rw [(hact _ hlt (hg.vact _ hpr.1)).1, hrpR l hp]
  · have hNl : (NOT l).toNat < n := not_lt_even hG.even hl
    cases ha : s.isActive (IDX l)
    · rw [hinact l hl ha, hinact _ hNl (by rw [IDX_NOT]; exact ha)]
    · have haN : s.isActive (IDX (NOT l)) = true := by rw [IDX_NOT]; exact ha
      obtain ⟨e, hp, hpm⟩ := hact l hl ha
      obtain ⟨eN, hpN, -⟩ := hact _ hNl haN
      rw [e, eN]
      generalize hm : rpD d l = m at hpm
      have hmlt : m.toNat < n := vis_lt hg.szm hpm.1
      have hNm : (NOT m).toNat < n := not_lt_even hG.even hmlt
      have hma : s.isActive (IDX m) = true := hg.vact _ hpm.1
      have hpNm : Pop d (NOT m) := (hPop _).mpr (hall _ hNm (by rw [IDX_NOT]; exact hma))
      have r1 := (hg.pop l hp).2.1; have r2 := (hg.pop l hp).2.2.1
      rw [hm] at r1 r2
      have c1 := r1.contra hG.sym; have c2 := r2.contra hG.sym
      have p1 := (pc_reach hg c1 hpNm).2; have p2 := (pc_reach hg c2 hpN).2
      have hcl : rpD d (NOT l) = rpD d (NOT m) := (hg.cls _ _ hpN hpNm).mp (by omega)
      rw [hcl]
      -- the representative of `NOT m` is `NOT m`
      generalize hm2 : rpD d (NOT m) = m2
      obtain ⟨-, q1, q2, hpm2, hpc2⟩ := hg.pop _ hpNm
      rw [hm2] at q1 q2 hpm2 hpc2
      have hle1 : m2 ≤ NOT m := by rw [← hm2]; exact hg.min _ _ hpNm hpNm rfl
      have hm2lt : m2.toNat < n := vis_lt hg.szm hpm2.1
      have hpNm2 : Pop d (NOT m2) := (hPop _).mpr (hall _ (not_lt_even hG.even hm2lt)
        (by rw [IDX_NOT]; exact hg.vact _ hpm2.1))
      have d1 := q1.contra hG.sym; have d2 := q2.contra hG.sym
      rw [NOT_NOT] at d1 d2
      have hpcm : pc m = pc l := by rw [← hm]; exact (hg.pop l hp).2.2.2.2
      have p3 := (pc_reach hg d1 hpNm2).2; have p4 := (pc_reach hg d2 hpm).2
      have hrm : rpD d m = m := by rw [← hm]; exact hrpR l hp
      have hle2 : m ≤ NOT m2 := by rw [← hrm]; exact hg.min _ _ hpm hpNm2 (by omega)
      have hidx := idx_of_le_not hle1 hle2
      rcases (IDX_eq_iff m2 m).mp (hidx.symm ▸ rfl) with h | h
      · exfalso
        apply hg.compl m hpm hpNm
        rw [hrm, hm2, h]
      · exact h
  · cases ha : s.isActive (IDX l)
    · rw [hinact l hl ha]; exact UInt32.le_refl _
    · obtain ⟨e, hp, -⟩ := hact l hl ha
      rw [e]; exact hg.min l l hp hp rfl

end Solver
end LeanKissat
