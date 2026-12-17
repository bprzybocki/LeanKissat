import LeanKissat.Proofs.VivifyDeduce

/-!
# The assumptions of `vivify_clause`

The assumption loop of `vivify_clause` keeps the vivification invariant `VB`: the decisions on the
levels it reuses or creates are negations of sorted literals (`AI.vt`) and the sorted literals it
has passed are false (`AI.fal`). It ends with a conflict, an implied sorted literal, or all sorted
literals false (`VAOut`).
-/

namespace LeanKissat
namespace Solver
open Arena Std.Do

/-! ### Small loops -/

theorem mem_range_toList {p n c : Nat} {pref suff : List Nat} (h : [p:n].toList = pref ++ c :: suff) :
    p ≤ c ∧ c < n := by
  have hm : c ∈ [p:n].toList := by rw [h]; simp
  simp [Std.Legacy.Range.toList, List.mem_range'] at hm
  omega

set_option linter.deprecated.syntax false in
theorem impliedFrom_spec (s : Solver) (p : Nat) :
    s.vivifyImpliedFrom p = INVALID_LIT ∨
    ∃ i, i < s.asg.trail.size ∧ s.vivifyImpliedFrom p = s.asg.trail.get! i ∧
      vPos (s.mark (s.asg.trail.get! i)) = true := by
  generalize h : s.vivifyImpliedFrom p = r
  apply Id.of_wp_run_eq h
  mvcgen invariants
  · ⇓⟨_, st⟩ => ⌜∀ r, st.1 = some r → ∃ i, i < s.asg.trail.size ∧ r = s.asg.trail.get! i ∧
      vPos (s.mark (s.asg.trail.get! i)) = true⌝
  case vc1 =>
    intro r hr'; simp at hr'; subst hr'
    exact ⟨_, (mem_range_toList (by assumption)).2, rfl, by assumption⟩
  case vc2 => intro r hr'; simp at hr'
  case vc3 => intro r hr'; simp at hr'
  case vc4 =>
    rename_i a hx h'
    exact Or.inr (h' a hx)
  case vc5 => exact Or.inl trivial

/-! ### The database up to the order of literals -/

/-- The clause database of `t` is that of `s` up to the order of literals in large clauses. -/
structure DBS (s t : Solver) : Prop where
  live : ∀ r, t.LiveRef r ↔ s.LiveRef r
  perm : ∀ r, s.LiveRef r → (t.clauseL r).Perm (s.clauseL r)
  word0 : ∀ r, s.LiveRef r → t.arena.word0 r = s.arena.word0 r
  bins : ∀ a b, t.BinWatched a b ↔ s.BinWatched a b
  refs : t.refsL = s.refsL

theorem DBS.refl (s : Solver) : DBS s s :=
  ⟨fun _ => Iff.rfl, fun _ _ => List.Perm.refl _, fun _ _ => rfl, fun _ _ => Iff.rfl, rfl⟩

theorem DBS.trans {a b c : Solver} (h1 : DBS a b) (h2 : DBS b c) : DBS a c :=
  ⟨fun r => (h2.live r).trans (h1.live r), fun r hr => (h2.perm r ((h1.live r).mpr hr)).trans (h1.perm r hr),
   fun r hr => (h2.word0 r ((h1.live r).mpr hr)).trans (h1.word0 r hr),
   fun x y => (h2.bins x y).trans (h1.bins x y), h2.refs.trans h1.refs⟩

theorem DBS.of_eq {s t : Solver} (ha : t.arena = s.arena) (hw : t.watches = s.watches) : DBS s t := by
  have eL : ∀ r, t.LiveRef r ↔ s.LiveRef r := by intro r; unfold LiveRef refsL; rw [ha]
  refine ⟨eL, fun r _ => by unfold clauseL; rw [ha], fun r _ => by rw [ha], fun x y => ?_,
    by unfold refsL; rw [ha]⟩
  unfold BinWatched entries watchesOf; rw [hw]

theorem DBS.of_dbrel {s t : Solver} (h : DBRel s t) : DBS s t :=
  ⟨h.live, h.perm, h.word0, h.bins, h.refs⟩

theorem DBS.redundant {s t : Solver} (h : DBS s t) {r : Ref} (hr : s.LiveRef r) :
    t.arena.redundant r = s.arena.redundant r := by
  unfold Arena.redundant Arena.flag; rw [h.word0 r hr]

theorem DBS.inDB {s t : Solver} (h : DBS s t) {r : Ref} (hr : s.LiveRef r) : t.InDB (t.clauseL r) :=
  Or.inl ⟨r, (h.live r).mpr hr, rfl⟩

/-! ### The relation to the state before the assumptions -/

/-- The fields kept by the assumptions of `vivify_clause` relative to the state `s` before them. -/
structure VR (s t : Solver) : Prop where
  marks : t.marks = s.marks
  clause : t.clause = s.clause
  analyzed : t.analyzed = s.analyzed
  outOfResources : t.outOfResources = s.outOfResources
  flg : Flg t = Flg s
  clean : ∀ v b, AnaBit b → t.abit v b = false
  db : DBS s t
  rootF : ∀ l, s.IsFalse l → s.lvl l = 0 → t.IsFalse l ∧ t.lvl l = 0
  rootT : ∀ l, t.IsTrue l → t.lvl l = 0 → s.IsTrue l ∧ s.lvl l = 0

theorem VR.refl (s : Solver) (hc : ∀ v b, AnaBit b → s.abit v b = false) : VR s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, hc, DBS.refl s, fun _ a b => ⟨a, b⟩, fun _ a b => ⟨a, b⟩⟩

theorem VR.congr {s t u : Solver} (h : VR s t) (ha : u.asg = t.asg) (har : u.arena = t.arena)
    (hw : u.watches = t.watches) (hm : u.marks = t.marks) (hc : u.clause = t.clause)
    (han : u.analyzed = t.analyzed) (hn : u.outOfResources = t.outOfResources) (hf : Flg u = Flg t) : VR s u := by
  have eT : u.IsTrue = t.IsTrue := by funext l; simp [IsTrue, ha]
  have eF : u.IsFalse = t.IsFalse := by funext l; simp [IsFalse, ha]
  have eL : u.lvl = t.lvl := by funext l; simp [lvl, ha]
  refine ⟨hm.trans h.marks, hc.trans h.clause, han.trans h.analyzed, hn.trans h.outOfResources, hf.trans h.flg,
    fun v b hb => by unfold abit abits; rw [ha]; exact h.clean v b hb, h.db.trans (DBS.of_eq har hw),
    fun l a b => by rw [eF, eL]; exact h.rootF l a b, fun l a b => by rw [eT] at a; rw [eL] at b; exact h.rootT l a b⟩

theorem VR.stats {s t : Solver} (h : VR s t) (x : Counters) : VR s { t with stats := x } :=
  h.congr rfl rfl rfl rfl rfl rfl rfl rfl

theorem VR.backtrack {s t : Solver} (h : VR s t) (hc : t.Core) {L : UInt32}
    (hcu : (t.backtrackWithoutUpdatingPhases L).Core)
    (hB : BR t (t.backtrackWithoutUpdatingPhases L) L) : VR s (t.backtrackWithoutUpdatingPhases L) := by
  have ba := backtrack_anaSide t L
  have bx := backtrack_auxSide t L
  generalize t.backtrackWithoutUpdatingPhases L = u at hB ba bx hcu ⊢
  simp only [anaSide, auxSide, Prod.mk.injEq] at ba bx
  have eL : u.lvl = t.lvl := by funext l; simp [lvl, hB.aLevel]
  refine ⟨hB.marks.trans h.marks, ba.1.trans h.clause, ba.2.1.trans h.analyzed, ?_, ?_,
    fun v b hb => by unfold abit abits; rw [hB.bits]; exact h.clean v b hb, h.db.trans (DBS.of_eq hB.arena hB.watches),
    fun l a b => ?_, fun l a b => ?_⟩
  · have := ba.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [this]; exact h.outOfResources
  · exact (flg_of_anaSide (by simp only [anaSide, Prod.mk.injEq]; exact ba)).trans h.flg
  · obtain ⟨a1, a2⟩ := h.rootF l a b
    have hk := hB.keep (NOT l) (not_true_of_false hc a1) (by rw [hc.lvlVar, a2]; exact Nat.zero_le _)
    exact ⟨false_of_not_true hcu hk, by rw [eL]; exact a2⟩
  · rw [eL] at b; exact h.rootT l (hB.trueTo l a) b

theorem VR.assume {s t u : Solver} (h : VR s t) (hc : t.Core) (hcu : u.Core) {lit : Lit} (hA : AR t u lit) :
    VR s u := by
  refine ⟨hA.marks.trans h.marks, hA.clause.trans h.clause, hA.analyzed.trans h.analyzed,
    hA.outOfResources.trans h.outOfResources, hA.flg.trans h.flg, clean_of_bits hA.bits h.clean,
    h.db.trans (DBS.of_eq hA.arena hA.watches), fun l a b => ?_, fun l a b => ?_⟩
  · obtain ⟨a1, a2⟩ := h.rootF l a b
    have ht := not_true_of_false hc a1
    have hu : u.IsTrue (NOT l) := (hA.isTrue _).mpr (Or.inr ht)
    refine ⟨false_of_not_true hcu hu, ?_⟩
    rw [← hcu.lvlVar, hA.lvlOld _ ht, hc.lvlVar, a2]
  · rcases (hA.isTrue l).mp a with e | ht
    · subst e; rw [hA.lvlLit] at b; omega
    · rw [hA.lvlOld l ht] at b; exact h.rootT l ht b

theorem VR.propagate {s t u : Solver} {cand : Ref} {c : Option CRef} (h : VR s t) (hc : t.Core) (hcu : u.Core)
    (hP : PR t u cand c) (hl : t.level ≠ 0) : VR s u := by
  refine ⟨hP.marks.trans h.marks, hP.clause.trans h.clause, hP.analyzed.trans h.analyzed,
    hP.outOfResources.trans h.outOfResources, hP.flg.trans h.flg, clean_of_bits hP.bits h.clean,
    h.db.trans (DBS.of_dbrel hP.db), fun l a b => ?_, fun l a b => ?_⟩
  · obtain ⟨a1, a2⟩ := h.rootF l a b
    have ht := not_true_of_false hc a1
    obtain ⟨p1, p2⟩ := hP.db.persist _ ht
    refine ⟨false_of_not_true hcu p1, ?_⟩
    rw [← hcu.lvlVar, p2, hc.lvlVar, a2]
  · by_cases ht : t.IsTrue l
    · rw [(hP.db.persist l ht).2] at b; exact h.rootT l ht b
    · have := hP.newL l a ht
      have : t.level.toNat ≠ 0 := fun e => hl (UInt32.toNat_inj.mp (by simpa using e))
      omega

/-! ### The candidate is no reason -/

/-- The candidate is the reason of no literal. -/
def NRc (cand : Ref) (t : Solver) : Prop :=
  ∀ l, t.IsTrue l → 0 < t.lvl l → t.binOf l = false → t.reasonOf l ≠ cand

theorem NRc.backtrack {cand : Ref} {t : Solver} (h : NRc cand t) {L : UInt32}
    (hB : BR t (t.backtrackWithoutUpdatingPhases L) L) : NRc cand (t.backtrackWithoutUpdatingPhases L) := by
  have eL : (t.backtrackWithoutUpdatingPhases L).lvl = t.lvl := by funext x; simp [lvl, hB.aLevel]
  have eB : (t.backtrackWithoutUpdatingPhases L).binOf = t.binOf := by
    funext x; simp [binOf, isBinaryReason, abit, abits, hB.bits]
  have eR : (t.backtrackWithoutUpdatingPhases L).reasonOf = t.reasonOf := by
    funext x; simp [reasonOf, reasonIdx, hB.aReason]
  intro l hl h0 hb
  rw [eL] at h0; rw [eB] at hb; rw [eR]
  exact h l (hB.trueTo l hl) h0 hb

theorem NRc.stats {cand : Ref} {t : Solver} (h : NRc cand t) (x : Counters) : NRc cand { t with stats := x } := h

theorem NRc.assume {Φ : (Nat → Bool) → Prop} {cand : Ref} {t : Solver} (h : NRc cand t) (hs : SInv Φ t)
    (hcand : cand ∈ t.refsL) {lit : Lit} (hv : t.ValidLit lit) (hun : ¬ t.IsTrue lit ∧ ¬ t.IsFalse lit)
    (hA : AR t (t.internalAssume lit) lit) : NRc cand (t.internalAssume lit) := by
  have hsmall := hs.level_small
  have hk0 : t.level + 1 ≠ 0 := by
    intro e; have := congrArg UInt32.toNat e; rw [UInt32.toNat_add] at this; simp at this; omega
  have e := internalAssume_eq t lit hk0
  have hrs : ({ t with level := t.level + 1 } : Solver).pushFrame lit |>.ReasonSizes := hs.rsizes
  have hv' : (({ t with level := t.level + 1 } : Solver).pushFrame lit).ValidLit lit := hv
  intro l hl h0 hb
  rcases (hA.isTrue l).mp hl with rfl | ht
  · rw [e, assign_reasonOf_self hrs hv' hk0]
    exact Ne.symm (ref_ne_decision hs hcand)
  · have hidx : IDX l ≠ IDX lit := by
      intro ei
      rcases (IDX_eq_iff l lit).mp ei with e' | e'
      · subst e'; exact hun.1 ht
      · subst e'; exact hun.2 (false_of_not_true hs.core ht)
    rw [hA.lvlOld l ht] at h0
    rw [e] at hb ⊢
    rw [assign_binOf_ne l hidx] at hb; rw [assign_reasonOf_ne l hidx]
    exact h l ht h0 hb

theorem NRc.propagate {cand : Ref} {t u : Solver} {c : Option CRef} (h : NRc cand t) (hP : PR t u cand c) :
    NRc cand u := by
  intro l hl h0 hb
  by_cases ht : t.IsTrue l
  · obtain ⟨o1, o2⟩ := hP.oldR l ht
    rw [(hP.db.persist l ht).2] at h0; rw [o1] at hb; rw [o2]
    exact h l ht h0 hb
  · exact hP.newNR l hl ht hb

/-! ### The assumption loop -/

theorem vZero' : ∀ v : UInt8, vPos v = false → vNeg v = false → v = 0 := by decide

/-- The invariant of the assumption loop at position `i` (the C variable `level`): the state is
  propagated, the decisions of the first `i` levels are negations of sorted literals, and the
  first `i` sorted literals are false on these levels. -/
structure AI (Φ : (Nat → Bool) → Prop) (s0 s : Solver) (L : List Lit) (i : Nat) (t : Solver) : Prop where
  vb : VB Φ s0 t
  prop : t.propagate = t.trailL.length
  rel : VR s t
  vt : ∀ j, 1 ≤ j → j ≤ i → j ≤ t.level.toNat → NOT (t.frameDecision.get! j) ∈ L
  fal : ∀ l ∈ L.take i, t.IsFalse l ∧ t.lvl l ≤ i
  /-- The level of a processed literal is at most its position plus one (asserted in C). -/
  pos : ∀ k (hk : k < L.length), k < i → t.lvl L[k] ≤ k + 1

/-- With the positions bounded, the literals other than the last are below the number of literals. -/
theorem dropLast_lvl {L : List Lit} {f : Lit → Nat} {i : Nat}
    (h : ∀ k (hk : k < L.length), k < i → f L[k] ≤ k + 1) (hi : L.length ≤ i + 1) :
    ∀ l ∈ L.dropLast, f l < L.length := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
  rw [List.length_dropLast] at hk
  rw [List.getElem_dropLast]
  have := h k (by omega) (by omega)
  omega

/-- The outcome of the assumption loop: the decisions of the first `V` levels are negations of
  sorted literals, and there is a conflict, an implied sorted literal, or all sorted literals are
  false. -/
def VAOut (Φ : (Nat → Bool) → Prop) (s0 s : Solver) (cand : Ref) (L : List Lit) (A : VivifyAssume) : Prop :=
  VB Φ s0 A.s ∧ VR s A.s ∧ NRc cand A.s ∧
  (A.implied = INVALID_LIT → A.s.level.toNat = L.length → ∀ l ∈ L.dropLast, A.s.lvl l < L.length) ∧
  ∃ V, V ≤ A.s.level.toNat ∧
    (∀ j, 1 ≤ j → j ≤ V → NOT (A.s.frameDecision.get! j) ∈ L) ∧
  ((∃ c, A.conflict = some c ∧ A.implied = INVALID_LIT ∧ ConflictOK A.s A.s c ∧ c ≠ .large cand ∧
      V = A.s.level.toNat ∧ A.s.level ≠ 0) ∨
   (A.conflict = none ∧ A.implied ≠ INVALID_LIT ∧ (∃ l ∈ L, A.s.IsTrue l) ∧ V = A.s.level.toNat ∧
      A.s.propagate = A.s.trailL.length) ∨
   (A.conflict = none ∧ A.implied = INVALID_LIT ∧ (∀ l ∈ L, A.s.IsFalse l ∧ A.s.lvl l ≤ V) ∧
      V = min L.length A.s.level.toNat ∧ A.s.propagate = A.s.trailL.length))

/-- The level and the one-watch property after the assumption loop: without an implied literal the
  level is at most the number of sorted literals, and a live clause other than the candidate with
  the one-watch property before the loop keeps it (below the current level with a conflict). -/
def VAX (s : Solver) (cand : Ref) (L : List Lit) (A : VivifyAssume) : Prop :=
  (A.implied = INVALID_LIT → A.s.level.toNat ≤ L.length) ∧
  (∀ r, s.LiveRef r → r ≠ cand → s.OW r → (A.conflict = none → A.s.OW r) ∧ A.s.OWB r A.s.level.toNat)

section AISteps
variable {Φ : (Nat → Bool) → Prop} {s0 s : Solver} {L : List Lit} {i : Nat} {t : Solver}

theorem AI.stats (h : AI Φ s0 s L i t) (x : Counters) : AI Φ s0 s L i { t with stats := x } :=
  ⟨h.vb.of_sfr (by sf_rfl), h.prop, h.rel.stats x, h.vt, h.fal, h.pos⟩

theorem take_succ_mem {L : List Lit} {i : Nat} (hi : i < L.length) {l : Lit} (h : l ∈ L.take (i + 1)) :
    l ∈ L.take i ∨ l = L[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi] at h
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · simp at h; exact Or.inr h

/-- A reused decision. -/
theorem AI.reuse (h : AI Φ s0 s L i t) (hi : i < L.length) (hlt : i < t.level.toNat)
    (hfd : t.frameDecision.get! (i + 1) = NOT L[i]) : AI Φ s0 s L (i + 1) t := by
  have hc := h.vb.inv.core
  refine ⟨h.vb, h.prop, h.rel, fun j hj1 hj2 hj3 => ?_, fun l hl => ?_, fun k hk hki => ?_⟩
  · rcases Nat.lt_or_ge j (i + 1) with hj | hj
    · exact h.vt j hj1 (by omega) hj3
    · have : j = i + 1 := by omega
      subst this; rw [hfd, NOT_NOT]; exact List.getElem_mem _
  · rcases take_succ_mem hi hl with hl | e
    · obtain ⟨a, b⟩ := h.fal l hl; exact ⟨a, by omega⟩
    · subst e
      obtain ⟨a1, a2⟩ := h.vb.fd (i + 1) (by omega) (by omega)
      rw [hfd] at a1 a2
      exact ⟨false_of_not_true hc a1, by rw [← hc.lvlVar, a2]; exact Nat.le_refl _⟩
  · rcases Nat.lt_or_ge k i with hk' | hk'
    · exact h.pos k hk hk'
    · have : k = i := by omega
      subst this
      obtain ⟨_, a2⟩ := h.vb.fd (k + 1) (by omega) (by omega)
      rw [hfd] at a2
      rw [← hc.lvlVar, a2]; exact Nat.le_refl _

/-- Backtracking to the reused levels. -/
theorem AI.prep (h : AI Φ s0 s L i t) (lv : UInt32) (hlv : lv.toNat = i) :
    AI Φ s0 s L i (if _h : lv < t.level then t.backtrackWithoutUpdatingPhases (lv + 1 - 1) else t) ∧
    (if _h : lv < t.level then t.backtrackWithoutUpdatingPhases (lv + 1 - 1) else t).level.toNat ≤ i := by
  have hc := h.vb.inv.core
  split
  · rename_i hlt
    rw [show lv + 1 - 1 = lv by simp]
    have hlt' : i < t.level.toNat := by rw [← hlv]; exact UInt32.lt_iff_toNat_lt.mp hlt
    obtain ⟨hV, hB⟩ := h.vb.backtrack (L := lv) (by omega) (fun _ => h.prop)
    have eL : (t.backtrackWithoutUpdatingPhases lv).lvl = t.lvl := by funext x; simp [lvl, hB.aLevel]
    refine ⟨⟨hV, hB.prop, h.rel.backtrack hc hV.inv.core hB, fun j hj1 hj2 hj3 => ?_, fun l hl => ?_,
      fun k hk hki => by rw [eL]; exact h.pos k hk hki⟩, ?_⟩
    · rw [hB.fd j (by omega)]; exact h.vt j hj1 hj2 (by omega)
    · obtain ⟨a1, a2⟩ := h.fal l hl
      have hk := hB.keep (NOT l) (not_true_of_false hc a1) (by rw [hc.lvlVar]; omega)
      exact ⟨false_of_not_true hV.inv.core hk, by rw [eL]; exact a2⟩
    · rw [hB.level]; omega
  · rename_i hlt
    refine ⟨h, ?_⟩
    have : ¬ i < t.level.toNat := fun e => hlt (by rw [UInt32.lt_iff_toNat_lt, hlv]; exact e)
    omega

theorem NRc.prep {Φ : (Nat → Bool) → Prop} {s0 s : Solver} {L : List Lit} {i : Nat} {t : Solver} {cand : Ref}
    (hI : AI Φ s0 s L i t) (h : NRc cand t) (lv : UInt32) (hlv : lv.toNat = i) :
    NRc cand (if _h : lv < t.level then t.backtrackWithoutUpdatingPhases (lv + 1 - 1) else t) := by
  split
  · rename_i hlt
    rw [show lv + 1 - 1 = lv by simp]
    have hlt' : i < t.level.toNat := by rw [← hlv]; exact UInt32.lt_iff_toNat_lt.mp hlt
    exact h.backtrack (hI.vb.backtrack (L := lv) (by omega) (fun _ => hI.prop)).2
  · exact h

theorem AI.prep_ow (h : AI Φ s0 s L i t) (lv : UInt32) (hlv : lv.toNat = i) {r : Ref} (hw : t.OW r) :
    (if _h : lv < t.level then t.backtrackWithoutUpdatingPhases (lv + 1 - 1) else t).OW r := by
  split
  · rename_i hlt
    rw [show lv + 1 - 1 = lv by simp]
    have hlt' : i < t.level.toNat := by rw [← hlv]; exact UInt32.lt_iff_toNat_lt.mp hlt
    obtain ⟨hV, hB⟩ := h.vb.backtrack (L := lv) (by omega) (fun _ => h.prop)
    exact hw.backtrack hB h.vb.inv.core hV.inv.core hV.inv.levelOK
  · exact hw

/-- A sorted literal already false. -/
theorem AI.skip (h : AI Φ s0 s L i t) (hle : t.level.toNat ≤ i) (hi : i < L.length) (hf : t.IsFalse L[i]) :
    AI Φ s0 s L (i + 1) t := by
  refine ⟨h.vb, h.prop, h.rel, fun j hj1 hj2 hj3 => h.vt j hj1 (by omega) hj3, fun l hl => ?_, fun k hk hki => ?_⟩
  · rcases take_succ_mem hi hl with hl | e
    · obtain ⟨a, b⟩ := h.fal l hl; exact ⟨a, by omega⟩
    · subst e
      have := h.vb.inv.levelOK.trueLe _ (not_true_of_false h.vb.inv.core hf)
      rw [h.vb.inv.core.lvlVar] at this
      exact ⟨hf, by omega⟩
  · rcases Nat.lt_or_ge k i with hk' | hk'
    · exact h.pos k hk hk'
    · have : k = i := by omega
      subst this
      have := h.vb.inv.levelOK.trueLe _ (not_true_of_false h.vb.inv.core hf)
      rw [h.vb.inv.core.lvlVar] at this
      omega

/-- A sorted literal of the candidate is valid and active. -/
theorem VR.cand_lit {Φ : (Nat → Bool) → Prop} {s0 s t : Solver} (hV : VB Φ s0 t) (h : VR s t) {cand : Ref}
    (hlive : s.LiveRef cand) {l : Lit} (hl : l ∈ s.clauseL cand) :
    t.ValidLit l ∧ nvF t.flags t.asg (IDX l).toNat = false := by
  have hlv := (h.db.live cand).mpr hlive
  have hm : l ∈ t.clauseL cand := (h.db.perm cand hlive).mem_iff.mpr hl
  have hv := (hV.inv.ws.live cand hlv).2.2.2.2.2.2 l hm
  exact ⟨hv, hV.act.db _ (h.db.inDB hlive) l hm hv⟩

/-- An assumption and its propagation. -/
theorem AI.assumeProp (h : AI Φ s0 s L i t) (hle : t.level.toNat ≤ i) {cand : Ref}
    (hlive : s.LiveRef cand) (hsub : ∀ l ∈ L, l ∈ s.clauseL cand) (hi : i < L.length)
    (hun : ¬ t.IsTrue L[i] ∧ ¬ t.IsFalse L[i]) (hnr : NRc cand t) :
    VB Φ s0 ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1 ∧
    VR s ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1 ∧
    PR (t.internalAssume (NOT L[i]))
      ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1 cand
      ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).2 ∧
    ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1.level.toNat =
      t.level.toNat + 1 ∧
    (∀ j, 1 ≤ j → j ≤ ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1.level.toNat →
      NOT (((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1.frameDecision.get! j) ∈ L) ∧
    (∀ l ∈ L.take (i + 1),
      ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1.IsFalse l ∧
      ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1.lvl l ≤ i + 1) ∧
    (∀ k (hk : k < L.length), k < i + 1 →
      ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1.lvl L[k] ≤ k + 1) ∧
    NRc cand ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1 := by
  have hc := h.vb.inv.core
  have hsmall := h.vb.inv.level_small
  obtain ⟨hv, hn⟩ := h.rel.cand_lit h.vb hlive (hsub _ (List.getElem_mem hi))
  have hun' : ¬ t.IsTrue (NOT L[i]) ∧ ¬ t.IsFalse (NOT L[i]) :=
    ⟨fun e => hun.2 (false_of_not_true hc e), fun e => hun.1 (by
      have := not_true_of_false hc e; rwa [NOT_NOT] at this)⟩
  obtain ⟨hV3, hA⟩ := h.vb.assume h.prop (validLit_not hv) hun' (by rw [IDX_NOT]; exact hn)
  have hl3 : (t.internalAssume (NOT L[i])).level.toNat = t.level.toNat + 1 := by
    rw [hA.level, UInt32.toNat_add]; simp; omega
  have hl30 : (t.internalAssume (NOT L[i])).level ≠ 0 := by
    intro e; rw [e] at hl3; simp at hl3
  obtain ⟨hV4, hP⟩ := hV3.propagate cand hl30
  have hR3 := h.rel.assume hc hV3.inv.core hA
  have hcand : cand ∈ t.refsL := by rw [h.rel.db.refs]; exact hlive.1
  -- the level of an assigned literal persists
  have hlvP : ∀ l, t.IsFalse l →
      ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1.IsFalse l ∧
      ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1.lvl l = t.lvl l := by
    intro l a1
    have hc4 := hV4.inv.core
    have ht := not_true_of_false hc a1
    have ht3 : (t.internalAssume (NOT L[i])).IsTrue (NOT l) := (hA.isTrue _).mpr (Or.inr ht)
    obtain ⟨p1, p2⟩ := hP.db.persist _ ht3
    exact ⟨false_of_not_true hc4 p1, by rw [← hc4.lvlVar, p2, hA.lvlOld _ ht, hc.lvlVar]⟩
  refine ⟨hV4, hR3.propagate hV3.inv.core hV4.inv.core hP hl30, hP, by rw [hP.level, hl3],
    fun j hj1 hj2 => ?_, fun l hl => ?_, fun k hk hki => ?_,
    (hnr.assume h.vb.inv hcand (validLit_not hv) hun' hA).propagate hP⟩
  · rw [hP.level, hl3] at hj2
    rw [hP.frameDecision]
    rcases Nat.lt_or_ge j (t.level.toNat + 1) with hj | hj
    · rw [hA.fdOld j (by omega)]; exact h.vt j hj1 (by omega) (by omega)
    · have : j = t.level.toNat + 1 := by omega
      subst this; rw [hA.fdNew, NOT_NOT]; exact List.getElem_mem _
  · have hc4 := hV4.inv.core
    rcases take_succ_mem hi hl with hl | e
    · obtain ⟨a1, a2⟩ := h.fal l hl
      have ht := not_true_of_false hc a1
      have ht3 : (t.internalAssume (NOT L[i])).IsTrue (NOT l) := (hA.isTrue _).mpr (Or.inr ht)
      obtain ⟨p1, p2⟩ := hP.db.persist _ ht3
      refine ⟨false_of_not_true hc4 p1, ?_⟩
      rw [← hc4.lvlVar, p2, hA.lvlOld _ ht, hc.lvlVar]; omega
    · subst e
      have ht3 : (t.internalAssume (NOT L[i])).IsTrue (NOT L[i]) := (hA.isTrue _).mpr (Or.inl rfl)
      obtain ⟨p1, p2⟩ := hP.db.persist _ ht3
      refine ⟨false_of_not_true hc4 p1, ?_⟩
      rw [← hc4.lvlVar, p2, hA.lvlLit]; omega
  · rcases Nat.lt_or_ge k i with hk' | hk'
    · have a1 := (h.fal L[k] (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩)).1
      rw [(hlvP _ a1).2]; exact h.pos k hk hk'
    · have : k = i := by omega
      subst this
      have hc4 := hV4.inv.core
      have ht3 : (t.internalAssume (NOT L[k])).IsTrue (NOT L[k]) := (hA.isTrue _).mpr (Or.inl rfl)
      obtain ⟨_, p2⟩ := hP.db.persist _ ht3
      rw [← hc4.lvlVar, p2, hA.lvlLit]; omega

/-- An assumption and its propagation keep the one-watch property of a live clause other than the
  candidate (below the new level with a conflict). -/
theorem AI.assumeProp_ow (h : AI Φ s0 s L i t) {cand : Ref}
    (hlive : s.LiveRef cand) (hsub : ∀ l ∈ L, l ∈ s.clauseL cand) (hi : i < L.length)
    (hun : ¬ t.IsTrue L[i] ∧ ¬ t.IsFalse L[i]) {r : Ref} (hr : s.LiveRef r) (hne : r ≠ cand)
    (hw : t.OW r) :
    ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1.OWB r (t.level.toNat + 1) ∧
    (((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).2 = none →
      ((t.internalAssume (NOT L[i])).probingPropagateG (some cand) true).1.OW r) := by
  have hc := h.vb.inv.core
  have hsmall := h.vb.inv.level_small
  obtain ⟨hv, hn⟩ := h.rel.cand_lit h.vb hlive (hsub _ (List.getElem_mem hi))
  have hun' : ¬ t.IsTrue (NOT L[i]) ∧ ¬ t.IsFalse (NOT L[i]) :=
    ⟨fun e => hun.2 (false_of_not_true hc e), fun e => hun.1 (by
      have := not_true_of_false hc e; rwa [NOT_NOT] at this)⟩
  obtain ⟨hV3, hA⟩ := h.vb.assume h.prop (validLit_not hv) hun' (by rw [IDX_NOT]; exact hn)
  have hl3 : (t.internalAssume (NOT L[i])).level.toNat = t.level.toNat + 1 := by
    rw [hA.level, UInt32.toNat_add]; simp; omega
  have hl30 : (t.internalAssume (NOT L[i])).level ≠ 0 := by
    intro e; rw [e] at hl3; simp at hl3
  obtain ⟨hV4, hP⟩ := hV3.propagate cand hl30
  have hr3 : (t.internalAssume (NOT L[i])).LiveRef r := by
    have := (h.rel.db.live r).mpr hr
    unfold LiveRef refsL at this ⊢; rw [hA.arena]; exact this
  exact assume_prop_ow h.vb hV3 hA hV4 hP hr3 hne hw

end AISteps

theorem assumeLoop_spec {Φ : (Nat → Bool) → Prop} {s0 s : Solver} {cand : Ref} {sorted : Array Lit}
    (hlive : s.LiveRef cand) (hsub : ∀ l ∈ sorted.toList, l ∈ s.clauseL cand)
    (hmk : ∀ x, vPos (s.mark x) = true → x ∈ sorted.toList) (hsz : sorted.size < 2 ^ 32) :
    ∀ (i : Nat) (lv : UInt32) (t : Solver), lv.toNat = i → i ≤ sorted.size → AI Φ s0 s sorted.toList i t →
    NRc cand t → (t.level.toNat ≤ i ∨ ∃ l ∈ sorted.toList, ¬ t.IsFalse l) →
    (∀ r, s.LiveRef r → r ≠ cand → s.OW r → t.OW r) →
    VAOut Φ s0 s cand sorted.toList (vivifyAssumeLoopG cand sorted i lv t) ∧
    VAX s cand sorted.toList (vivifyAssumeLoopG cand sorted i lv t) := by
  intro i lv t
  fun_induction vivifyAssumeLoopG cand sorted i lv t with
  | case1 i lv t h lit old lv' reuse hr t1 t2 ih =>
    intro hlv _ hI hnr hlev hW
    have hlv' : lv'.toNat = i + 1 := by
      show (lv + 1).toNat = i + 1; rw [UInt32.toNat_add]; simp; omega
    simp only [reuse, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨hlt, hfd⟩ := hr
    have hlt' : i < t.level.toNat := by rw [← hlv]; exact UInt32.lt_iff_toNat_lt.mp hlt
    have hfd' : t.frameDecision.get! (i + 1) = NOT sorted[i] := by
      rw [← hlv']; exact hfd
    have hlev' : ∃ l ∈ sorted.toList, ¬ t.IsFalse l := by
      rcases hlev with h' | h'
      · omega
      · exact h'
    exact ih hlv' (by omega) ((((hI.reuse (by simpa using h) hlt' hfd').stats _).stats _)) hnr
      (Or.inr hlev') hW
  | case2 i lv t h lit old lv' reuse hnr t1 v hneg ih =>
    intro hlv _ hI hnr hlev hW
    have hlv' : lv'.toNat = i + 1 := by
      show (lv + 1).toNat = i + 1; rw [UInt32.toNat_add]; simp; omega
    obtain ⟨hI1, hle⟩ : AI Φ s0 s sorted.toList i t1 ∧ t1.level.toNat ≤ i := hI.prep lv hlv
    have hf : t1.IsFalse sorted[i] := (vNeg_value hI1.vb.inv.core _).mp hneg
    exact ih hlv' (by omega) (hI1.skip hle (by simpa using h) hf) (hnr.prep hI lv hlv) (Or.inl (by omega))
      (fun r a b c => hI.prep_ow lv hlv (hW r a b c))
  | case3 i lv t h lit old lv' reuse hnr t1 v hneg hpos =>
    intro hlv _ hI hnr hlev hW
    obtain ⟨hI1, hle⟩ : AI Φ s0 s sorted.toList i t1 ∧ t1.level.toNat ≤ i := hI.prep lv hlv
    have hc := hI1.vb.inv.core
    have ht : t1.IsTrue sorted[i] := (vPos_value hc _).mp hpos
    have hval := (hI1.rel.cand_lit hI1.vb hlive (hsub _ (Array.getElem_mem_toList h))).1
    have hne : sorted[i] ≠ INVALID_LIT := by
      intro e
      have := hI1.vb.inv.ws.varsBound
      unfold ValidLit at hval; rw [IDX_toNat, e] at hval; unfold INVALID_LIT at hval
      have h2 : (UInt32.ofNat 0xFFFFFFFF).toNat = 4294967295 := rfl
      rw [h2] at hval; omega
    refine ⟨⟨hI1.vb, hI1.rel, hnr.prep hI lv hlv, fun e => absurd e hne, t1.level.toNat, Nat.le_refl _,
      fun j hj1 hj2 => hI1.vt j hj1 (by omega) hj2, Or.inr (Or.inl ⟨rfl, hne, ⟨sorted[i], Array.getElem_mem_toList h, ht⟩, rfl, hI1.prop⟩)⟩,
      fun e => absurd e hne, fun r a b c => ?_⟩
    have hw1 := hI.prep_ow lv hlv (hW r a b c)
    exact ⟨fun _ => hw1, hw1 _⟩
  | case4 i lv t h lit old lv' reuse hnr t1 v hneg hpos t2 t3 t4 c hx =>
    intro hlv _ hI hnr hlev hW
    obtain ⟨hI1, hle⟩ : AI Φ s0 s sorted.toList i t1 ∧ t1.level.toNat ≤ i := hI.prep lv hlv
    have hc := hI1.vb.inv.core
    have hv0 : t1.value sorted[i] = 0 := vZero' _ (by simpa using hpos) (by simpa using hneg)
    have hun := (value_zero hc _).mp hv0
    have hI2 : AI Φ s0 s sorted.toList i t2 := hI1.stats _
    have hOW : ∀ r, s.LiveRef r → r ≠ cand → s.OW r → t4.OWB r (t2.level.toNat + 1) := by
      intro r a b c'
      have := (hI2.assumeProp_ow hlive hsub (by simpa using h) hun a b (hI.prep_ow lv hlv (hW r a b c'))).1
      rw [show t2.internalAssume (NOT sorted.toList[i]) = t3 from rfl, hx] at this
      exact this
    obtain ⟨a1, a2, a3, a4, a5, _, a8, a7⟩ := hI2.assumeProp hle hlive hsub (by simpa using h) hun
      ((hnr.prep hI lv hlv).stats _)
    rw [show t2.internalAssume (NOT sorted.toList[i]) = t3 from rfl, hx] at a1 a2 a3 a4 a5 a7 a8
    obtain ⟨hcok, hcne⟩ := a3.conf c rfl
    have ht2 : t2.level = t1.level := rfl
    refine ⟨⟨a1, a2, a7, fun _ hn => dropLast_lvl a8 (by rw [← hn, a4, ht2]; omega), t4.level.toNat,
      Nat.le_refl _, a5, Or.inl ⟨c, rfl, rfl, hcok, hcne, rfl, by
      intro e; rw [e] at a4; simp at a4⟩⟩, fun _ => ?_, fun r a b c' => ⟨fun e => by simp at e, ?_⟩⟩
    · show t4.level.toNat ≤ sorted.toList.length
      rw [a4, ht2]; simp; omega
    · show t4.OWB r t4.level.toNat
      rw [a4]; exact hOW r a b c'
  | case5 i lv t h lit old lv' reuse hnr t1 v hneg hpos t2 t3 p t4 implied himp hx =>
    intro hlv _ hI hnr hlev hW
    obtain ⟨hI1, hle⟩ : AI Φ s0 s sorted.toList i t1 ∧ t1.level.toNat ≤ i := hI.prep lv hlv
    have hc := hI1.vb.inv.core
    have hv0 : t1.value sorted[i] = 0 := vZero' _ (by simpa using hpos) (by simpa using hneg)
    have hun := (value_zero hc _).mp hv0
    have hI2 : AI Φ s0 s sorted.toList i t2 := hI1.stats _
    have hOW : ∀ r, s.LiveRef r → r ≠ cand → s.OW r → t4.OW r := by
      intro r a b c'
      have := (hI2.assumeProp_ow hlive hsub (by simpa using h) hun a b (hI.prep_ow lv hlv (hW r a b c'))).2
      rw [show t2.internalAssume (NOT sorted.toList[i]) = t3 from rfl, hx] at this
      exact this rfl
    obtain ⟨a1, a2, a3, a4, a5, _, _, a7⟩ := hI2.assumeProp hle hlive hsub (by simpa using h) hun
      ((hnr.prep hI lv hlv).stats _)
    rw [show t2.internalAssume (NOT sorted.toList[i]) = t3 from rfl, hx] at a1 a2 a3 a4 a5 a7
    have hne : implied ≠ INVALID_LIT := by simpa using himp
    rcases impliedFrom_spec t4 p with e | ⟨q, hq, e, hm⟩
    · exact absurd e hne
    · have em : t4.mark = s.mark := by funext l; unfold mark; rw [a2.marks]
      have hmL : t4.asg.trail.get! q ∈ sorted.toList := hmk _ (by rw [← em]; exact hm)
      have htr : t4.IsTrue (t4.asg.trail.get! q) :=
        a1.inv.core.trailTrue _ (List.mem_of_getElem? (trailL_getElem? t4 q hq))
      exact ⟨⟨a1, a2, a7, fun e => absurd e hne, t4.level.toNat, Nat.le_refl _, a5,
        Or.inr (Or.inl ⟨rfl, hne, ⟨_, hmL, htr⟩, rfl, a3.done rfl⟩)⟩, fun e => absurd e hne,
        fun r a b c' => ⟨fun _ => hOW r a b c', hOW r a b c' _⟩⟩
  | case6 i lv t h lit old lv' reuse hnr t1 v hneg hpos t2 t3 p t4 implied himp hx ih =>
    intro hlv _ hI hnr hlev hW
    have hlv' : lv'.toNat = i + 1 := by
      show (lv + 1).toNat = i + 1; rw [UInt32.toNat_add]; simp; omega
    obtain ⟨hI1, hle⟩ : AI Φ s0 s sorted.toList i t1 ∧ t1.level.toNat ≤ i := hI.prep lv hlv
    have hc := hI1.vb.inv.core
    have hv0 : t1.value sorted[i] = 0 := vZero' _ (by simpa using hpos) (by simpa using hneg)
    have hun := (value_zero hc _).mp hv0
    have hI2 : AI Φ s0 s sorted.toList i t2 := hI1.stats _
    have hOW : ∀ r, s.LiveRef r → r ≠ cand → s.OW r → t4.OW r := by
      intro r a b c'
      have := (hI2.assumeProp_ow hlive hsub (by simpa using h) hun a b (hI.prep_ow lv hlv (hW r a b c'))).2
      rw [show t2.internalAssume (NOT sorted.toList[i]) = t3 from rfl, hx] at this
      exact this rfl
    obtain ⟨a1, a2, a3, a4, a5, a6, a8, a7⟩ := hI2.assumeProp hle hlive hsub (by simpa using h) hun
      ((hnr.prep hI lv hlv).stats _)
    rw [show t2.internalAssume (NOT sorted.toList[i]) = t3 from rfl, hx] at a1 a2 a3 a4 a5 a6 a7 a8
    have ht2 : t2.level = t1.level := rfl
    exact ih hlv' (by omega) ⟨a1, a3.done rfl, a2, fun j hj1 _ hj3 => a5 j hj1 hj3, a6, a8⟩ a7
      (Or.inl (by rw [a4, ht2]; omega)) hOW
  | case7 i lv t h =>
    intro hlv hle hI hnr hlev hW
    have hi : i = sorted.size := by omega
    subst hi
    have hn : sorted.toList.length = sorted.size := by simp
    have htk : sorted.toList.take sorted.size = sorted.toList := by rw [← hn]; exact List.take_length
    refine ⟨⟨hI.vb, hI.rel, hnr, fun _ _ => dropLast_lvl hI.pos (by rw [hn]; omega),
      min sorted.toList.length t.level.toNat, Nat.min_le_right _ _,
      fun j hj1 hj2 => hI.vt j hj1 (by rw [← hn]; omega) (by omega), Or.inr (Or.inr ⟨rfl, rfl, fun l hl => ?_, rfl,
      hI.prop⟩)⟩, fun _ => ?_, fun r a b c => ⟨fun _ => hW r a b c, hW r a b c _⟩⟩
    · obtain ⟨a1, a2⟩ := hI.fal l (by rw [htk]; exact hl)
      have := hI.vb.inv.levelOK.trueLe _ (not_true_of_false hI.vb.inv.core a1)
      rw [hI.vb.inv.core.lvlVar] at this
      show t.IsFalse l ∧ t.lvl l ≤ min sorted.toList.length t.level.toNat
      exact ⟨a1, by rw [hn]; omega⟩
    · show t.level.toNat ≤ sorted.toList.length
      rcases hlev with h' | ⟨l, hl, hnf⟩
      · rw [hn]; exact h'
      · exact absurd (hI.fal l (by rw [htk]; exact hl)).1 hnf

end Solver
end LeanKissat
