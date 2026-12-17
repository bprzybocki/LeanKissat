import LeanKissat.Proofs.CongInv
import LeanKissat.Proofs.CongResume

/-!
# Congruence closure: `forward_subsume_matching_clauses` and `reset_closure`

After equivalences were propagated, dense mode is entered again; irredundant clauses that are
satisfied or contain two literals with complementary representatives are deleted, and the
remaining candidate clauses are subsumed modulo representatives by connected clauses. Under every
assignment that satisfies the remaining irredundant clauses a literal and its representative have
the same value (the binary clauses of the links), so the deleted clauses stay satisfied.

The proof follows the dense state `t` with a virtual sparse state `u` (`VR`): the root state after
`reset_closure` in which the same clauses are marked as garbage. At the end, `u` with the analyzed
stack of the dense state is the sparse state that the dense state resumes from (`DenseOut`).
-/

namespace LeanKissat
namespace Closure
open Solver

variable {Φ : (Nat → Bool) → Prop}

/-- The end of congruence closure: the invariant of probing, and binaries before large watches. -/
def FinOK (Φ : (Nat → Bool) → Prop) (s0 t : Solver) : Prop :=
  PGood Φ s0 t ∧ (t.inconsistent = false → LcwOK t)

namespace CFsm

/-! ### Small facts -/

private theorem val_dom {s : Solver} (hc : s.Core) (l : Lit) : s.value l = 0 ∨ s.value l = 1 ∨ s.value l = 0xFF :=
  hc.domain l.toNat

private theorem isFalse_not {s : Solver} (hc : s.Core) {l : Lit} (h : s.IsTrue l) : s.IsFalse (NOT l) :=
  (hc.valCons l).1.mp h

private theorem isTrue_not {s : Solver} (hc : s.Core) {l : Lit} (h : s.IsFalse l) : s.IsTrue (NOT l) :=
  (hc.valCons (NOT l)).1.mpr (by rw [NOT_NOT]; exact h)

private theorem isFalse_of_not {s : Solver} (hc : s.Core) {l : Lit} (h : s.IsTrue (NOT l)) : s.IsFalse l := by
  have := (hc.valCons (NOT l)).1.mp h; rwa [NOT_NOT] at this

private theorem litOf_toNat (l : Lit) : litOf l.toNat = l := UInt32.ofNat_toNat

private theorem validLit_le {s : Solver} {x y : Lit} (hx : s.ValidLit x) (h : y.toNat ≤ x.toNat) : s.ValidLit y := by
  unfold ValidLit at *; rw [IDX_toNat] at *; omega

/-- The two binary clauses of a link give its two literals the same value. -/
private theorem link_val {s : Solver} (hS : SearchInv Φ s) (hl : s.level = 0) (hp : s.propagate = s.trailL.length)
    {l r : Lit} (h1 : Sub s [NOT l, r]) (h2 : Sub s [l, NOT r]) : s.value r = s.value l := by
  have hc := hS.inv.core
  have i1 : s.IsTrue l → s.IsTrue r := fun ht => Sub.unit hS hl hp h1 (x := r) (fun y hy hne => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact isFalse_not hc ht
    · exact absurd rfl hne)
  have i2 : s.IsFalse r → s.IsFalse l := fun hf => isFalse_of_not hc (Sub.unit hS hl hp h1 (x := NOT l)
    (fun y hy hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact absurd rfl hne
      · exact hf))
  have i3 : s.IsFalse l → s.IsFalse r := fun hf => isFalse_of_not hc (Sub.unit hS hl hp h2 (x := NOT r)
    (fun y hy hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hf
      · exact absurd rfl hne))
  have i4 : s.IsTrue r → s.IsTrue l := fun ht => Sub.unit hS hl hp h2 (x := l) (fun y hy hne => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact isFalse_not hc ht)
  have vt : ∀ {x : Lit}, s.IsTrue x ↔ s.value x = 1 := Iff.rfl
  have vf : ∀ {x : Lit}, s.IsFalse x ↔ s.value x = 0xFF := Iff.rfl
  rcases val_dom hc l with e | e | e <;> rcases val_dom hc r with e' | e' | e'
  · rw [e, e']
  · rw [vt.mp (i4 (vt.mpr e'))] at e; cases e
  · rw [vf.mp (i2 (vf.mpr e'))] at e; cases e
  · rw [vt.mp (i1 (vt.mpr e))] at e'; cases e'
  · rw [e, e']
  · rw [vt.mp (i1 (vt.mpr e))] at e'; cases e'
  · rw [vf.mp (i3 (vf.mpr e))] at e'; cases e'
  · rw [vf.mp (i3 (vf.mpr e))] at e'; cases e'
  · rw [e, e']

/-- The links of `c` with property `P` along the representative chain of a valid literal. -/
private theorem reprLoop_links {s : Solver} {c : Closure} {P : Lit → Lit → Prop} (hL : Links P (2 * s.vars.toNat) c)
    (Q : Lit → Prop) (hQ : ∀ l r, s.ValidLit l → P l r → Q l → Q r) :
    ∀ x : Lit, s.ValidLit x → Q x → Q (reprLoop c.repr c.hrepr x) := by
  intro x
  induction x using reprLoop.induct c.repr c.hrepr with
  | case1 res next hn => intro _ hq; rw [reprLoop_eq, ite_eq_left hn]; exact hq
  | case2 res next hn ih =>
    intro hx hq
    rw [reprLoop_eq, ite_eq_right hn]
    have hle := c.hrepr res.toNat
    have hne : c.repr[res.toNat]! ≠ litOf res.toNat := by rw [litOf_toNat]; exact fun e => hn e.symm
    have hP := hL res.toNat (validLit_lt hx) hne
    rw [litOf_toNat] at hP
    exact ih (validLit_le hx hle) (hQ _ _ hx hP hq)

private theorem findRepr_links {s : Solver} {c : Closure} {P : Lit → Lit → Prop} (hL : Links P (2 * s.vars.toNat) c)
    (Q : Lit → Prop) (hQ : ∀ l r, s.ValidLit l → P l r → Q l → Q r) {x : Lit} (hx : s.ValidLit x) (hq : Q x) :
    Q (c.findRepr x) :=
  reprLoop_links hL Q hQ x hx hq

/-- A literal and its representative have the same value. -/
theorem reprVal {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) {x : Lit}
    (hx : s.ValidLit x) : s.value (c.findRepr x) = s.value x :=
  findRepr_links h.links (fun y => s.value y = s.value x)
    (fun _ _ _ hP hq => (link_val h.inv h.lvl h.prop (SubB.sub hP.2.2.1) (SubB.sub hP.2.2.2)).trans hq) hx rfl

/-- The representative of a valid literal is valid. -/
theorem reprValid {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) {x : Lit}
    (hx : s.ValidLit x) : s.ValidLit (c.findRepr x) :=
  findRepr_links h.links (fun y => s.ValidLit y) (fun _ _ _ hP _ => hP.2.1.1) hx hx

/-- Under every assignment satisfying a state with the binary clauses and root units of `s`, a
  literal and its representative have the same value. -/
theorem tauRepr {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) {u : Solver}
    (hw : u.watches = s.watches) (hr : ∀ l, s.RootTrue l → u.RootTrue l) {τ : Lit → Bool} (hτ : TauOK u τ)
    {x : Lit} (hx : s.ValidLit x) : τ (c.findRepr x) = τ x := by
  have hb : ∀ a b, s.BinWatched a b → u.BinWatched a b := fun a b hab => by
    unfold Solver.BinWatched Solver.entries Solver.watchesOf at *; rw [hw]; exact hab
  refine findRepr_links h.links (fun y => τ y = τ x) (fun l r _ hP hq => ?_) hx rfl
  obtain ⟨y1, hy1, t1⟩ := Sub.tau (SubB.sub (SubB.mono hb hr hP.2.2.1)) hτ
  obtain ⟨y2, hy2, t2⟩ := Sub.tau (SubB.sub (SubB.mono hb hr hP.2.2.2)) hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy1 hy2
  have c1 : τ (NOT l) = true ∨ τ r = true := by
    rcases hy1 with e | e
    · exact Or.inl (e ▸ t1)
    · exact Or.inr (e ▸ t1)
  have c2 : τ l = true ∨ τ (NOT r) = true := by
    rcases hy2 with e | e
    · exact Or.inl (e ▸ t2)
    · exact Or.inr (e ▸ t2)
  rw [← hq]
  rw [hτ.neg l] at c1
  rw [hτ.neg r] at c2
  revert c1 c2
  cases τ l <;> cases τ r <;> simp

/-! ### Byte arrays -/

theorem ba_eq {a b : ByteArray} (hs : a.size = b.size) (h : ∀ j, a.get! j = b.get! j) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      have hs' : da.size = db.size := hs
      apply Array.ext hs'
      intro i h1 h2
      have e := h i
      have e1 : (ByteArray.mk da).get! i = da[i]! := rfl
      have e2 : (ByteArray.mk db).get! i = db[i]! := rfl
      rw [e1, e2, getElem!_pos da i h1, getElem!_pos db i h2] at e
      exact e

theorem ba_eq_zero {a b : ByteArray} (hs : a.size = b.size) (ha : ∀ j, a.get! j = 0) (hb : ∀ j, b.get! j = 0) :
    a = b := ba_eq hs (fun j => by rw [ha, hb])

/-- A fold that only clears entries clears the entries it is told to. -/
theorem fold_zero {α : Type} (f : ByteArray → α → ByteArray) (Z : α → Nat → Prop)
    (hf : ∀ m x j, (f m x).get! j ≠ 0 → m.get! j ≠ 0 ∧ ¬ Z x j) :
    ∀ (L : List α) (m : ByteArray), (∀ j, m.get! j ≠ 0 → ∃ x ∈ L, Z x j) → ∀ j, (L.foldl f m).get! j = 0 := by
  intro L
  induction L with
  | nil =>
    intro m hm j
    by_cases hj : m.get! j = 0
    · exact hj
    · obtain ⟨x, hx, _⟩ := hm j hj
      simp at hx
  | cons x L ih =>
    intro m hm
    refine ih (f m x) (fun j hj => ?_)
    obtain ⟨h1, h2⟩ := hf m x j hj
    obtain ⟨y, hy, hz⟩ := hm j h1
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd hz h2
    · exact ⟨y, hy', hz⟩

/-- A fold that sets entries only where `Y` allows it. -/
theorem fold_nz {α : Type} (f : ByteArray → α → ByteArray) (Y : α → Nat → Prop)
    (hf : ∀ m x j, (f m x).get! j ≠ 0 → m.get! j ≠ 0 ∨ Y x j) :
    ∀ (L : List α) (m : ByteArray) (j : Nat), (L.foldl f m).get! j ≠ 0 → m.get! j ≠ 0 ∨ ∃ x ∈ L, Y x j := by
  intro L
  induction L with
  | nil => intro m j h; exact Or.inl h
  | cons x L ih =>
    intro m j h
    rcases ih (f m x) j h with h1 | ⟨y, hy, hY⟩
    · rcases hf m x j h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨x, List.mem_cons_self .., h2⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hY⟩

theorem fold_size {α : Type} (f : ByteArray → α → ByteArray) (hf : ∀ m x, (f m x).size = m.size) :
    ∀ (L : List α) (m : ByteArray), (L.foldl f m).size = m.size := by
  intro L
  induction L with
  | nil => intro m; rfl
  | cons x L ih => intro m; simp only [List.foldl_cons]; rw [ih, hf]

theorem set0_nz (m : ByteArray) (i j : Nat) (h : (m.set! i 0).get! j ≠ 0) : m.get! j ≠ 0 ∧ i ≠ j := by
  rw [ByteArray.get!_set!] at h
  by_cases e : i = j ∧ i < m.size
  · rw [ite_eq_left e] at h; exact absurd rfl h
  · rw [ite_eq_right e] at h
    refine ⟨h, fun hij => ?_⟩
    subst hij
    exact h (ByteArray.get!_oob _ _ (fun hl => e ⟨rfl, hl⟩))

theorem set1_nz (m : ByteArray) (i j : Nat) (h : (m.set! i 1).get! j ≠ 0) : m.get! j ≠ 0 ∨ i = j := by
  rw [ByteArray.get!_set!] at h
  by_cases e : i = j ∧ i < m.size
  · exact Or.inr e.1
  · rw [ite_eq_right e] at h; exact Or.inl h

/-- `unmark_all` clears the marked entries. -/
theorem unmarkAll_zero (marked : U32Vec) (marks : ByteArray)
    (h : ∀ j, marks.get! j ≠ 0 → ∃ k < marked.size, (marked.get! k).toNat = j) :
    (∀ j, (unmarkAll marked marks).get! j = 0) ∧ (unmarkAll marked marks).size = marks.size := by
  unfold unmarkAll
  refine ⟨fold_zero _ (fun k j => (marked.get! k).toNat = j) (fun m k j hj => set0_nz m _ j hj) _ _
    (fun j hj => ?_), fold_size _ (fun m k => ByteArray.size_set!' _ _ _) _ _⟩
  obtain ⟨k, hk, e⟩ := h j hj
  exact ⟨k, List.mem_range.mpr hk, e⟩

/-! ### Flushing the trail at the root -/

theorem sinv_flush {s : Solver} (hS : SearchInv Φ s) (h0 : s.level = 0) (hp : s.propagate = s.trailL.length) :
    SearchInv Φ s.flushTrail := by
  have hinv : ∀ c, s.InDB c → s.InvSAt s.trailL.length c := fun c hc => by
    have := hS.invS c hc; unfold InvS at this; rw [hp] at this; exact this
  obtain ⟨f1, -, f3, -, f5⟩ := flush_spec hS.inv h0 hinv
  refine ⟨f1, fun c hc => ?_, hS.clean, hS.clauseEmpty, hS.incons, hS.watching, hS.imp, hS.marks, hS.ll,
    ActInv.of_key (s := s) (t := s.flushTrail) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl)
      hS.act, XInv.congr (s := s) (t := s.flushTrail) rfl rfl rfl hS.x,
    hS.levelsEmpty, hS.shrinkEmpty, hS.anaEmpty, hS.cap⟩
  unfold InvS; rw [f3]; exact f5 c hc

theorem cont_flush (s : Solver) : Cont Φ s Φ s.flushTrail :=
  ⟨id, CovRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd, fun x hx => hτ.roots x hx⟩) rfl rfl rfl⟩

theorem resetClosure_cases (s : Solver) (hi : s.inconsistent = false) :
    (resetClosure s = s ∧ s.asg.unflushed = 0) ∨ resetClosure s = s.flushTrail := by
  unfold resetClosure
  by_cases hu : s.asg.unflushed = 0
  · left; rw [ite_eq_right (by simp [hi, hu])]; exact ⟨rfl, hu⟩
  · right; rw [ite_eq_left (by simp [hi, hu])]

/-- The facts of the state after `reset_closure` at a propagated root state. -/
structure RC (Φ : (Nat → Bool) → Prop) (s s1 : Solver) : Prop where
  inv : SearchInv Φ s1
  lvl : s1.level = 0
  prop : s1.propagate = s1.trailL.length
  unfl : s1.asg.unflushed = 0
  inc : s1.inconsistent = false
  cont : Cont Φ s Φ s1
  w : s1.watches = s.watches
  ar : s1.arena = s.arena
  vars : s1.vars = s.vars
  vals : s1.asg.values = s.asg.values
  alv : s1.asg.aLevel = s.asg.aLevel
  lcw : s1.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses

theorem rc_spec {s : Solver} (hS : SearchInv Φ s) (h0 : s.level = 0) (hp : s.propagate = s.trailL.length)
    (hi : s.inconsistent = false) : RC Φ s (resetClosure s) := by
  rcases resetClosure_cases s hi with ⟨e, hu⟩ | e <;> rw [e]
  · exact ⟨hS, h0, hp, hu, hi, Cont.refl Φ s, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨sinv_flush hS h0 hp, h0, ?_, rfl, hi, cont_flush s, rfl, rfl, rfl, rfl, rfl, rfl⟩
    show 0 = (U32Vec.clear s.asg.trail).view.length
    simp [U32Vec.clear, U32Vec.view_shrink]

theorem RC.lcwOK {s s1 : Solver} (h : RC Φ s s1) (hl : LcwOK s) : LcwOK s1 := by
  intro e
  unfold LcwOK at hl
  rw [h.w, h.vars]
  exact hl (by rw [← h.lcw]; exact e)

/-! ### The virtual sparse state -/

/-- `kissat_mark_clause_as_garbage` only changes the flags, the statistics and the arena. -/
theorem mcg_strip (s : Solver) (c : Ref) :
    strip (s.markClauseAsGarbage c) = strip { s with arena := s.arena.setGarbage c true } := by
  cases hred : s.arena.redundant c
  · exact markClauseAsGarbage_irr_strip s c hred
  · unfold markClauseAsGarbage decClause
    simp only [hred, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rfl

/-- The fields of a dense state that forward subsumption keeps. -/
def DK (t : Solver) : Solver := { stripX t with analyzed := default, watching := false }

theorem dk_of_strip {s t : Solver} (h : strip t = strip s) : DK t = DK s := by
  unfold DK; rw [stripX_of_strip h]

theorem dk_mcg (s : Solver) (c : Ref) : DK (s.markClauseAsGarbage c) = DK s :=
  (dk_of_strip (mcg_strip s c)).trans rfl

theorem dk_field {α : Type} {t u : Solver} (h : DK t = DK u) (g : Solver → α) (hg : ∀ x, g (DK x) = g x) :
    g t = g u := by rw [← hg t, ← hg u, h]

/-- The dense state `t` and the virtual sparse state `u`: `u` is a root state with the search
  invariant continuing `s1`, the same garbage bits as `t` and the watches of `s1`. -/
structure VR (Φ : (Nat → Bool) → Prop) (s1 u t : Solver) : Prop where
  inv : SearchInv Φ u
  lvl : u.level = 0
  prop : u.propagate = u.trailL.length
  inc : u.inconsistent = false
  cov : CovRel s1 u
  dk : DK t = DK u
  wt : t.watching = false
  ana : t.analyzed.size = 0
  ar : t.arena = u.arena
  act : actF t.flags = actF u.flags
  fx : fxS t.flags = fxS u.flags
  uw : u.watches = s1.watches
  uasg : u.asg = s1.asg
  uv : u.vars = s1.vars
  wsz : t.watches.size = u.watches.size
  whigh : ∀ l, 2 * u.vars.toNat ≤ l → t.watches[l]! = u.watches[l]!

section VRF
variable {s1 u t : Solver}

theorem VR.asg (h : VR Φ s1 u t) : t.asg = u.asg := dk_field h.dk (·.asg) (fun _ => rfl)
theorem VR.marks (h : VR Φ s1 u t) : t.marks = u.marks := dk_field h.dk (·.marks) (fun _ => rfl)
theorem VR.vars (h : VR Φ s1 u t) : t.vars = u.vars := dk_field h.dk (·.vars) (fun _ => rfl)
theorem VR.value (h : VR Φ s1 u t) (l : Lit) : t.value l = u.value l := by
  unfold Solver.value; rw [h.asg]

theorem VR.marksZero (h : VR Φ s1 u t) : ∀ j, t.marks.get! j = 0 := by
  rw [h.marks]; exact h.inv.marks.1

/-- A dense step that keeps the dense key, the arena, the flags and the watches. -/
theorem VR.dense (h : VR Φ s1 u t) {t' : Solver} (hk : DK t' = DK t) (hw : t'.watching = false)
    (ha : t'.analyzed.size = 0) (har : t'.arena = t.arena) (hf : actF t'.flags = actF t.flags)
    (hx : fxS t'.flags = fxS t.flags) (hws : t'.watches = t.watches) : VR Φ s1 u t' :=
  ⟨h.inv, h.lvl, h.prop, h.inc, h.cov, hk.trans h.dk, hw, ha, har.trans h.ar, hf.trans h.act, hx.trans h.fx,
    h.uw, h.uasg, h.uv, by rw [hws]; exact h.wsz, fun l hl => by rw [hws]; exact h.whigh l hl⟩

/-- Marking a clause as garbage at the root keeps the search invariant. -/
theorem sinv_garbage {u : Solver} (hS : SearchInv Φ u) (h0 : u.level = 0) {d : Ref} (hd : u.LiveRef d) :
    SearchInv Φ (u.markClauseAsGarbage d) ∧ GFacts u (u.markClauseAsGarbage d) d := by
  have hX : SearchInvX Φ u := ⟨hS.inv, hS.invS, hS.incons, hS.watching, hS.imp, hS.marks, hS.ll, hS.act, hS.x,
    hS.levelsEmpty, hS.shrinkEmpty, hS.cap⟩
  obtain ⟨X, G⟩ := hX.garbage h0 hd
  refine ⟨?_, G⟩
  obtain ⟨f1, -, -, -, -, -, -, -, -, -, -, -, -, -, f15, f16⟩ := lf_fields G.lf
  refine ⟨X.inv, X.invS, fun i b hb => ?_, by rw [f15]; exact hS.clauseEmpty, X.incons, X.watching, X.imp, X.marks,
    X.ll, X.act, X.x, X.levelsEmpty, X.shrinkEmpty, by rw [f16]; exact hS.anaEmpty, X.cap⟩
  have := hS.clean i b hb
  unfold Solver.abit Solver.abits at this ⊢; rw [f1]; exact this

/-- Deleting a clause that is satisfied under every assignment satisfying the remaining clauses. -/
theorem cov_garbage {u : Solver} {d : Ref} (G : GFacts u (u.markClauseAsGarbage d) d)
    (hsnd : ∀ τ, TauOK (u.markClauseAsGarbage d) τ → u.arena.redundant d = false → ∃ x ∈ u.clauseL d, τ x = true) :
    CovRel u (u.markClauseAsGarbage d) := by
  obtain ⟨f1, -⟩ := lf_fields G.lf
  refine CovRel.of_tau (fun τ hτ => ⟨hτ.neg, fun D hD => ?_, fun x hx => hτ.roots x ((rootTrue_congr f1 x).mpr hx)⟩)
    (Flg.importLit G.flg) (Flg.importBits G.flg) (Flg.extend G.flg)
  rcases hD with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
  · by_cases e : r = d
    · subst e; exact hsnd τ hτ hred
    · have h1 : (u.markClauseAsGarbage d).LiveRef r := (G.live r).mpr ⟨hr, e⟩
      have h2 := hτ.irr _ (Or.inl ⟨r, h1, by rw [G.red r hr.1]; exact hred, rfl⟩)
      rw [G.clauseL r hr.1] at h2
      exact h2
  · refine hτ.irr _ (Or.inr ⟨a, b, ?_, rfl⟩)
    unfold Solver.BinWatched Solver.entries Solver.watchesOf at *; rw [G.watches]; exact hab

/-- Marking the same clause as garbage in both states. -/
theorem VR.garbage (h : VR Φ s1 u t) {d : Ref} (hd : u.LiveRef d)
    (hsnd : ∀ τ, TauOK (u.markClauseAsGarbage d) τ → u.arena.redundant d = false → ∃ x ∈ u.clauseL d, τ x = true) :
    VR Φ s1 (u.markClauseAsGarbage d) (t.markClauseAsGarbage d) ∧ GFacts u (u.markClauseAsGarbage d) d ∧
      (t.markClauseAsGarbage d).watches = t.watches := by
  obtain ⟨S, G⟩ := sinv_garbage h.inv h.lvl hd
  obtain ⟨u1, -, u3, -, u5, -, -, -, -, -, -, u12, -, -, -, -⟩ := lf_fields G.lf
  obtain ⟨tl, ta, tw, tact⟩ := markClauseAsGarbage_lf t d
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, t14, -, t16⟩ := lf_fields tl
  obtain ⟨-, ua, uw, uact⟩ := markClauseAsGarbage_lf u d
  refine ⟨⟨S, by rw [u3]; exact h.lvl, ?_, by rw [Flg.inconsistent G.flg]; exact h.inc, h.cov.trans (cov_garbage G hsnd),
    by rw [dk_mcg, dk_mcg]; exact h.dk, by rw [t14]; exact h.wt, by rw [t16]; exact h.ana,
    by rw [ta, ua, h.ar], by rw [tact, uact]; exact h.act,
    by rw [markClauseAsGarbage_fxS, markClauseAsGarbage_fxS]; exact h.fx, by rw [uw]; exact h.uw,
    by rw [u1]; exact h.uasg, by rw [u12]; exact h.uv, by rw [tw, uw]; exact h.wsz, fun l hl => ?_⟩, G, tw⟩
  · rw [u5]; unfold Solver.trailL; rw [u1]; exact h.prop
  · rw [tw, uw]; rw [u12] at hl; exact h.whigh l hl

end VRF

/-! ### The literal scan of the candidate loop -/

/-- `fmScan`: the marks are those of the marked representatives, which are representatives of
  literals of the clause; a deleted clause has a true literal or two literals with complementary
  representatives, a kept clause has no true literal. -/
theorem fmScan_spec (c : Closure) (s : Solver) (mt : Array Bool) (a : Arena) (d : Ref) (n msz : Nat) :
    ∀ (i : Nat) (marks : ByteArray) (marked : U32Vec) (contains : Bool),
    marks.size = msz →
    (∀ j, marks.get! j ≠ 0 → ∃ k < marked.size, (marked.get! k).toNat = j) →
    (∀ k < marked.size, ∃ i' < n, marked.get! k = c.findRepr (a.lit d i')) →
    (∀ i' < i, vTrue (s.value (a.lit d i')) = false) →
    (fmScan c s mt a d i n marks marked contains).2.1.size = msz ∧
    (∀ j, (fmScan c s mt a d i n marks marked contains).2.1.get! j ≠ 0 →
      ∃ k < (fmScan c s mt a d i n marks marked contains).2.2.size,
        ((fmScan c s mt a d i n marks marked contains).2.2.get! k).toNat = j) ∧
    ((fmScan c s mt a d i n marks marked contains).1 = none →
      (∃ i' < n, vTrue (s.value (a.lit d i')) = true) ∨
      ∃ i1 < n, ∃ i2 < n, c.findRepr (a.lit d i1) = NOT (c.findRepr (a.lit d i2))) ∧
    ((fmScan c s mt a d i n marks marked contains).1 ≠ none → ∀ i' < n, vTrue (s.value (a.lit d i')) = false) := by
  intro i marks marked contains h1 h2 h3 h4
  rw [fmScan]
  split
  · rename_i hi
    dsimp only
    split
    · rename_i hf
      refine fmScan_spec c s mt a d n msz (i + 1) marks marked contains h1 h2 h3 (fun i' hi' => ?_)
      by_cases e : i' = i
      · subst e; revert hf; unfold vFalse vTrue; generalize s.value (a.lit d i') = v
        intro hf; simp only [beq_iff_eq] at hf ⊢; subst hf; decide
      · exact h4 i' (by omega)
    · rename_i hf
      split
      · rename_i ht
        refine ⟨h1, h2, fun _ => Or.inl ⟨i, hi, ht⟩, fun e => absurd rfl e⟩
      · rename_i ht
        have ht' : vTrue (s.value (a.lit d i)) = false := by simpa using ht
        have h4' : ∀ i' < i + 1, vTrue (s.value (a.lit d i')) = false := fun i' hi' => by
          by_cases e : i' = i
          · subst e; exact ht'
          · exact h4 i' (by omega)
        split
        · exact fmScan_spec c s mt a d n msz (i + 1) marks marked _ h1 h2 h3 h4'
        · rename_i hm
          split
          · rename_i hn
            have hn' : marks.get! (NOT (c.findRepr (a.lit d i))).toNat ≠ 0 := by simpa using hn
            obtain ⟨k, hk, ek⟩ := h2 _ hn'
            obtain ⟨i', hi', ei⟩ := h3 k hk
            refine ⟨h1, h2, fun _ => Or.inr ⟨i', hi', i, hi, ?_⟩, fun e => absurd rfl e⟩
            rw [← ei]; exact UInt32.toNat_inj.mp ek
          · refine fmScan_spec c s mt a d n msz (i + 1) _ _ _ (by rw [ByteArray.size_set!']; exact h1)
              (fun j hj => ?_) (fun k hk => ?_) h4'
            · rcases set1_nz _ _ _ hj with hj' | hj'
              · obtain ⟨k, hk, ek⟩ := h2 j hj'
                refine ⟨k, by rw [U32Vec.size_push]; omega, ?_⟩
                rw [U32Vec.get!_push, ite_eq_left hk]; exact ek
              · refine ⟨marked.size, by rw [U32Vec.size_push]; omega, ?_⟩
                rw [U32Vec.get!_push, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]; exact hj'
            · rw [U32Vec.size_push] at hk
              rw [U32Vec.get!_push]
              by_cases e : k < marked.size
              · rw [ite_eq_left e]; exact h3 k e
              · rw [ite_eq_right e, ite_eq_left (by omega)]; exact ⟨i, hi, rfl⟩
  · rename_i hi
    exact ⟨h1, h2, fun e => absurd e (by simp), fun _ i' hi' => h4 i' (by omega)⟩
termination_by i => n - i

/-! ### The candidate loop -/

/-- A clause without true literals. -/
def NT (u : Solver) (r : Ref) : Prop := ∀ x ∈ u.arena.litsL r, vTrue (u.value x) = false

theorem isTrue_of_vTrue {s : Solver} {l : Lit} (h : vTrue (s.value l) = true) : s.IsTrue l := by
  unfold vTrue at h; simp only [beq_iff_eq] at h; exact h

theorem rc_root {s s1 : Solver} (R : RC Φ s s1) (l : Lit) : s1.RootTrue l ↔ s.RootTrue l := by
  unfold RootTrue IsTrue lvl; rw [R.vals, R.alv]

theorem mcg_wa (u : Solver) (d : Ref) :
    (u.markClauseAsGarbage d).watches = u.watches ∧ (u.markClauseAsGarbage d).asg = u.asg := by
  obtain ⟨l, -, w, -⟩ := markClauseAsGarbage_lf u d
  exact ⟨w, (lf_fields l).1⟩

/-- `tauRepr` for a state with the watches and the assignment of `s1`. -/
theorem tauRepr1 {s0 : Solver} {c : Closure} {s s1 : Solver} (h : WI Φ s0 c s) (R : RC Φ s s1) {u : Solver}
    (hw : u.watches = s1.watches) (ha : u.asg = s1.asg) {τ : Lit → Bool} (hτ : TauOK u τ)
    {x : Lit} (hx : s.ValidLit x) : τ (c.findRepr x) = τ x :=
  tauRepr h (hw.trans R.w) (fun l hl => (rootTrue_congr ha l).mpr ((rc_root R l).mpr hl)) hτ hx

/-- The literals of a live clause of the virtual state are valid in `s`. -/
theorem VR.valid {s s1 u t : Solver} (R : RC Φ s s1) (hV : VR Φ s1 u t) {d : Ref} (hd : u.LiveRef d)
    {x : Lit} (hx : x ∈ u.arena.litsL d) : s.ValidLit x := by
  obtain ⟨_, _, _, _, _, _, hv⟩ := hV.inv.inv.ws.live d hd
  have := hv x hx
  unfold ValidLit at *; rw [← R.vars, ← hV.uv]; exact this

/-- One literal scan of the candidate loop: the marks are restored, a deleted clause is satisfied
  under every assignment satisfying the virtual state without it, a kept clause has no true literal. -/
theorem cand_step {s0 : Solver} {c : Closure} {s s1 u t : Solver} (h : WI Φ s0 c s) (R : RC Φ s s1)
    (hV : VR Φ s1 u t) (mt : Array Bool) {d : Ref} (hd : u.LiveRef d) :
    VR Φ s1 u { ({ t with marks := .empty, analyzed := .empty } : Solver) with
      marks := unmarkAll (fmScan c { t with marks := .empty, analyzed := .empty } mt t.arena d 0
        (t.arena.size d).toNat t.marks t.analyzed false).2.2
        (fmScan c { t with marks := .empty, analyzed := .empty } mt t.arena d 0 (t.arena.size d).toNat
          t.marks t.analyzed false).2.1,
      analyzed := (fmScan c { t with marks := .empty, analyzed := .empty } mt t.arena d 0
        (t.arena.size d).toNat t.marks t.analyzed false).2.2.clear } ∧
    ((fmScan c { t with marks := .empty, analyzed := .empty } mt t.arena d 0 (t.arena.size d).toNat
        t.marks t.analyzed false).1 = none →
      ∀ τ, TauOK (u.markClauseAsGarbage d) τ → ∃ x ∈ u.clauseL d, τ x = true) ∧
    ((fmScan c { t with marks := .empty, analyzed := .empty } mt t.arena d 0 (t.arena.size d).toNat
        t.marks t.analyzed false).1 ≠ none → NT u d) := by
  obtain ⟨S1, S2, S3, S4⟩ := fmScan_spec c { t with marks := .empty, analyzed := .empty } mt t.arena d
    (t.arena.size d).toNat t.marks.size 0 t.marks t.analyzed false rfl
    (fun j hj => absurd (hV.marksZero j) hj) (fun k hk => absurd hk (by rw [hV.ana]; omega))
    (fun i' hi' => absurd hi' (by omega))
  generalize fmScan c { t with marks := .empty, analyzed := .empty } mt t.arena d 0 (t.arena.size d).toNat
    t.marks t.analyzed false = F at S1 S2 S3 S4 ⊢
  obtain ⟨Z1, Z2⟩ := unmarkAll_zero F.2.2 F.2.1 S2
  have hm : unmarkAll F.2.2 F.2.1 = t.marks := ba_eq_zero (Z2.trans S1) Z1 hV.marksZero
  refine ⟨hV.dense (by rw [hm]; rfl) hV.wt (by simp [U32Vec.clear, U32Vec.size_shrink]) rfl rfl rfl rfl, ?_, ?_⟩
  · intro hn τ hτ
    obtain ⟨hw1, ha1⟩ := mcg_wa u d
    have hτr := fun {x : Lit} (hx : s.ValidLit x) => tauRepr1 h R (hw1.trans hV.uw) (ha1.trans hV.uasg) hτ hx
    have hmem : ∀ i, i < (t.arena.size d).toNat → t.arena.lit d i ∈ u.arena.litsL d := fun i hi => by
      rw [← hV.ar]; exact lit_mem_litsL _ _ _ hi
    rcases S3 hn with ⟨i', hi', ht⟩ | ⟨i1, hi1, i2, hi2, e⟩
    · have ht' : vTrue (u.value (t.arena.lit d i')) = true := (hV.value _) ▸ ht
      have hr : u.RootTrue (t.arena.lit d i') :=
        ⟨isTrue_of_vTrue ht', RR.lvl0_true hV.inv hV.lvl (isTrue_of_vTrue ht')⟩
      exact ⟨_, hmem i' hi', hτ.roots _ ((rootTrue_congr ha1 _).mpr hr)⟩
    · have v1 := hV.valid R hd (hmem i1 hi1)
      have v2 := hV.valid R hd (hmem i2 hi2)
      have e1 := hτr v1
      have e2 := hτr v2
      rw [e, hτ.neg] at e1
      cases ht : τ (t.arena.lit d i1)
      · refine ⟨_, hmem i2 hi2, ?_⟩
        rw [← e2]; rw [ht] at e1; revert e1; cases τ (c.findRepr (t.arena.lit d i2)) <;> simp
      · exact ⟨_, hmem i1 hi1, ht⟩
  · intro hs x hx
    rw [← hV.ar] at hx
    obtain ⟨k, hk, rfl⟩ := mem_litsL_iff.mp hx
    rw [← hV.value]; exact S4 hs k hk

theorem NT.garbage {u : Solver} {d r : Ref} (hn : NT u r) (hr : r ∈ u.refsL)
    (G : GFacts u (u.markClauseAsGarbage d) d) : NT (u.markClauseAsGarbage d) r := by
  intro x hx
  rw [(G.arena r hr).2.1] at hx
  have := hn x hx
  unfold Solver.value at *; rw [(lf_fields G.lf).1]; exact this

/-- The candidate loop: the virtual state follows the deleted clauses; the candidates are distinct
  live clauses without true literals. -/
theorem fmCands_spec {s0 : Solver} {c : Closure} {s s1 : Solver} (h : WI Φ s0 c s) (R : RC Φ s s1)
    (mt : Array Bool) (last : Ref) (W0 : Array WVec) (B : Nat) :
    ∀ (L : List Ref) (u t : Solver) (cands : Array (Ref × UInt32)),
    VR Φ s1 u t → t.watches = W0 → L.Nodup → (∀ r ∈ L, r ∈ u.refsL) →
    (∀ p ∈ cands.toList, p.1 ∉ L) → (cands.toList.map Prod.fst).Nodup →
    (∀ p ∈ cands.toList, u.LiveRef p.1 ∧ NT u p.1) → cands.size + L.length ≤ B →
    ∃ u', VR Φ s1 u' (fmCands c mt last L t cands).1 ∧ (fmCands c mt last L t cands).1.watches = W0 ∧
      ((fmCands c mt last L t cands).2.toList.map Prod.fst).Nodup ∧
      (∀ p ∈ (fmCands c mt last L t cands).2.toList, u'.LiveRef p.1 ∧ NT u' p.1) ∧
      (fmCands c mt last L t cands).2.size ≤ B := by
  intro L
  induction L with
  | nil =>
    intro u t cands hV hW _ _ _ hcn hcl hB
    exact ⟨u, hV, hW, hcn, hcl, by show cands.size ≤ B; simp at hB; omega⟩
  | cons d ds ih =>
    intro u t cands hV hW hnd hL hc hcn hcl hB
    obtain ⟨hdn, hnd'⟩ := List.nodup_cons.mp hnd
    have hc' : ∀ p ∈ cands.toList, p.1 ∉ ds := fun p hp hm => hc p hp (List.mem_cons_of_mem _ hm)
    have hL' : ∀ r ∈ ds, r ∈ u.refsL := fun r hr => hL r (List.mem_cons_of_mem _ hr)
    have hB' : cands.size + ds.length ≤ B := by simp only [List.length_cons] at hB; omega
    rw [fmCands.eq_2]
    dsimp only
    split
    · exact ih u t cands hV hW hnd' hL' hc' hcn hcl hB'
    · rename_i hg
      split
      · exact ⟨u, hV, hW, hcn, hcl, by show cands.size ≤ B; omega⟩
      · have hd : u.LiveRef d := ⟨hL d (List.mem_cons_self ..), by rw [← hV.ar]; simpa using hg⟩
        obtain ⟨C1, C2, C3⟩ := cand_step h R hV mt hd
        generalize fmScan c { t with marks := .empty, analyzed := .empty } mt t.arena d 0 (t.arena.size d).toNat
          t.marks t.analyzed false = F at C1 C2 C3 ⊢
        obtain ⟨r, marks', marked'⟩ := F
        dsimp only at C1 C2 C3 ⊢
        cases r with
        | none =>
          dsimp only
          obtain ⟨V2, G, hw2⟩ := C1.garbage hd (fun τ hτ _ => C2 rfl τ hτ)
          refine ih _ _ cands V2 (hw2.trans hW) hnd' (fun r hr => by rw [G.refs]; exact hL' r hr) hc' hcn
            (fun p hp => ?_) hB'
          obtain ⟨l1, l2⟩ := hcl p hp
          have ne : p.1 ≠ d := fun e => hc p hp (by rw [e]; exact List.mem_cons_self ..)
          exact ⟨(G.live _).mpr ⟨l1, ne⟩, l2.garbage l1.1 G⟩
        | some b =>
          cases b with
          | false => exact ih u _ cands C1 hW hnd' hL' hc' hcn hcl hB'
          | true =>
            dsimp only
            have hnt : NT u d := C3 (by simp)
            refine ih u _ _ C1 hW hnd' hL' (fun p hp => ?_) ?_ (fun p hp => ?_)
              (by rw [Array.size_push]; simp only [List.length_cons] at hB; omega)
            · rw [Array.toList_push] at hp
              rcases List.mem_append.mp hp with hp | hp
              · exact hc' p hp
              · simp at hp; rw [hp]; exact hdn
            · rw [Array.toList_push, List.map_append]
              refine List.nodup_append.mpr ⟨hcn, by simp, fun x hx y hy => ?_⟩
              simp at hy; subst hy
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
              exact fun e => hc p hp (by rw [e]; exact List.mem_cons_self ..)
            · rw [Array.toList_push] at hp
              rcases List.mem_append.mp hp with hp | hp
              · exact hcl p hp
              · simp at hp; rw [hp]; exact ⟨hd, hnt⟩

/-! ### `find_subsuming_clause` -/

/-- The marking loop marks representatives of the non-false literals of the clause. -/
theorem fsMark_spec (c : Closure) (s : Solver) (a : Arena) (d : Ref) (m : ByteArray) :
    (c.fsMark s a d m).size = m.size ∧
    ∀ j, (c.fsMark s a d m).get! j ≠ 0 → m.get! j ≠ 0 ∨ ∃ i ∈ List.range (a.size d).toNat,
      j = (c.findRepr (a.lit d i)).toNat ∧ vFalse (s.value (c.findRepr (a.lit d i))) = false := by
  unfold fsMark
  refine ⟨fold_size _ (fun m i => ?_) _ _, fold_nz _ (fun i j => j = (c.findRepr (a.lit d i)).toNat ∧
    vFalse (s.value (c.findRepr (a.lit d i))) = false) (fun m i j hj => ?_) _ _⟩
  · dsimp only; split
    · rfl
    · split
      · rfl
      · exact ByteArray.size_set!' _ _ _
  · dsimp only at hj; split at hj
    · exact Or.inl hj
    · rename_i hf
      split at hj
      · exact Or.inl hj
      · rcases set1_nz _ _ _ hj with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨h1.symm, by simpa using hf⟩

theorem fsWatches_some (c : Closure) (s : Solver) (red : Bool) (ws : WVec) (marks : ByteArray) :
    ∀ (p : Nat) (e : Ref), fsWatches c s red ws p marks = some e →
      ∃ q, q < ws.size ∧ e = watchRef (ws.get! q) ∧ (!red && s.arena.redundant e) = false ∧
        fsCovered c s s.arena e marks = true := by
  intro p e he
  rw [fsWatches] at he
  split at he
  · rename_i hp
    dsimp only at he
    split at he
    · exact fsWatches_some c s red ws marks (p + 1) e he
    · rename_i hr
      split at he
      · rename_i hcov
        cases he
        exact ⟨p, hp, rfl, by simpa using hr, hcov⟩
      · exact fsWatches_some c s red ws marks (p + 1) e he
  · cases he
termination_by p => ws.size - p

theorem fsLits_some (c : Closure) (s : Solver) (d : Ref) (n : Nat) (marks : ByteArray) :
    ∀ (i : Nat) (least : Lit) (count : Nat) (e : Ref), (fsLits c s d n marks i least count).1 = some e →
      ∃ j, j < n ∧ fsWatches c s (s.arena.redundant d) (s.watchesOf (c.findRepr (s.arena.lit d j))) 0 marks = some e := by
  intro i least count e he
  rw [fsLits] at he
  split at he
  · rename_i hi
    dsimp only at he
    by_cases hw : (s.watchesOf (c.findRepr (s.arena.lit d i))).size < count
    · rw [ite_eq_left hw] at he
      dsimp only at he
      split at he
      · rename_i e' he'
        cases he; exact ⟨i, hi, he'⟩
      · exact fsLits_some c s d n marks (i + 1) _ _ e he
    · rw [ite_eq_right hw] at he
      dsimp only at he
      split at he
      · rename_i e' he'
        cases he; exact ⟨i, hi, he'⟩
      · exact fsLits_some c s d n marks (i + 1) _ _ e he
  · cases he
termination_by i => n - i

theorem fsLits_least (c : Closure) (s : Solver) (d : Ref) (n : Nat) (marks : ByteArray) :
    ∀ (i : Nat) (least : Lit) (count : Nat),
      ((∃ j, j < n ∧ least = c.findRepr (s.arena.lit d j)) ∨
        (i < n ∧ (s.watchesOf (c.findRepr (s.arena.lit d i))).size < count)) →
      ∃ j, j < n ∧ (fsLits c s d n marks i least count).2 = c.findRepr (s.arena.lit d j) := by
  intro i least count hq
  rw [fsLits]
  split
  · rename_i hi
    dsimp only
    by_cases hw : (s.watchesOf (c.findRepr (s.arena.lit d i))).size < count
    · rw [ite_eq_left hw]
      dsimp only
      split
      · exact ⟨i, hi, rfl⟩
      · exact fsLits_least c s d n marks (i + 1) _ _ (Or.inl ⟨i, hi, rfl⟩)
    · rw [ite_eq_right hw]
      dsimp only
      have hq' : ∃ j, j < n ∧ least = c.findRepr (s.arena.lit d j) := by
        rcases hq with hq | hq
        · exact hq
        · exact absurd hq.2 hw
      split
      · exact hq'
      · exact fsLits_least c s d n marks (i + 1) _ _ (Or.inl hq')
  · rename_i hi
    rcases hq with hq | hq
    · exact hq
    · exact absurd hq.1 hi
termination_by i => n - i

private theorem ref_lt31 {a : Arena} (hl : a.Layout) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards) :
    r.toNat < 2 ^ 31 := by
  have h2 := hl.mem_bounds hr
  have := Arena.wardsOfClause_pos (a.ext r); have := hl.bound; omega

/-- The unmarking loop of `find_subsuming_clause`. -/
def unmarkF (c : Closure) (s : Solver) (a : Arena) (d : Ref) (m : ByteArray) : ByteArray :=
  (List.range (a.size d).toNat).foldl (fun marks i =>
    let reprLit := c.findRepr (a.lit d i)
    if s.value reprLit == 0 then marks.set! reprLit.toNat 0 else marks) m

theorem unmarkF_spec (c : Closure) (s : Solver) (a : Arena) (d : Ref) (m : ByteArray)
    (hm : ∀ j, m.get! j ≠ 0 → ∃ i ∈ List.range (a.size d).toNat,
      j = (c.findRepr (a.lit d i)).toNat ∧ s.value (c.findRepr (a.lit d i)) = 0) :
    (∀ j, (unmarkF c s a d m).get! j = 0) ∧ (unmarkF c s a d m).size = m.size := by
  unfold unmarkF
  refine ⟨fold_zero _ (fun i j => j = (c.findRepr (a.lit d i)).toNat ∧ s.value (c.findRepr (a.lit d i)) = 0)
    (fun m i j hj => ?_) _ _ hm, fold_size _ (fun m i => ?_) _ _⟩
  · dsimp only at hj
    split at hj
    · rename_i hv
      obtain ⟨h1, h2⟩ := set0_nz _ _ _ hj
      exact ⟨h1, fun hz => h2 hz.1.symm⟩
    · rename_i hv
      exact ⟨hj, fun hz => hv (by rw [hz.2]; rfl)⟩
  · dsimp only; split
    · exact ByteArray.size_set!' _ _ _
    · rfl

theorem fsc_eq (c : Closure) (t : Solver) (d : Ref) : c.findSubsumingClause t d =
    match (c.fsLits ({ t with marks := .empty } : Solver) d (t.arena.size d).toNat
      (c.fsMark ({ t with marks := .empty } : Solver) t.arena d t.marks) 0 INVALID_LIT UINT_MAX.toNat).1 with
    | some _ => (true, ({ t with marks := (unmarkF c { t with marks := .empty } t.arena d
        (c.fsMark { t with marks := .empty } t.arena d t.marks)) } : Solver).markClauseAsGarbage d)
    | none => (false, ({ t with marks := (unmarkF c { t with marks := .empty } t.arena d
        (c.fsMark { t with marks := .empty } t.arena d t.marks)) } : Solver).connectLiteral
        (c.fsLits ({ t with marks := .empty } : Solver) d (t.arena.size d).toNat
          (c.fsMark ({ t with marks := .empty } : Solver) t.arena d t.marks) 0 INVALID_LIT UINT_MAX.toNat).2 d) := by
  unfold findSubsumingClause
  dsimp only
  generalize c.fsLits _ _ _ _ 0 INVALID_LIT UINT_MAX.toNat = P
  obtain ⟨a, b⟩ := P
  cases a <;> rfl

/-- The low watch lists during the subsumption loop: large watches of earlier, live candidates. -/
def LW (cands : Array (Ref × UInt32)) (u t : Solver) (i : Nat) : Prop :=
  ∀ l, l < 2 * u.vars.toNat → (t.watches[l]!).data.size ≤ i ∧
    ∀ w ∈ (t.watches[l]!).data.toList, watchIsBinary w = false ∧ (∃ k < i, cands[k]!.1 = watchRef w) ∧
      u.LiveRef (watchRef w)

theorem VR.connect {s1 u t : Solver} (h : VR Φ s1 u t) {l : Lit} (hl : l.toNat < 2 * u.vars.toNat) (d : Ref) :
    VR Φ s1 u (t.connectLiteral l d) := by
  refine ⟨h.inv, h.lvl, h.prop, h.inc, h.cov, h.dk, h.wt, h.ana, h.ar, h.act, h.fx, h.uw, h.uasg, h.uv, ?_, ?_⟩
  · show (t.watches.modify l.toNat _).size = _; rw [Array.size_modify]; exact h.wsz
  · intro j hj
    show (t.watches.modify l.toNat _)[j]! = _
    rw [arr_modify_get!, ite_eq_right (fun e => by omega)]; exact h.whigh j hj

theorem LW.connect {cands : Array (Ref × UInt32)} {u t : Solver} {i : Nat} (hW : LW cands u t i) {l : Lit}
    {d : Ref} (hdi : cands[i]!.1 = d) (hd : u.LiveRef d) (hd31 : d.toNat < 2 ^ 31) :
    LW cands u (t.connectLiteral l d) (i + 1) := by
  intro j hj
  show ((t.watches.modify l.toNat _)[j]!).data.size ≤ _ ∧ ∀ w ∈ ((t.watches.modify l.toNat _)[j]!).data.toList, _
  rw [arr_modify_get!]
  obtain ⟨h1, h2⟩ := hW j hj
  split
  · refine ⟨by show (t.watches[j]!.data.push _).size ≤ _; rw [Array.size_push]; omega, fun w hw => ?_⟩
    have hw' : w ∈ (t.watches[j]!.data.push (largeWatch d)).toList := hw
    rw [Array.toList_push] at hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · obtain ⟨a1, ⟨k, hk, ek⟩, a3⟩ := h2 w hw'
      exact ⟨a1, ⟨k, by omega, ek⟩, a3⟩
    · simp only [List.mem_singleton] at hw'; subst hw'
      rw [watchRef_largeWatch d hd31]
      exact ⟨largeWatch_not_binary d, ⟨i, by omega, hdi⟩, hd⟩
  · refine ⟨by omega, fun w hw => ?_⟩
    obtain ⟨a1, ⟨k, hk, ek⟩, a3⟩ := h2 w hw
    exact ⟨a1, ⟨k, by omega, ek⟩, a3⟩

/-- One step of the subsumption loop: the candidate `d` is subsumed by a connected, live clause
  (and deleted in both states) or connected to its least occurring representative. -/
theorem fsc_step {s0 : Solver} {c : Closure} {s s1 u t : Solver} (h : WI Φ s0 c s) (R : RC Φ s s1)
    (hV : VR Φ s1 u t) (cands : Array (Ref × UInt32)) (i : Nat) (hB : i < 2 ^ 31) {d : Ref}
    (hdi : cands[i]!.1 = d) (hd : u.LiveRef d) (hnt : NT u d) (hdk : ∀ k < i, cands[k]!.1 ≠ d)
    (hW : LW cands u t i) :
    ∃ u', VR Φ s1 u' (c.findSubsumingClause t d).2 ∧ LW cands u' (c.findSubsumingClause t d).2 (i + 1) ∧
      (u' = u ∨ (GFacts u u' d ∧ u' = u.markClauseAsGarbage d)) := by
  have hlay := hV.inv.inv.layout
  have hd31 : d.toNat < 2 ^ 31 := ref_lt31 hlay hd.1
  obtain ⟨hsz3, -, -, -, -, -, -⟩ := hV.inv.inv.ws.live d hd
  have hn0 : 0 < (t.arena.size d).toNat := by rw [hV.ar]; omega
  have hmem : ∀ k, k < (t.arena.size d).toNat → t.arena.lit d k ∈ u.arena.litsL d := fun k hk => by
    rw [← hV.ar]; exact lit_mem_litsL _ _ _ hk
  have hval : ∀ k, k < (t.arena.size d).toNat → s.ValidLit (t.arena.lit d k) := fun k hk =>
    hV.valid R hd (hmem k hk)
  have hus : ∀ l, u.value l = s.value l := fun l => by unfold Solver.value; rw [hV.uasg, R.vals]
  have hvs : ∀ l, ({ t with marks := .empty } : Solver).value l = s.value l := fun l => by
    show t.value l = s.value l; rw [hV.value]; exact hus l
  have hvars : s.vars = u.vars := by rw [hV.uv, R.vars]
  have hlow : ∀ k, k < (t.arena.size d).toNat → (c.findRepr (t.arena.lit d k)).toNat < 2 * u.vars.toNat :=
    fun k hk => by have := validLit_lt (reprValid h (hval k hk)); rw [hvars] at this; exact this
  obtain ⟨FM1, FM2⟩ := fsMark_spec c { t with marks := .empty } t.arena d t.marks
  have hm2 : unmarkF c { t with marks := .empty } t.arena d (c.fsMark { t with marks := .empty } t.arena d t.marks)
      = t.marks := by
    obtain ⟨Z1, Z2⟩ := unmarkF_spec c { t with marks := .empty } t.arena d _ (fun j hj => by
      rcases FM2 j hj with h1 | ⟨k, hk, ej, hf⟩
      · exact absurd (hV.marksZero j) h1
      · refine ⟨k, hk, ej, ?_⟩
        have hk' := List.mem_range.mp hk
        rw [hvs] at hf ⊢
        rw [reprVal h (hval k hk')] at hf ⊢
        have hnt' : vTrue (s.value (t.arena.lit d k)) = false := by rw [← hus]; exact hnt _ (hmem k hk')
        rcases val_dom h.inv.inv.core (t.arena.lit d k) with e | e | e
        · exact e
        · rw [e] at hnt'; exact absurd hnt' (by decide)
        · rw [e] at hf; exact absurd hf (by decide))
    exact ba_eq_zero (Z2.trans FM1) Z1 hV.marksZero
  have hws0 : (({ t with marks := .empty } : Solver).watchesOf
      (c.findRepr (({ t with marks := .empty } : Solver).arena.lit d 0))).size < UINT_MAX.toNat := by
    show (t.watches[(c.findRepr (t.arena.lit d 0)).toNat]!).data.size < _
    have := (hW _ (hlow 0 hn0)).1
    have e : UINT_MAX.toNat = 4294967295 := rfl
    omega
  have FS := fsLits_some c { t with marks := .empty } d (t.arena.size d).toNat
    (c.fsMark { t with marks := .empty } t.arena d t.marks) 0 INVALID_LIT UINT_MAX.toNat
  have FL := fsLits_least c { t with marks := .empty } d (t.arena.size d).toNat
    (c.fsMark { t with marks := .empty } t.arena d t.marks) 0 INVALID_LIT UINT_MAX.toNat (Or.inr ⟨hn0, hws0⟩)
  rw [fsc_eq, hm2]
  have et : ({ t with marks := t.marks } : Solver) = t := rfl
  rw [et]
  generalize c.fsMark { t with marks := .empty } t.arena d t.marks = m1 at FM2 FS FL ⊢
  generalize c.fsLits { t with marks := .empty } d (t.arena.size d).toNat m1 0 INVALID_LIT UINT_MAX.toNat = P
    at FS FL ⊢
  obtain ⟨sub, least⟩ := P
  cases sub with
  | none =>
    dsimp only at FL ⊢
    obtain ⟨j, hj, hl⟩ := FL
    have hl' : least.toNat < 2 * u.vars.toNat := by rw [hl]; exact hlow j hj
    exact ⟨u, hV.connect hl' d, hW.connect hdi hd hd31, Or.inl rfl⟩
  | some e =>
    dsimp only at FS ⊢
    obtain ⟨j, hj, hw⟩ := FS e rfl
    obtain ⟨q, hq, he, hred, hcov⟩ := fsWatches_some c _ _ _ m1 0 e hw
    have hwmem : (({ t with marks := .empty } : Solver).watchesOf
        (c.findRepr (({ t with marks := .empty } : Solver).arena.lit d j))).get! q ∈
        (t.watches[(c.findRepr (t.arena.lit d j)).toNat]!).data.toList := by
      show (t.watches[(c.findRepr (t.arena.lit d j)).toNat]!).data[q]! ∈ _
      rw [getElem!_pos _ q hq]; exact Array.getElem_mem_toList hq
    obtain ⟨-, ⟨k, hk, ek⟩, hle⟩ := (hW _ (hlow j hj)).2 _ hwmem
    rw [← he] at ek hle
    have hne : e ≠ d := fun e' => hdk k hk (ek.trans e')
    have G := garbage_facts hlay hd.1
    obtain ⟨V2, G2, hw2⟩ := hV.garbage hd (fun τ hτ hrd => by
      have hred' : (!u.arena.redundant d && u.arena.redundant e) = false := by rw [← hV.ar]; exact hred
      have hred_e : u.arena.redundant e = false := by rw [hrd] at hred'; simpa using hred'
      have hle' : (u.markClauseAsGarbage d).LiveRef e := (G.live e).mpr ⟨hle, hne⟩
      obtain ⟨x, hx, htx⟩ := hτ.irr _ (Or.inl ⟨e, hle', by rw [G.red e hle.1]; exact hred_e, rfl⟩)
      rw [G.clauseL e hle.1, clauseL_eq_litsL] at hx
      have hxv : s.ValidLit x := hV.valid R hle hx
      rw [← hV.ar] at hx
      obtain ⟨i0, hi0, rfl⟩ := mem_litsL_iff.mp hx
      obtain ⟨hw1, ha1⟩ := mcg_wa u d
      have hnf : vFalse (t.value (t.arena.lit e i0)) = false := by
        cases hf : vFalse (t.value (t.arena.lit e i0))
        · rfl
        · exfalso
          have hF : u.IsFalse (t.arena.lit e i0) := by
            have h' : vFalse (u.value (t.arena.lit e i0)) = true := (hV.value _) ▸ hf
            unfold vFalse at h'; simp only [beq_iff_eq] at h'; exact h'
          have hT := isTrue_not hV.inv.inv.core hF
          have hr : u.RootTrue (NOT (t.arena.lit e i0)) := ⟨hT, RR.lvl0_true hV.inv hV.lvl hT⟩
          have h' := hτ.roots _ ((rootTrue_congr ha1 _).mpr hr)
          rw [hτ.neg, htx] at h'; cases h'
      unfold fsCovered at hcov
      have hcov' := List.all_eq_true.mp hcov i0 (List.mem_range.mpr hi0)
      have hcov'' : (vFalse (t.value (t.arena.lit e i0)) ||
          m1.get! (c.findRepr (t.arena.lit e i0)).toNat != 0) = true := hcov'
      rw [hnf] at hcov''
      have hm : m1.get! (c.findRepr (t.arena.lit e i0)).toNat ≠ 0 := by simpa using hcov''
      rcases FM2 _ hm with h1 | ⟨i1, hi1, e1, -⟩
      · exact absurd (hV.marksZero _) h1
      · have i1' := List.mem_range.mp hi1
        have eq : c.findRepr (t.arena.lit e i0) = c.findRepr (t.arena.lit d i1) := UInt32.toNat_inj.mp e1
        have hτr := fun {x : Lit} (hx : s.ValidLit x) =>
          tauRepr1 h R (hw1.trans hV.uw) (ha1.trans hV.uasg) hτ hx
        refine ⟨t.arena.lit d i1, by rw [clauseL_eq_litsL]; exact hmem i1 i1', ?_⟩
        rw [← hτr (hval i1 i1'), ← eq, hτr hxv]; exact htx)
    refine ⟨_, V2, fun l hl => ?_, Or.inr ⟨G2, rfl⟩⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, uv2, -⟩ := lf_fields G2.lf
    rw [hw2]
    rw [uv2] at hl
    obtain ⟨a1, a2⟩ := hW l hl
    refine ⟨by omega, fun w hw => ?_⟩
    obtain ⟨b1, ⟨k', hk', ek'⟩, b3⟩ := a2 w hw
    exact ⟨b1, ⟨k', by omega, ek'⟩, (G2.live _).mpr ⟨b3, fun e' => hdk k' hk' (ek'.trans e')⟩⟩

theorem cands_ne {cands : Array (Ref × UInt32)} (hnd : (cands.toList.map Prod.fst).Nodup) {k i : Nat}
    (hk : k < cands.size) (hi : i < cands.size) (hne : k ≠ i) : cands[k]!.1 ≠ cands[i]!.1 := by
  intro e
  rw [getElem!_pos cands k hk, getElem!_pos cands i hi] at e
  have hk' : k < (cands.toList.map Prod.fst).length := by simp; exact hk
  have hi' : i < (cands.toList.map Prod.fst).length := by simp; exact hi
  have e' : (cands.toList.map Prod.fst)[k]'hk' = (cands.toList.map Prod.fst)[i]'hi' := by
    simp only [List.getElem_map, Array.getElem_toList]; exact e
  exact hne ((List.Nodup.getElem_inj hnd).mp e')

/-- The subsumption loop. -/
theorem fmLoop_spec {s0 : Solver} {c : Closure} {s s1 : Solver} (h : WI Φ s0 c s) (R : RC Φ s s1)
    (cands : Array (Ref × UInt32)) (hnd : (cands.toList.map Prod.fst).Nodup) (hsz : cands.size ≤ 2 ^ 31) :
    ∀ (i : Nat) (u t : Solver), VR Φ s1 u t → LW cands u t i →
      (∀ k, i ≤ k → k < cands.size → u.LiveRef cands[k]!.1 ∧ NT u cands[k]!.1) →
      ∃ u', VR Φ s1 u' (fmLoop c cands i t) ∧ ∀ l, l < 2 * u'.vars.toNat →
        ∀ w ∈ ((fmLoop c cands i t).watches[l]!).data.toList, watchIsBinary w = false := by
  intro i u t hV hW hc
  rw [fmLoop]
  split
  · rename_i hi
    split
    · exact ⟨u, hV, fun l hl w hw => ((hW l hl).2 w hw).1⟩
    · obtain ⟨hd, hnt⟩ := hc i (Nat.le_refl _) hi
      obtain ⟨u', V', W', hu'⟩ := fsc_step h R hV cands i (by omega) rfl hd hnt
        (fun k hk => cands_ne hnd (by omega) hi (by omega)) hW
      refine fmLoop_spec h R cands hnd hsz (i + 1) u' _ V' W' (fun k hk1 hk2 => ?_)
      obtain ⟨l1, l2⟩ := hc k (by omega) hk2
      rcases hu' with rfl | ⟨G, rfl⟩
      · exact ⟨l1, l2⟩
      · exact ⟨(G.live _).mpr ⟨l1, cands_ne hnd hk2 hi (by omega)⟩, l2.garbage l1.1 G⟩
  · exact ⟨u, hV, fun l hl w hw => ((hW l hl).2 w hw).1⟩
termination_by i => cands.size - i

/-! ### The whole of `forward_subsume_matching_clauses` -/

/-- The dense state after entering dense mode. -/
def S2 (s : Solver) : Solver := { (resetClosure s).flushLargeWatchesIrredundant.2 with watching := false }

/-- The result of the candidate loop. -/
def QC (c : Closure) (s : Solver) : Solver × Array (Ref × UInt32) :=
  fmCands c (c.fmMatchable (S2 s)) (S2 s).lastIrredundant ((S2 s).arena.clauseRefsFrom 0).toList (S2 s) #[]

theorem fsmBody_eq (c : Closure) (s : Solver) : c.fsmBody s =
    ((resetClosure s).flushLargeWatchesIrredundant.1,
      fmLoop c (Radix.radixSortArray32 (fun p => p.2) (QC c s).2) 0 (QC c s).1) := by
  unfold fsmBody QC S2 Solver.enterDenseModeIrr
  dsimp only

/-- The virtual state at the start: the state after `reset_closure` and the state in dense mode. -/
theorem vr_start {s s1 : Solver} (R : RC Φ s s1) :
    VR Φ s1 s1 { s1.flushLargeWatchesIrredundant.2 with watching := false } ∧
    FLSpec s1 s1.flushLargeWatchesIrredundant := by
  have FL := flushLargeWatchesIrredundant_spec R.inv.inv R.inv.marks
  have hact := flushLargeWatchesIrredundant_act s1
  have hfx := flushLargeWatchesIrredundant_fx s1
  refine ⟨?_, FL⟩
  obtain ⟨f1, f2, -, f4, -⟩ := FL
  generalize s1.flushLargeWatchesIrredundant = r at f1 f2 f4 hact hfx
  obtain ⟨irr, r2⟩ := r
  dsimp only at f1 f2 f4 hact hfx ⊢
  have ex : ∀ {α : Type} (g : Solver → α), (∀ x, g (strip x) = g x) → g r2 = g { s1 with watches := r2.watches } :=
    fun g hg => by rw [← hg r2, f1, hg]
  refine ⟨R.inv, R.lvl, R.prop, R.inc, CovRel.refl _, ?_, rfl, ?_, ex (·.arena) (fun _ => rfl), hact, hfx,
    rfl, rfl, rfl, f2, fun l hl => f4 l hl⟩
  · show DK r2 = DK s1
    exact (dk_of_strip f1).trans rfl
  · show r2.analyzed.size = 0
    rw [ex (·.analyzed) (fun _ => rfl)]; exact R.inv.anaEmpty

/-- The final virtual state is the sparse state that the dense state resumes from. -/
theorem dense_out {s s1 u F : Solver} {irr : U32Vec} (R : RC Φ s s1) (hV : VR Φ s1 u F)
    (FL1 : ∀ pr ∈ pairsOf irr, s1.BinWatched pr.1 pr.2 ∧ s1.value pr.1 = 0 ∧ s1.value pr.2 = 0 ∧ pr.1 < pr.2)
    (FL2 : ∀ a b, a.toNat < 2 * s1.vars.toNat → s1.BinWatched a b → s1.value a = 0 → s1.value b = 0 → a < b →
      (a, b) ∈ pairsOf irr)
    (hlow : ∀ l, l < 2 * u.vars.toNat → ∀ w ∈ (F.watches[l]!).data.toList, watchIsBinary w = false) :
    DenseOut { u with analyzed := F.analyzed } F irr ∧ SearchInv Φ { u with analyzed := F.analyzed } ∧
      IMono u { u with analyzed := F.analyzed } := by
  have hsf : SFr ({ u with analyzed := F.analyzed } : Solver) u :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hV.inv.anaEmpty]; exact hV.ana⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  have hbw : ∀ a b, ({ u with analyzed := F.analyzed } : Solver).BinWatched a b ↔ s1.BinWatched a b := by
    intro a b
    show WEntry.bin b ∈ parseWatches (u.watches[a.toNat]!).data.toList ↔
      WEntry.bin b ∈ parseWatches (s1.watches[a.toNat]!).data.toList
    rw [hV.uw]
  have hvl : ∀ l, ({ u with analyzed := F.analyzed } : Solver).value l = s1.value l := fun l => by
    show u.asg.values.get! l.toNat = s1.asg.values.get! l.toNat; rw [hV.uasg]
  refine ⟨⟨?_, ?_, fun x _ hg1 hg0 => ?_, hV.wsz, hlow, hV.whigh, fun pr hpr => ?_, fun a b hab ha hb hlt => ?_,
    hV.act, hV.fx⟩, hsf.searchInv hV.inv, hsf.imono⟩
  · have e1 : stripX F = { DK F with analyzed := F.analyzed, watching := F.watching } := rfl
    rw [e1, hV.dk, hV.wt, hV.asg]
    rfl
  · show GSet u.arena F.arena
    rw [hV.ar]; exact GSet.refl _
  · have hg0' : u.arena.garbage x = false := hg0
    rw [hV.ar, hg0'] at hg1; cases hg1
  · obtain ⟨g1, g2, g3, -⟩ := FL1 pr hpr
    exact ⟨(hbw _ _).mpr g1, by rw [hvl]; exact g2, by rw [hvl]; exact g3⟩
  · have hab' := (hbw a b).mp hab
    have hv := (R.inv.inv.ws.bin a b hab').2.1
    rw [hvl] at ha hb
    exact FL2 a b (validLit_lt hv) hab' ha hb hlt

/-- `forward_subsume_matching_clauses` before resuming sparse mode. -/
theorem body_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) :
    ∃ u', DenseOut u' (c.fsmBody s).2 (c.fsmBody s).1 ∧ SearchInv Φ u' ∧ u'.inconsistent = false ∧
      u'.level = 0 ∧ u'.propagate = u'.trailL.length ∧ u'.asg.unflushed = 0 ∧ Cont Φ s Φ u' := by
  have R := rc_spec h.inv h.lvl h.prop h.inc
  obtain ⟨V2, FL⟩ := vr_start R
  obtain ⟨-, -, FL3, -, -, FL1, FL2⟩ := FL
  rw [fsmBody_eq]
  dsimp only
  have hlay := R.inv.inv.layout
  have hL : ((S2 s).arena.clauseRefsFrom 0).toList = (resetClosure s).arena.chain 0 (resetClosure s).arena.sizeWards := by
    have har : (S2 s).arena = (resetClosure s).arena := V2.ar
    rw [har, Arena.clauseRefsFrom_eq0 hlay]
  have hlen : (((S2 s).arena.clauseRefsFrom 0).toList).length ≤ 2 ^ 31 := by
    rw [hL]
    have := (Arena.layoutFrom_iff.mp hlay.chain).length_le
    have := hlay.bound
    simp at *; omega
  obtain ⟨u3, V3, W3, nd3, lv3, sz3⟩ := fmCands_spec h R (c.fmMatchable (S2 s)) (S2 s).lastIrredundant (S2 s).watches
    (((S2 s).arena.clauseRefsFrom 0).toList).length ((S2 s).arena.clauseRefsFrom 0).toList (resetClosure s) (S2 s) #[]
    V2 rfl (by rw [hL]; exact Solver.schedLayout_nodup hlay) (fun r hr => by rw [hL] at hr; exact hr)
    (fun p hp => by simp at hp) (by simp) (fun p hp => by simp at hp) (by simp)
  have hQ : fmCands c (c.fmMatchable (S2 s)) (S2 s).lastIrredundant ((S2 s).arena.clauseRefsFrom 0).toList (S2 s) #[] =
    QC c s := rfl
  rw [hQ] at V3 W3 nd3 lv3 sz3
  generalize QC c s = Q at V3 W3 nd3 lv3 sz3 ⊢
  obtain ⟨t3, cands⟩ := Q
  dsimp only at V3 W3 nd3 lv3 sz3 ⊢
  have hperm := Radix.radixSortArray32_perm (fun p : Ref × UInt32 => p.2) cands
  generalize Radix.radixSortArray32 (fun p : Ref × UInt32 => p.2) cands = cs at hperm ⊢
  have hcsz : cs.size = cands.size := by
    have := hperm.length_eq; simpa using this
  have hnd : (cs.toList.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mpr nd3
  have hW0 : LW cs u3 t3 0 := by
    intro l hl
    have hl' : l < 2 * (resetClosure s).vars.toNat := by rw [← V3.uv]; exact hl
    have h0 : (t3.watches[l]!).data.size = 0 := by
      rw [W3]; exact FL3 l hl'
    refine ⟨by omega, fun w hw => ?_⟩
    have : (t3.watches[l]!).data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    rw [this] at hw; cases hw
  obtain ⟨u4, V4, wl4⟩ := fmLoop_spec h R cs hnd (by omega) 0 u3 t3 V3 hW0 (fun k _ hk => by
    have hm : cs[k]! ∈ cs.toList := by rw [getElem!_pos cs k hk]; exact Array.getElem_mem_toList hk
    exact lv3 _ (hperm.subset hm))
  obtain ⟨D, S, M⟩ := dense_out R V4 FL1 FL2 wl4
  refine ⟨_, D, S, V4.inc, V4.lvl, ?_, ?_, R.cont.trans ⟨id, V4.cov.trans (M.cov S.inv.core)⟩⟩
  · show u4.propagate = u4.trailL.length; exact V4.prop
  · show u4.asg.unflushed = 0; rw [V4.uasg]; exact R.unfl

end CFsm

/-- `forward_subsume_matching_clauses`. -/
theorem fsm_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) :
    c.FsmPre s ∧ ∀ hp, FinOK Φ s0 (c.forwardSubsumeMatchingClauses s hp) := by
  obtain ⟨u', D, S, hi, h0, hp, hu, hc⟩ := CFsm.body_spec h
  obtain ⟨P, Q⟩ := resumeR_spec S hi h0 hp D
  refine ⟨P, fun hP => ?_⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, -, -, -, q10, -⟩ := Q hP
  show FinOK Φ s0 ((c.fsmBody s).2.resumeSparseMode (c.fsmBody s).1 hP)
  exact ⟨⟨fun e => (by rw [q3] at e; cases e), fun _ => ⟨q1, h.cont.trans (hc.trans (q2.cont q1.inv.core)), q4, q5,
    q6 hu⟩⟩, fun _ _ => q10⟩

/-- `reset_closure`. -/
theorem resetClosure_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WO Φ s0 c s)
    (hl : s.inconsistent = false → LcwOK s) : FinOK Φ s0 (resetClosure s) := by
  cases hi : s.inconsistent
  · have hw := h.2 hi
    have R := CFsm.rc_spec hw.inv hw.lvl hw.prop hi
    refine ⟨⟨fun e => (by rw [R.inc] at e; cases e), fun _ => ⟨R.inv, hw.cont.trans R.cont, R.lvl, R.prop, R.unfl⟩⟩,
      fun _ => R.lcwOK (hl hi)⟩
  · have e : resetClosure s = s := by unfold resetClosure; rw [hi]; rfl
    rw [e]
    obtain ⟨h1, h2, -⟩ := h.1 hi
    exact ⟨⟨fun _ => ⟨h1, h2⟩, fun e' => (by rw [hi] at e'; cases e')⟩, fun e' => (by rw [hi] at e'; cases e')⟩

end Closure
end LeanKissat
