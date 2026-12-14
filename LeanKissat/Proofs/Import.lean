import LeanKissat.Proofs.Final

/-!
# Initialization (`kissat_init`, `kissat_reserve`) and clause addition (`kissat_add`)
-/

namespace LeanKissat
namespace Solver
open Std.Sat

/-- A solver with `n` variables, no clauses and no assignments. -/
structure Fresh (s : Solver) : Prop where
  small : s.vars.toNat < 2 ^ 30
  values : ∀ j, s.asg.values.get! j = 0
  valuesSize : 2 * s.vars.toNat ≤ s.asg.values.size
  trail : s.asg.trail.size = 0
  aLevel : s.vars.toNat ≤ s.asg.aLevel.size
  aReason : s.vars.toNat ≤ s.asg.aReason.size
  aBits : ∀ j, s.asg.aBits.get! j = 0
  aBitsSize : s.vars.toNat ≤ s.asg.aBits.size
  unassigned : s.asg.unassigned.toNat = s.vars.toNat
  arena : s.arena.words.size = 0
  watches : ∀ j : Nat, ((s.watches[j]! : WVec)).data.size = 0
  watchesSize : 2 * s.vars.toNat ≤ s.watches.size
  delayed : s.delayed.size = 0
  level : s.level = 0
  frameTrail : s.frameTrail.size = 1
  frameDecision : s.frameDecision.size = 1
  propagate : s.propagate = 0
  unflushed : s.asg.unflushed = 0
  ext0 : s.extend = #[] ∧ s.extended = false ∧ s.etrail.size = 0 ∧ (∀ i, s.eliminated.get! i = 0) ∧
    s.eliminated.size = 0
  frameUsed : s.frameUsed.size = 1
  usedZero : ∀ j, s.frameUsed.get! j = 0
  levels : s.levels.size = 0
  tsz : s.asg.aLevel.size ≤ s.asg.aTrail.size
  shrinkable : s.shrinkable.size = 0
  analyzed : s.analyzed.size = 0

theorem Fresh.entries {s : Solver} (h : s.Fresh) (l : Lit) : s.entries l = [] := by
  unfold Solver.entries watchesOf
  have := h.watches l.toNat
  have e : ((s.watches[l.toNat]! : WVec)).data.toList = [] := by
    apply List.eq_nil_of_length_eq_zero; simpa using this
  rw [e]; rfl

theorem Fresh.refsL {s : Solver} (h : s.Fresh) : s.refsL = [] := by
  unfold Solver.refsL
  have : s.arena.sizeWards = 0 := by unfold Arena.sizeWards; rw [h.arena]
  rw [this]; rfl

theorem Fresh.not_inDB {s : Solver} (h : s.Fresh) (c : List Lit) : ¬ s.InDB c := by
  rintro (⟨r, ⟨hr, _⟩, _⟩ | ⟨a, b, hab, _⟩)
  · rw [h.refsL] at hr; simp at hr
  · unfold BinWatched at hab; rw [h.entries] at hab; simp at hab

theorem Fresh.not_true {s : Solver} (h : s.Fresh) (l : Lit) : ¬ s.IsTrue l := by
  unfold IsTrue; rw [h.values]; decide

theorem Fresh.not_false {s : Solver} (h : s.Fresh) (l : Lit) : ¬ s.IsFalse l := by
  unfold IsFalse; rw [h.values]; decide

theorem Fresh.trailL {s : Solver} (h : s.Fresh) : s.trailL = [] := by
  apply List.eq_nil_of_length_eq_zero; rw [length_trailL, h.trail]

theorem Fresh.framesL {s : Solver} (h : s.Fresh) : s.framesL = [] := by
  unfold Solver.framesL
  apply List.eq_nil_of_length_eq_zero
  simp [h.frameTrail]

theorem Fresh.sinv {Φ : (Nat → Bool) → Prop} {s : Solver} (h : s.Fresh) :
    SInv Φ s := by
  have hT := h.not_true
  have hF := h.not_false
  have hTr := h.trailL
  have hFr := h.framesL
  refine ⟨⟨fun l => ⟨⟨fun e => absurd e (hT _), fun e => absurd e (hF _)⟩, fun ⟨e, _⟩ => hT _ e⟩,
      fun l e => absurd e (hT l), fun l hl => by rw [hTr] at hl; simp at hl, fun l => by
        unfold lvl; rw [IDX_NOT], ⟨h.valuesSize, h.aLevel⟩, fun j => Or.inl (h.values j)⟩,
    ⟨fun l e => absurd e (hT l), fun p l hp => by rw [hTr] at hp; simp at hp, by rw [hFr]; simp,
      by rw [hFr, h.level]; rfl, fun f hf => by rw [hFr] at hf; simp at hf,
      by rw [hTr, h.propagate]; exact Nat.le_refl _, by rw [hFr]; simp, fun f hf => by rw [hFr] at hf; simp at hf,
      by rw [h.frameTrail]; exact Nat.le_refl _, by rw [h.frameDecision, h.frameTrail],
      ⟨fun l e => absurd e (hT l), fun L h0 hL => absurd hL (by rw [h.level]; simp; omega)⟩,
      by rw [h.frameUsed, h.frameTrail], fun v hv => absurd (h.usedZero v) hv,
      ⟨h.tsz, fun p l hp => by rw [hTr] at hp; simp at hp⟩⟩,
    ⟨fun l => by unfold watchesOf; have := h.watches l.toNat
                 rw [show ((s.watches[l.toNat]! : WVec)).data.toList = [] from
                   List.eq_nil_of_length_eq_zero (by simpa using this)]; trivial,
      fun l b r hm => by rw [h.entries] at hm; simp at hm,
      fun r hr => by rw [LiveRef, h.refsL] at hr; simp at hr,
      fun a b hab => by unfold BinWatched at hab; rw [h.entries] at hab; simp at hab,
      h.delayed, h.watchesSize, h.small, fun a b => by rw [h.entries, h.entries]; rfl,
      fun l _ => h.entries l⟩,
    ⟨by
      have e : s.arena.sizeWards = 0 := by unfold Arena.sizeWards; rw [h.arena]
      rw [e]; show Arena.LayoutFrom s.arena 0 []; unfold Arena.LayoutFrom; rw [e]; rfl, by
      unfold Arena.sizeWards; rw [h.arena], by unfold Arena.sizeWards; rw [h.arena]; simp⟩,
    fun l e => absurd e (hT l), fun l e => absurd e (hT l),
    ⟨h.aReason, h.aBitsSize, fun j _ => h.values j, by rw [hTr]; simp,
      by rw [ufCount_iff, hTr, h.unflushed]; rfl⟩,
    fun c hc => absurd hc (h.not_inDB c), fun l e => absurd e (hT l)⟩

end Solver

theorem ByteArray.get!_push (b : ByteArray) (v : UInt8) (j : Nat) :
    (b.push v).get! j = if j < b.size then b.get! j else if j = b.size then v else 0 := by
  cases b with
  | mk data =>
    show (data.push v)[j]! = if j < data.size then data[j]! else if j = data.size then v else 0
    by_cases hj : j < data.size
    · simp [hj, Array.getElem_push, show j < data.size + 1 by omega]
    · by_cases he : j = data.size
      · subst he; simp
      · have : ¬ j < data.size + 1 := by omega
        simp [hj, he, this]; rfl

namespace Solver

theorem growBytes_size (b : ByteArray) (n : Nat) : (growBytes b n).size = max b.size n := by
  fun_induction growBytes b n with
  | case1 b h ih => rw [ih]; simp [ByteArray.size_push]; omega
  | case2 b h => omega

theorem growBytes_zero (b : ByteArray) (n : Nat) (h : ∀ j, b.get! j = 0) : ∀ j, (growBytes b n).get! j = 0 := by
  fun_induction growBytes b n with
  | case1 b hb ih =>
    apply ih; intro j; rw [ByteArray.get!_push]; split
    · exact h j
    · split <;> rfl
  | case2 b hb => exact h

theorem growBytes_get (b : ByteArray) (n : Nat) (j : Nat) :
    (growBytes b n).get! j = if j < b.size then b.get! j else 0 := by
  fun_induction growBytes b n with
  | case1 b hb ih =>
    rw [ih, ByteArray.get!_push]; simp only [ByteArray.size_push]
    by_cases h1 : j < b.size
    · simp [h1, show j < b.size + 1 by omega]
    · by_cases h2 : j = b.size
      · subst h2; simp
      · simp [h1, show ¬ j < b.size + 1 by omega]
  | case2 b hb =>
    split
    · rfl
    · exact ByteArray.get!_oob _ _ ‹_›

theorem growU32_size (a : U32Vec) (n : Nat) (v : UInt32) : (growU32 a n v).size = max a.size n := by
  fun_induction growU32 a n v with
  | case1 a h ih => rw [ih]; simp [U32Vec.size_push]; omega
  | case2 a h => omega

theorem growU32_get (a : U32Vec) (n : Nat) (v : UInt32) (j : Nat) :
    (growU32 a n v).get! j = if j < a.size then a.get! j else if j < n then v else 0 := by
  fun_induction growU32 a n v with
  | case1 a h ih =>
    rw [ih, U32Vec.get!_push]; simp only [U32Vec.size_push]
    by_cases h1 : j < a.size
    · simp [h1, show j < a.size + 1 by omega]
    · by_cases h2 : j = a.size
      · subst h2; simp [h]
      · simp [h1, show ¬ j < a.size + 1 by omega]
  | case2 a h =>
    by_cases h1 : j < a.size
    · simp [h1]
    · simp [h1, show ¬ j < n by omega, U32Vec.get!_eq]

/-- The import functions only touch the import/export maps, `vars` and statistics. -/
structure IFr (t s : Solver) : Prop where
  asg : t.asg = s.asg
  arena : t.arena = s.arena
  watches : t.watches = s.watches
  delayed : t.delayed = s.delayed
  level : t.level = s.level
  frameTrail : t.frameTrail = s.frameTrail
  frameDecision : t.frameDecision = s.frameDecision
  propagate : t.propagate = s.propagate
  options : t.options = s.options
  clause : t.clause = s.clause
  marks : t.marks = s.marks
  inconsistent : t.inconsistent = s.inconsistent
  watching : t.watching = s.watching
  flags : t.flags = s.flags
  size : t.size = s.size
  probing : t.probing = s.probing
  stable : t.stable = s.stable
  cs : t.clauseSatisfied = s.clauseSatisfied
  ct : t.clauseTrivial = s.clauseTrivial
  csh : t.clauseShrink = s.clauseShrink
  overflowed : t.overflowed = s.overflowed
  outOfResources : t.outOfResources = s.outOfResources
  notPorted : t.notPorted = s.notPorted
  ll : t.lastLearned = s.lastLearned
  queue : t.queue = s.queue
  scores : t.scores = s.scores
  extend : t.extend = s.extend
  extended : t.extended = s.extended
  eliminated : t.eliminated = s.eliminated
  etrail : t.etrail = s.etrail
  fr : t.firstReducible = s.firstReducible
  frameUsed : t.frameUsed = s.frameUsed
  levels : t.levels = s.levels
  shrinkable : t.shrinkable = s.shrinkable
  analyzed : t.analyzed = s.analyzed

theorem IFr.refl (s : Solver) : IFr s s := by constructor <;> rfl
theorem IFr.trans {a b c : Solver} (h1 : IFr a b) (h2 : IFr b c) : IFr a c :=
  ⟨h1.asg.trans h2.asg, h1.arena.trans h2.arena, h1.watches.trans h2.watches, h1.delayed.trans h2.delayed,
   h1.level.trans h2.level, h1.frameTrail.trans h2.frameTrail, h1.frameDecision.trans h2.frameDecision,
   h1.propagate.trans h2.propagate,
   h1.options.trans h2.options, h1.clause.trans h2.clause, h1.marks.trans h2.marks,
   h1.inconsistent.trans h2.inconsistent, h1.watching.trans h2.watching, h1.flags.trans h2.flags,
   h1.size.trans h2.size, h1.probing.trans h2.probing, h1.stable.trans h2.stable, h1.cs.trans h2.cs,
   h1.ct.trans h2.ct, h1.csh.trans h2.csh, h1.overflowed.trans h2.overflowed,
   h1.outOfResources.trans h2.outOfResources, h1.notPorted.trans h2.notPorted, h1.ll.trans h2.ll,
   h1.queue.trans h2.queue, h1.scores.trans h2.scores, h1.extend.trans h2.extend, h1.extended.trans h2.extended,
 h1.eliminated.trans h2.eliminated, h1.etrail.trans h2.etrail, h1.fr.trans h2.fr,
 h1.frameUsed.trans h2.frameUsed, h1.levels.trans h2.levels, h1.shrinkable.trans h2.shrinkable, h1.analyzed.trans h2.analyzed⟩

macro "ifr_rfl" : tactic => `(tactic| (constructor <;> rfl))

theorem enlargeVariables_noinc (s : Solver) (h1 : s.vars < s.vars + 1) (h2 : (s.vars + 1).toNat ≤ s.size.toNat) :
    s.enlargeVariables (s.vars + 1) = { s with vars := s.vars + 1 } := by
  unfold enlargeVariables
  have h1' := UInt32.lt_iff_toNat_lt.mp h1
  rw [ite_eq_right (by simp only [ge_iff_le, UInt32.le_iff_toNat_le]; omega)]
  dsimp only
  rw [ite_eq_right (by omega)]

/-- Importing the next external variable `e = vars + 1` (its entry is new). -/
theorem importLiteralAux_next (s : Solver) (e : Nat) (hsz : s.importLit.size = e) (hbs : s.importBits.size = e)
    (hv : s.vars.toNat + 1 = e) (hsize : e ≤ s.size.toNat) (he : e < 2 ^ 31) :
    (s.importLiteralAux (e : Int) false).1 = 2 * s.vars ∧
    (s.importLiteralAux (e : Int) false).2.vars = s.vars + 1 ∧
    (s.importLiteralAux (e : Int) false).2.importLit = (growU32 s.importLit (e + 1)).set! e (2 * s.vars) ∧
    (s.importLiteralAux (e : Int) false).2.importBits =
      (growBytes s.importBits (e + 1)).set! e ImportBits.imported ∧
    IFr (s.importLiteralAux (e : Int) false).2 s ∧
    (s.importLiteralAux (e : Int) false).2.exportMap =
      (growU32 s.exportMap (s.vars.toNat + 1)).set! s.vars.toNat (UInt32.ofNat e) := by
  have hn : (e : Int).natAbs = e := by omega
  unfold importLiteralAux
  simp only [hn]
  have hA : s.adjustImports e = { s with importLit := growU32 s.importLit (e + 1), importBits := growBytes s.importBits (e + 1) } := by
    unfold adjustImports; rw [ite_eq_right (by omega)]
  rw [hA]
  have hb0 : (growBytes s.importBits (e + 1)).get! e = 0 := by
    rw [growBytes_get, ite_eq_right (by omega)]
  generalize hs1 : ({ s with importLit := growU32 s.importLit (e + 1), importBits := growBytes s.importBits (e + 1) } : Solver) = s1
  have e1 : s1.importBitsAt e = 0 := by rw [← hs1]; exact hb0
  have s1v : s1.vars = s.vars := by rw [← hs1]
  have s1s : s1.size = s.size := by rw [← hs1]
  have s1il : s1.importLit = growU32 s.importLit (e + 1) := by rw [← hs1]
  have s1ib : s1.importBits = growBytes s.importBits (e + 1) := by rw [← hs1]
  have fr1 : IFr s1 s := by rw [← hs1]; ifr_rfl
  simp only [e1, UInt8.zero_and, bne_self_eq_false, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  have hneg : ¬ ((e : Int) < 0) := by omega
  simp only [hneg, ite_false]
  unfold adjustExports
  dsimp only
  have hlt : s1.vars < s1.vars + 1 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, s1v]; simp; omega
  have hle : (s1.vars + 1).toNat ≤ s1.size.toNat := by
    rw [UInt32.toNat_add, s1s, s1v]; simp; omega
  rw [enlargeVariables_noinc s1 hlt hle]
  have hil : ((growU32 s.importLit (e + 1)).set! e (2 * s.vars)).get! e = 2 * s.vars := by
    rw [U32Vec.get!_set!]; simp [growU32_size]; omega
  simp only [Bool.false_eq_true, ite_false]
  have s1e : s1.exportMap = s.exportMap := by rw [← hs1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s1v, s1il, hil]
  · simp only [s1v]
  · simp only [s1v, s1il]
  · simp only [s1ib]; simp [ImportBits.imported]
  · exact (show IFr _ s1 by ifr_rfl).trans fr1
  · simp only [s1v, s1e]

/-- The import maps after importing the external variables `1..k`. -/
def ImpMap (s : Solver) (k : Nat) : Prop :=
  (k = 0 → s.importLit.size = 0 ∧ s.importBits.size = 0) ∧
  (0 < k → s.importLit.size = k + 1 ∧ s.importBits.size = k + 1 ∧ s.importBits.get! 0 = 0) ∧
  (∀ e, 1 ≤ e → e ≤ k → s.importLit.get! e = 2 * UInt32.ofNat (e - 1) ∧ s.importBits.get! e = ImportBits.imported) ∧
  (∀ v, v < k → s.exportMap.get! v = UInt32.ofNat (v + 1)) ∧ s.exportMap.size = k

theorem importLiteral_next (s : Solver) (k : Nat) (hm : ImpMap s k) (hv : s.vars.toNat = k)
    (hsize : k + 1 ≤ s.size.toNat) (ht : s.options.tumble = 0) (hk : k + 1 < 2 ^ 31) :
    ImpMap (s.importLiteral ((k + 1 : Nat) : Int)).2 (k + 1) ∧
    (s.importLiteral ((k + 1 : Nat) : Int)).2.vars.toNat = k + 1 ∧ IFr (s.importLiteral ((k + 1 : Nat) : Int)).2 s := by
  obtain ⟨h0, hpos, hent, hex, hesz⟩ := hm
  have hn : ((k + 1 : Nat) : Int).natAbs = k + 1 := by omega
  -- the state handed to `importUpTo`, with maps of size `k + 1`
  have key : ∀ u : Solver, u.importLit.size = k + 1 → u.importBits.size = k + 1 → u.importBits.get! 0 = 0 →
      u.vars = s.vars → u.size = s.size → IFr u s →
      (∀ e, 1 ≤ e → e ≤ k → u.importLit.get! e = 2 * UInt32.ofNat (e - 1) ∧ u.importBits.get! e = ImportBits.imported) →
      (∀ v, v < k → u.exportMap.get! v = UInt32.ofNat (v + 1)) → u.exportMap.size = k →
      ImpMap (importUpTo u (k + 1) (k + 1) 0).2 (k + 1) ∧ (importUpTo u (k + 1) (k + 1) 0).2.vars.toNat = k + 1 ∧
      IFr (importUpTo u (k + 1) (k + 1) 0).2 s := by
    intro u h1 h2 h0' h3 h4 h5 h6 h7 h8
    rw [importUpTo, dite_eq_left (Nat.le_refl _)]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := importLiteralAux_next u (k + 1) h1 h2 (by rw [h3, hv]) (by rw [h4]; exact hsize) hk
    generalize u.importLiteralAux ((k + 1 : Nat) : Int) false = R at a1 a2 a3 a4 a5 a6
    obtain ⟨il, w⟩ := R
    dsimp only at a1 a2 a3 a4 a5 a6 ⊢
    rw [importUpTo, dite_eq_right (by omega)]
    dsimp only
    have hvars : w.vars.toNat = k + 1 := by rw [a2, UInt32.toNat_add, h3, hv]; simp; omega
    have huv : u.vars.toNat = k := by rw [h3, hv]
    refine ⟨⟨fun e => by omega, fun _ => ⟨by rw [a3]; simp [growU32_size]; omega,
      by rw [a4]; simp [growBytes_size]; omega, by
        rw [a4, ByteArray.get!_set!_ne _ _ _ _ (by omega), growBytes_get]; split
        · exact h0'
        · rfl⟩, fun e he1 he2 => ?_, fun v hv' => ?_, by rw [a6, huv]; simp [growU32_size, h8]⟩, hvars, a5.trans h5⟩
    rotate_left
    · rw [a6, huv]
      by_cases ev : v = k
      · subst ev; rw [U32Vec.get!_set!_self]; rw [growU32_size]; omega
      · have hvk : v < k := by omega
        have g := h7 v hvk
        have hlt : v < u.exportMap.size := by
          apply Classical.byContradiction; intro hc
          rw [U32Vec.get!_eq, dite_eq_right hc] at g
          have : (UInt32.ofNat (v + 1)).toNat = v + 1 := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
          rw [← g] at this; simp at this
        rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm ev), growU32_get, ite_eq_left hlt, g]
    rw [a3, a4]
    by_cases ee : e = k + 1
    · subst ee
      constructor
      · have hsv : s.vars = UInt32.ofNat k := by apply UInt32.toNat_inj.mp; simp; omega
        rw [U32Vec.get!_set!]; simp only [growU32_size]
        rw [ite_eq_left (by simp; omega), h3, hsv]; simp
      · rw [ByteArray.get!_set!]; simp [growBytes_size, h2]
    · have he3 : e ≤ k := by omega
      obtain ⟨g1, g2⟩ := h6 e he1 he3
      constructor
      · rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm ee), growU32_get, ite_eq_left (by omega), g1]
      · rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ee), growBytes_get, ite_eq_left (by omega), g2]
  unfold importLiteral
  rw [ite_eq_right (by simp [ht]), hn]
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨z1, z2⟩ := h0 rfl
    rw [ite_eq_right (by omega)]
    simp only [z1, beq_self_eq_true, ite_true]
    have hA : s.adjustImports 0 = { s with importLit := growU32 s.importLit 1, importBits := growBytes s.importBits 1 } := by
      unfold adjustImports; rw [ite_eq_right (by omega)]
    rw [hA]
    have := key { s with importLit := growU32 s.importLit 1, importBits := growBytes s.importBits 1 }
      (by simp [growU32_size, z1]) (by simp [growBytes_size, z2])
      (by show (growBytes s.importBits 1).get! 0 = 0; rw [growBytes_get, z2]; rfl) rfl rfl (by ifr_rfl)
      (fun e h1 h2 => by omega) (fun v hv => by omega) hesz
    simpa using this
  · obtain ⟨z1, z2, z3⟩ := hpos (by omega)
    rw [ite_eq_right (by omega)]
    simp only [z1, show (k + 1 == 0) = false by simp, Bool.false_eq_true, ite_false]
    have := key s z1 z2 z3 rfl rfl (IFr.refl _) hent hex hesz
    simpa using this

theorem reserveImport_spec (n : Nat) (hn : n < 2 ^ 30) : ∀ (s : Solver) (idx : Nat), 1 ≤ idx → idx ≤ n + 1 →
    ImpMap s (idx - 1) → s.vars.toNat = idx - 1 → n ≤ s.size.toNat → s.options.tumble = 0 →
    ImpMap (s.reserveImport idx n) n ∧ (s.reserveImport idx n).vars.toNat = n ∧ IFr (s.reserveImport idx n) s := by
  intro s idx
  fun_induction reserveImport s idx n with
  | case1 s idx h ih =>
    intro h1 h2 hm hv hsz ht
    have k1 : idx - 1 + 1 = idx := by omega
    obtain ⟨m1, m2, m3⟩ := importLiteral_next s (idx - 1) hm hv (by omega) ht (by omega)
    rw [k1] at m1 m2 m3
    obtain ⟨r1, r2, r3⟩ := ih (by omega) (by omega) (by simpa using m1) (by rw [m2]; omega)
      (by rw [m3.size]; exact hsz) (by rw [m3.options]; exact ht)
    exact ⟨r1, r2, r3.trans m3⟩
  | case2 s idx h =>
    intro h1 h2 hm hv _ _
    have : idx = n + 1 := by omega
    subst this
    exact ⟨by simpa using hm, by rw [hv]; simp, IFr.refl _⟩

/-- Activation only touches the flags, counters, heuristics and `unassigned`. -/
structure AFr (t s : Solver) : Prop where
  values : t.asg.values = s.asg.values
  trail : t.asg.trail = s.asg.trail
  aLevel : t.asg.aLevel = s.asg.aLevel
  aReason : t.asg.aReason = s.asg.aReason
  aBits : t.asg.aBits = s.asg.aBits
  arena : t.arena = s.arena
  watches : t.watches = s.watches
  delayed : t.delayed = s.delayed
  vars : t.vars = s.vars
  level : t.level = s.level
  frameTrail : t.frameTrail = s.frameTrail
  frameDecision : t.frameDecision = s.frameDecision
  propagate : t.propagate = s.propagate
  options : t.options = s.options
  clause : t.clause = s.clause
  marks : t.marks = s.marks
  inconsistent : t.inconsistent = s.inconsistent
  watching : t.watching = s.watching
  importLit : t.importLit = s.importLit
  importBits : t.importBits = s.importBits
  stable : t.stable = s.stable
  cs : t.clauseSatisfied = s.clauseSatisfied
  ct : t.clauseTrivial = s.clauseTrivial
  csh : t.clauseShrink = s.clauseShrink
  overflowed : t.overflowed = s.overflowed
  outOfResources : t.outOfResources = s.outOfResources
  notPorted : t.notPorted = s.notPorted
  probing : t.probing = s.probing
  ll : t.lastLearned = s.lastLearned
  unflushed : t.asg.unflushed = s.asg.unflushed
  exportMap : t.exportMap = s.exportMap
  extend : t.extend = s.extend
  extended : t.extended = s.extended
  eliminated : t.eliminated = s.eliminated
  etrail : t.etrail = s.etrail
  li : LKey t = LKey s
  frameUsed : t.frameUsed = s.frameUsed
  levels : t.levels = s.levels
  aTrail : t.asg.aTrail = s.asg.aTrail
  shrinkable : t.shrinkable = s.shrinkable
  analyzed : t.analyzed = s.analyzed

theorem AFr.refl (s : Solver) : AFr s s := by constructor <;> rfl
theorem AFr.trans {a b c : Solver} (h1 : AFr a b) (h2 : AFr b c) : AFr a c :=
  ⟨h1.values.trans h2.values, h1.trail.trans h2.trail, h1.aLevel.trans h2.aLevel, h1.aReason.trans h2.aReason,
   h1.aBits.trans h2.aBits, h1.arena.trans h2.arena, h1.watches.trans h2.watches, h1.delayed.trans h2.delayed,
   h1.vars.trans h2.vars, h1.level.trans h2.level, h1.frameTrail.trans h2.frameTrail,
   h1.frameDecision.trans h2.frameDecision,
   h1.propagate.trans h2.propagate, h1.options.trans h2.options, h1.clause.trans h2.clause,
   h1.marks.trans h2.marks, h1.inconsistent.trans h2.inconsistent, h1.watching.trans h2.watching,
   h1.importLit.trans h2.importLit, h1.importBits.trans h2.importBits, h1.stable.trans h2.stable,
   h1.cs.trans h2.cs, h1.ct.trans h2.ct, h1.csh.trans h2.csh, h1.overflowed.trans h2.overflowed,
   h1.outOfResources.trans h2.outOfResources, h1.notPorted.trans h2.notPorted, h1.probing.trans h2.probing,
   h1.ll.trans h2.ll, h1.unflushed.trans h2.unflushed, h1.exportMap.trans h2.exportMap, h1.extend.trans h2.extend,
   h1.extended.trans h2.extended, h1.eliminated.trans h2.eliminated, h1.etrail.trans h2.etrail, h1.li.trans h2.li,
   h1.frameUsed.trans h2.frameUsed, h1.levels.trans h2.levels, h1.aTrail.trans h2.aTrail, h1.shrinkable.trans h2.shrinkable, h1.analyzed.trans h2.analyzed⟩

macro "afr_rfl" : tactic => `(tactic| (constructor <;> rfl))

theorem markRemovedLiteral_flags (s : Solver) (lit : Lit) :
    AFr (s.markRemovedLiteral lit) s ∧ (s.markRemovedLiteral lit).asg.unassigned = s.asg.unassigned ∧
    (∀ j, j ≠ (IDX lit).toNat → (s.markRemovedLiteral lit).flags.get! j = s.flags.get! j) ∧
    (s.isActive (IDX lit) = true → (s.markRemovedLiteral lit).isActive (IDX lit) = true) := by
  unfold markRemovedLiteral
  dsimp only
  split
  · exact ⟨AFr.refl _, rfl, fun _ _ => rfl, id⟩
  split
  · refine ⟨by afr_rfl, rfl, fun j hj => ?_, fun h => ?_⟩
    · simp only [setVarFlag]; rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hj)]
    · simp only [isActive, varFlags, setVarFlag] at h ⊢
      rw [U32Vec.get!_set!]; split
      · simp only [ite_true]; revert h; generalize s.flags.get! (IDX lit).toNat = w; intro h; simp at h ⊢; bv_k
      · exact h
  · exact ⟨AFr.refl _, rfl, fun _ _ => rfl, id⟩

theorem markAddedLiteral_flags (s : Solver) (lit : Lit) :
    AFr (s.markAddedLiteral lit) s ∧ (s.markAddedLiteral lit).asg.unassigned = s.asg.unassigned ∧
    (∀ j, j ≠ (IDX lit).toNat → (s.markAddedLiteral lit).flags.get! j = s.flags.get! j) ∧
    (s.isActive (IDX lit) = true → (s.markAddedLiteral lit).isActive (IDX lit) = true) := by
  have hf : (s.markAddedLiteral lit).flags = (markAddedFlags s.flags s.stats lit).1 := rfl
  refine ⟨by afr_rfl, rfl, fun j hj => ?_, fun h => ?_⟩
  · rw [hf]; rcases (markAddedFlags_get s.flags s.stats lit j).1 with e | e
    · exact e
    · exact absurd e hj
  · unfold isActive varFlags at *; rw [hf]; exact (markAddedFlags_get s.flags s.stats lit 0).2 h

theorem IDX_LIT' (idx : UInt32) (h : idx.toNat < 2 ^ 31) : IDX (LIT idx) = idx :=
  UInt32.toNat_inj.mp (IDX_LIT_toNat idx h)

theorem activateCore_spec (s : Solver) (idx : UInt32) (hfs : idx.toNat < s.flags.size) :
    AFr (s.activateCoreP idx) s ∧ (s.activateCoreP idx).asg.unassigned = s.asg.unassigned + 1 ∧
    (s.activateCoreP idx).isActive idx = true ∧
    (∀ j, j ≠ idx.toNat → (s.activateCoreP idx).flags.get! j = s.flags.get! j) := by
  have hf : (s.activateCoreP idx).flags = (s.setVarFlag idx VarFlags.active true).flags := rfl
  have ha : AFr (s.activateCoreP idx) s := by afr_rfl
  have hu : (s.activateCoreP idx).asg.unassigned = s.asg.unassigned + 1 := rfl
  refine ⟨ha, hu, ?_, fun j hj => ?_⟩
  · unfold isActive varFlags; rw [hf]; simp only [setVarFlag, varFlags, ite_true]
    rw [U32Vec.get!_set!]; split
    · simp only [bne_iff_ne, ne_eq]; unfold VarFlags.active; generalize s.flags.get! idx.toNat = w; bv_k
    · rename_i hn; exfalso; apply hn; exact ⟨rfl, hfs⟩
  · rw [hf]; simp only [setVarFlag]; exact U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hj)

theorem activateLiteral_spec (s : Solver) (idx : UInt32) (hidx : idx.toNat < 2 ^ 31)
    (hfs : idx.toNat < s.flags.size) (hna : s.isActive idx = false) :
    AFr (s.activateLiteralP (LIT idx)) s ∧
    (s.activateLiteralP (LIT idx)).asg.unassigned = s.asg.unassigned + 1 ∧
    (s.activateLiteralP (LIT idx)).isActive idx = true ∧
    (∀ j, j ≠ idx.toNat → (s.activateLiteralP (LIT idx)).flags.get! j = s.flags.get! j) := by
  have hI := IDX_LIT' idx hidx
  unfold activateLiteralP
  rw [hI, ite_eq_right (by simp [hna])]
  have hS : IDX (STRIP (LIT idx)) = idx := by
    unfold STRIP; rw [show LIT idx &&& ~~~1 = LIT idx by unfold LIT; bv_k]; exact hI
  obtain ⟨h1, h2, h3, h4⟩ := activateCore_spec s idx hfs
  generalize s.activateCoreP idx = X at h1 h2 h3 h4
  obtain ⟨r1, r2, r3, r4⟩ := markRemovedLiteral_flags X (STRIP (LIT idx))
  obtain ⟨q1, q2, q3, q4⟩ := markAddedLiteral_flags (X.markRemovedLiteral (STRIP (LIT idx))) (STRIP (LIT idx))
  rw [hS] at r3 r4 q3 q4
  exact ⟨q1.trans (r1.trans h1), by rw [q2, r2, h2], q4 (r4 h3), fun j hj => by rw [q3 j hj, r3 j hj, h4 j hj]⟩

theorem hq_markRemovedLiteral (s : Solver) (lit : Lit) :
    (s.markRemovedLiteral lit).queue = s.queue ∧ (s.markRemovedLiteral lit).scores = s.scores ∧
    (s.markRemovedLiteral lit).stable = s.stable := by
  unfold markRemovedLiteral
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-- `activate_literal` on an inactive unassigned variable: it becomes good, is enqueued, and in
  stable mode is pushed on the heap. -/
theorem activateCore_dec {s : Solver} {n : Nat} (idx : UInt32) (hn : n < 2 ^ 30) (hi : idx.toNat < n)
    (hfs : idx.toNat < s.flags.size) (hna : actF s.flags idx.toNat = false) (hu : asgF s.asg idx.toNat = false)
    (hd : DecF s.flags s.asg n s.queue s.scores s.stable) :
    DecF (s.activateCoreP idx).flags (s.activateCoreP idx).asg n (s.activateCoreP idx).queue
      (s.activateCoreP idx).scores (s.activateCoreP idx).stable := by
  obtain ⟨_, _, h3, h4⟩ := activateCore_spec s idx hfs
  have hact : ∀ v, actF (s.activateCoreP idx).flags v = (actF s.flags v || v == idx.toNat) := by
    intro v
    by_cases e : v = idx.toNat
    · subst e
      have : actF (s.activateCoreP idx).flags idx.toNat = true := h3
      rw [this]; simp
    · have := h4 v e; unfold actF; rw [this]; simp [e]
  have hval : (s.activateCoreP idx).asg.values = s.asg.values := rfl
  have hA : ∀ v, asgF (s.activateCoreP idx).asg v = asgF s.asg v := fun v => by unfold asgF; rw [hval]
  have hN : ∀ v, nvF (s.activateCoreP idx).flags (s.activateCoreP idx).asg v =
      (nvF s.flags s.asg v && v != idx.toNat) := by
    intro v; unfold nvF; rw [hact, hA]
    cases actF s.flags v <;> cases asgF s.asg v <;> cases h : (v == idx.toNat) <;> simp [bne, h]
  have hlit : (LIT idx).toNat = 2 * idx.toNat := LIT_toNat' idx (by omega)
  have hv0 : s.asg.values.get! (LIT idx).toNat = 0 := by
    rw [hlit]; unfold asgF at hu; simpa using hu
  have hG : ∀ x : UInt32, goodV s.flags s.asg n x → goodV (s.activateCoreP idx).flags (s.activateCoreP idx).asg n x := by
    intro x ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [hN, h2]; rfl
  have hG' : ∀ x : UInt32, goodV (s.activateCoreP idx).flags (s.activateCoreP idx).asg n x →
      goodV s.flags s.asg n x ∨ x = idx := by
    intro x ⟨h1, h2⟩
    by_cases e : x = idx
    · exact Or.inr e
    · left; refine ⟨h1, ?_⟩
      have e' : x.toNat ≠ idx.toNat := fun h => e (UInt32.toNat_inj.mp h)
      rw [hN] at h2; simpa [e'] using h2
  have hgi : goodV (s.activateCoreP idx).flags (s.activateCoreP idx).asg n idx := ⟨hi, by rw [hN]; simp⟩
  have hpre : Queue.EnqueuePre (s.queue.detach idx) idx := hd.ql.enqueuePre (by omega) hi hna
  have eQ : (s.activateCoreP idx).queue = s.queue.enqueue idx (s.asg.values.get! (LIT idx).toNat != 0) hpre := by
    rw [Queue.enqueue_eqP]; rfl
  obtain ⟨sc, eH⟩ : ∃ sc, (s.activateCoreP idx).scores =
      (if (s.stable && s.asg.values.get! (LIT idx).toNat == 0) = true then (s.scores.update idx sc).push idx
        else s.scores.update idx sc) := ⟨_, rfl⟩
  have eS : (s.activateCoreP idx).stable = s.stable := rfl
  have hq := Queue.enqueue_ok hd.queue hG hG' hgi ⟨by have := hd.qsize.1; omega, by have := hd.qsize.2; omega⟩
    (s.asg.values.get! (LIT idx).toNat != 0) hpre
  obtain ⟨es1, es2⟩ := Queue.enqueue_sizes s.queue idx (s.asg.values.get! (LIT idx).toNat != 0) hpre
  have hqs : n ≤ (s.queue.enqueue idx (s.asg.values.get! (LIT idx).toNat != 0) hpre).prev.size ∧
      n ≤ (s.queue.enqueue idx (s.asg.values.get! (LIT idx).toNat != 0) hpre).next.size :=
    ⟨by rw [es1]; exact hd.qsize.1, by rw [es2]; exact hd.qsize.2⟩
  obtain ⟨u1, u2, _, _, _, u6, u7⟩ := Heap.update_spec s.scores hd.wf idx sc (by have := hd.hsize; omega)
  have hvars := hd.hvars
  have hnc : (s.scores.update idx sc).contains idx = false := by
    rw [Heap.contains_eq, u6]
    cases e : s.scores.cont idx.toNat
    · rfl
    · exfalso; have := (hd.sound _ e).2; unfold nvF at this; rw [hu, hna] at this; simp at this
  have hql : Queue.QVA (actF (s.activateCoreP idx).flags) n (asgF (s.activateCoreP idx).asg) s.stable
      (s.queue.enqueue idx (s.asg.values.get! (LIT idx).toNat != 0) hpre) := by
    have e : asgF (s.activateCoreP idx).asg = asgF s.asg := funext hA
    rw [e]
    exact hd.vq.enqueue (by omega) hi hna (by rw [hact]; simp) (fun j hj => by rw [hact]; simp [hj])
      (by have := hd.ssize; have := hd.qsize.1; omega) (by rw [hlit]; rfl) hpre
  rw [eQ, eH, eS]
  by_cases hc : (s.stable && s.asg.values.get! (LIT idx).toNat == 0) = true
  · rw [ite_eq_left hc]
    have hst : s.stable = true := by simp at hc; exact hc.1
    have hsz1 := Heap.WFc.size_le u1
    obtain ⟨p1, p2, _, _, _, p6, p7⟩ := Heap.push_spec _ u1 idx (by rw [u2]; have := hd.hsize; omega) hnc
      (by omega)
    refine ⟨hq, hqs, p1, by rw [p2, u2]; exact hd.hsize, by omega, fun v hv => ?_, fun _ v hv h1 h2 => ?_, hql,
      by rw [Queue.enqueue_ssize, es1]; exact hd.ssize⟩
    · rw [p6, u6] at hv
      simp only [Bool.or_eq_true, beq_iff_eq] at hv
      rcases hv with hv | hv
      · obtain ⟨a, b⟩ := hd.sound v hv; exact ⟨a, by rw [hN, b]; rfl⟩
      · subst hv; exact ⟨hi, by rw [hN]; simp⟩
    · rw [p6, u6]
      simp only [Bool.or_eq_true, beq_iff_eq]
      rw [hact] at h1; rw [hA] at h2
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with h1 | h1
      · exact Or.inl (hd.complete hst v hv h1 h2)
      · exact Or.inr h1
  · rw [ite_eq_right hc]
    refine ⟨hq, hqs, u1, by rw [u2]; exact hd.hsize, by omega, fun v hv => ?_, fun hst v hv h1 h2 => ?_, hql,
      by rw [Queue.enqueue_ssize, es1]; exact hd.ssize⟩
    · rw [u6] at hv
      obtain ⟨a, b⟩ := hd.sound v hv; exact ⟨a, by rw [hN, b]; rfl⟩
    · rw [u6]
      rw [hact] at h1; rw [hA] at h2
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with h1 | h1
      · exact hd.complete hst v hv h1 h2
      · exfalso; apply hc; rw [hst, hv0]; rfl

theorem activateLiteral_dec {s : Solver} {n : Nat} (lit : Lit) (hn : n < 2 ^ 30) (hi : (IDX lit).toNat < n)
    (hfs : (IDX lit).toNat < s.flags.size) (hu : asgF s.asg (IDX lit).toNat = false)
    (hd : DecF s.flags s.asg n s.queue s.scores s.stable) :
    DecF (s.activateLiteralP lit).flags (s.activateLiteralP lit).asg n (s.activateLiteralP lit).queue
      (s.activateLiteralP lit).scores (s.activateLiteralP lit).stable := by
  unfold activateLiteralP
  dsimp only
  split
  · exact hd
  · rename_i hna
    have hna' : actF s.flags (IDX lit).toNat = false := by simpa [isActive, varFlags, actF] using hna
    have h1 := activateCore_dec (IDX lit) hn hi hfs hna' hu hd
    generalize s.activateCoreP (IDX lit) = X at h1
    obtain ⟨r1, -, -, -⟩ := markRemovedLiteral_flags X (STRIP lit)
    have r2 := actF_markRemovedLiteral X (STRIP lit)
    obtain ⟨r3, r4, r5⟩ := hq_markRemovedLiteral X (STRIP lit)
    have h2 : DecF (X.markRemovedLiteral (STRIP lit)).flags (X.markRemovedLiteral (STRIP lit)).asg n
        (X.markRemovedLiteral (STRIP lit)).queue (X.markRemovedLiteral (STRIP lit)).scores
        (X.markRemovedLiteral (STRIP lit)).stable := by
      rw [r3, r4, r5]; exact h1.of_vals r2 r1.values
    generalize X.markRemovedLiteral (STRIP lit) = Y at h2
    obtain ⟨q1, -, -, -⟩ := markAddedLiteral_flags Y (STRIP lit)
    have q2 := actF_markAddedLiteral Y (STRIP lit)
    obtain ⟨q3, q4, q5⟩ := hq_markAddedLiteral Y (STRIP lit)
    rw [q3, q4, q5]; exact h2.of_vals q2 q1.values

theorem activateLiteral_flagsSize (s : Solver) (lit : Lit) : (s.activateLiteralP lit).flags.size = s.flags.size := by
  unfold activateLiteralP
  dsimp only
  split
  · rfl
  · have h1 : (s.activateCoreP (IDX lit)).flags.size = s.flags.size := by
      show (s.setVarFlag (IDX lit) VarFlags.active true).flags.size = _; simp [setVarFlag]
    have h2 : ∀ u : Solver, (u.markRemovedLiteral (STRIP lit)).flags.size = u.flags.size := by
      intro u; unfold markRemovedLiteral; dsimp only; split
      · rfl
      · split
        · simp [setVarFlag]
        · rfl
    have hb : ∀ (p : U32Vec × Counters) (i : Nat) (b : UInt32) (c : Nat), (markFlagBit p i b c).1.size = p.1.size := by
      intro p i b c; unfold markFlagBit; split <;> simp
    have h3 : ∀ u : Solver, (u.markAddedLiteral (STRIP lit)).flags.size = u.flags.size := by
      intro u; show (markAddedFlags u.flags u.stats (STRIP lit)).1.size = _
      unfold markAddedFlags; dsimp only; rw [hb, hb]
    rw [h3, h2, h1]

theorem fxS_activateLiteral (s : Solver) (lit : Lit) : fxS (s.activateLiteralP lit).flags = fxS s.flags := by
  unfold activateLiteralP; dsimp only; split
  · rfl
  · rw [fxS_markAddedLiteral, fxS_markRemovedLiteral]
    unfold activateCoreP activateCoreQ; simp only [setVarFlag, ite_true, varFlags]
    exact fxS_set_or _ _ _ (by decide)

theorem fxS_reserveActivate (n : Nat) : ∀ (s : Solver) (idx : Nat),
    fxS (s.reserveActivateP idx n).flags = fxS s.flags := by
  intro s idx
  fun_induction reserveActivateP s idx n with
  | case1 s idx h ih => rw [ih, fxS_activateLiteral]
  | case2 s idx h => rfl

theorem reserveActivate_spec (n : Nat) (hn : n < 2 ^ 30) : ∀ (s : Solver) (idx : Nat), idx ≤ n →
    (∀ v, v < n → (s.isActive (UInt32.ofNat v) = true ↔ v < idx)) → n ≤ s.flags.size →
    s.asg.unassigned.toNat = idx →
    AFr (s.reserveActivateP idx n) s ∧
    (s.reserveActivateP idx n).asg.unassigned.toNat = n ∧
    (∀ v, v < n → (s.reserveActivateP idx n).isActive (UInt32.ofNat v) = true) ∧
    (s.reserveActivateP idx n).flags.size = s.flags.size := by
  intro s idx
  fun_induction reserveActivateP s idx n with
  | case1 s idx h ih =>
    intro _ hact hfs hu0
    have hidx : (UInt32.ofNat idx).toNat = idx := by simp; omega
    have hna : s.isActive (UInt32.ofNat idx) = false := by
      cases e : s.isActive (UInt32.ofNat idx)
      · rfl
      · have := (hact idx h).mp e; omega
    obtain ⟨a1, a2, a3, a4⟩ := activateLiteral_spec s (UInt32.ofNat idx) (by omega) (by omega) hna
    have hsz := activateLiteral_flagsSize s (LIT (UInt32.ofNat idx))
    obtain ⟨r1, r2, r3, r4⟩ := ih (by omega) (fun v hv => by
        by_cases e : v = idx
        · subst e; simp [a3]
        · have hv' : (UInt32.ofNat v).toNat = v := by simp; omega
          have : (s.activateLiteralP (LIT (UInt32.ofNat idx))).isActive (UInt32.ofNat v) = s.isActive (UInt32.ofNat v) := by
            unfold isActive varFlags; rw [a4 _ (by rw [hv', hidx]; exact e)]
          rw [this, hact v hv]; omega) (by rw [hsz]; exact hfs) (by rw [a2, UInt32.toNat_add, hu0]; simp; omega)
    exact ⟨r1.trans a1, r2, r3, by rw [r4, hsz]⟩
  | case2 s idx h =>
    intro hle hact _ hu0
    refine ⟨AFr.refl _, by omega, fun v hv => (hact v hv).mpr (by omega), rfl⟩

/-- `kissat_reserve` (tumble = 0) activates the variables in order, keeping the decision structures. -/
theorem reserveActivate_dec (n : Nat) (hn : n < 2 ^ 30) : ∀ (s : Solver) (idx : Nat), idx ≤ n →
    (∀ v, actF s.flags v = true → v < idx) → n ≤ s.flags.size → (∀ v, asgF s.asg v = false) →
    DecF s.flags s.asg n s.queue s.scores s.stable →
    DecF (s.reserveActivateP idx n).flags (s.reserveActivateP idx n).asg n (s.reserveActivateP idx n).queue
      (s.reserveActivateP idx n).scores (s.reserveActivateP idx n).stable ∧
    (∀ v, actF (s.reserveActivateP idx n).flags v = true → v < n) := by
  intro s idx
  fun_induction reserveActivateP s idx n with
  | case1 s idx h ih =>
    intro _ hb hfs hA hd
    have hidx : (UInt32.ofNat idx).toNat = idx := by simp; omega
    have hI : IDX (LIT (UInt32.ofNat idx)) = UInt32.ofNat idx := IDX_LIT' _ (by omega)
    have hna : s.isActive (UInt32.ofNat idx) = false := by
      cases e : s.isActive (UInt32.ofNat idx)
      · rfl
      · have h1 : actF s.flags idx = true := by rw [← hidx]; exact e
        have := hb idx h1; omega
    obtain ⟨a1, _, _, a4⟩ := activateLiteral_spec s (UInt32.ofNat idx) (by omega) (by omega) hna
    have hsz := activateLiteral_flagsSize s (LIT (UInt32.ofNat idx))
    have hd' := activateLiteral_dec (s := s) (LIT (UInt32.ofNat idx)) hn (by rw [hI, hidx]; exact h)
      (by rw [hI, hidx]; omega) (by rw [hI, hidx]; exact hA idx) hd
    refine ih (by omega) (fun v hv => ?_) (by rw [hsz]; exact hfs) (fun v => by unfold asgF; rw [a1.values]; exact hA v) hd'
    by_cases e : v = idx
    · omega
    · have h2 := a4 v (by rw [hidx]; exact e)
      have hv' : actF s.flags v = true := by unfold actF at hv ⊢; rw [h2] at hv; exact hv
      have := hb v hv'; omega
  | case2 s idx h =>
    intro hle hb _ _ hd
    exact ⟨hd, fun v hv => by have := hb v hv; omega⟩

/-- `kissat_increase_size` on a solver with empty per-variable arrays. -/
structure Grown (t s : Solver) (n : Nat) : Prop where
  ifr : IFr { t with size := s.size, asg := s.asg, watches := s.watches, flags := s.flags, marks := s.marks, queue := s.queue, scores := s.scores } s
  vars : t.vars = s.vars
  importLit : t.importLit = s.importLit
  importBits : t.importBits = s.importBits
  values : ∀ j, t.asg.values.get! j = 0
  valuesSize : 2 * n ≤ t.asg.values.size
  trail : t.asg.trail.size = 0
  aLevel : n ≤ t.asg.aLevel.size
  aReason : n ≤ t.asg.aReason.size
  aBits : ∀ j, t.asg.aBits.get! j = 0
  aBitsSize : n ≤ t.asg.aBits.size
  unassigned : t.asg.unassigned = 0
  flags : ∀ j, t.flags.get! j = 0
  flagsSize : n ≤ t.flags.size
  marks : ∀ j, t.marks.get! j = 0
  marksSize : 2 * n ≤ t.marks.size
  watches : ∀ j : Nat, ((t.watches[j]! : WVec)).data.size = 0
  watchesSize : 2 * n ≤ t.watches.size
  size : n ≤ t.size.toNat
  unflushed : t.asg.unflushed = 0
  qsearch : t.queue.searchIdx = DISCONNECT
  qlast : t.queue.last = DISCONNECT
  qprev : n ≤ t.queue.prev.size
  qnext : n ≤ t.queue.next.size
  ql : ∀ A : Nat → Bool, (∀ i < n, A i = false) → Queue.QL A n t.queue
  hstack : t.scores.stack.size = 0
  hvars : t.scores.vars = 0
  hpos : n ≤ t.scores.pos.size
  qssz : t.queue.stamps.size = t.queue.prev.size
  qsstamp : t.queue.searchStamp = 0
  tsz : t.asg.aLevel.size ≤ t.asg.aTrail.size

theorem resizeLinks_stamps (q : Queue) (m : Nat) : (q.resizeLinks m).stamps = Queue.resizeVec q.stamps m 0 := by
  cases q; rfl

theorem increaseSize_empty (s : Solver) (n : Nat) (hn : n < 2 ^ 30) (ha : s.asg = {}) (hw : s.watches = #[])
    (hf : s.flags = .empty) (hm : s.marks = .empty) (hz : s.size = 0) (hq : s.queue = ({} : Queue).init)
    (hh : s.scores = {}) :
    Grown (s.increaseSize (UInt32.ofNat n)) s n := by
  have hn' : (UInt32.ofNat n).toNat = n := by simp; omega
  have e0 : ∀ j, ByteArray.empty.get! j = 0 := fun j => ByteArray.get!_oob _ _ (by simp)
  have eU : ∀ j, (U32Vec.empty).get! j = 0 := fun j => by simp [U32Vec.get!_eq, U32Vec.empty]
  unfold increaseSize
  by_cases h0 : n = 0
  · subst h0
    rw [ite_eq_left (by rw [hz]; exact UInt32.zero_le)]
    refine ⟨by ifr_rfl, rfl, rfl, rfl, ?_, by omega, ?_, by omega, by omega, ?_, by omega, ?_, ?_, by omega, ?_, by omega,
      ?_, by omega, by omega, by rw [ha], by rw [hq]; rfl, by rw [hq]; rfl, by omega, by omega,
      fun A _ => by
        rw [hq]; exact Queue.QL.empty rfl rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero i))
          (fun i hi => absurd hi (Nat.not_lt_zero i)),
      by rw [hh]; try rfl,
      by rw [hh]; try rfl, by omega, by rw [hq]; rfl, by rw [hq]; rfl, by simp [ha]⟩
    · intro j; rw [ha]; exact e0 j
    · simp [ha]; try rfl
    · intro j; rw [ha]; exact e0 j
    · simp [ha]; try rfl
    · intro j; rw [hf]; exact eU j
    · intro j; rw [hm]; exact e0 j
    · intro j; simp [hw]; rfl
  · rw [ite_eq_right (by simp only [hz, ge_iff_le, UInt32.le_iff_toNat_le, hn']; simp; omega)]
    dsimp only
    rw [hn']
    obtain ⟨r1, r2, r3⟩ := Heap.resize_empty n (by omega)
    refine ⟨by ifr_rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [ha]; try rfl,
      by rw [hq]; rfl, by rw [hq]; rfl, ?_, ?_, fun A hA => by rw [hq]; exact Queue.QL.init_resize n hA,
      by rw [hh]; exact r1, by rw [hh]; exact r2, by rw [hh]; exact r3,
      by rw [hq, resizeLinks_stamps, (Queue.resizeLinks_fields _ _).1, Queue.resizeVec_size, Queue.resizeVec_size],
      by rw [hq]; rfl, by rw [growU32_size, growU32_size]; simp [ha]⟩
    · intro j; exact growBytes_zero _ _ (by rw [ha]; exact e0) j
    · rw [growBytes_size]; omega
    · simp [ha]; try rfl
    · rw [growU32_size]; omega
    · rw [growU32_size]; omega
    · intro j; exact growBytes_zero _ _ (by rw [ha]; exact e0) j
    · rw [growBytes_size]; omega
    · simp [ha]; try rfl
    · intro j; rw [growU32_get, hf]; simp [U32Vec.empty]
    · rw [growU32_size]; omega
    · intro j; exact growBytes_zero _ _ (by rw [hm]; exact e0) j
    · rw [growBytes_size]; omega
    · intro j; rw [hw]
      simp only [Array.empty_append, List.size_toArray, List.length_nil, Nat.sub_zero]
      by_cases hj : j < 2 * n
      · simp [hj, WVec.empty]
      · simp [hj]; rfl
    · rw [hw]; simp
    · rw [hn']; exact Nat.le_refl _
    · rw [hq]; show n ≤ (Queue.resizeVec U32Vec.empty n DISCONNECT).size; rw [Queue.resizeVec_size]; exact Nat.le_refl _
    · rw [hq]; show n ≤ (Queue.resizeVec U32Vec.empty n DISCONNECT).size; rw [Queue.resizeVec_size]; exact Nat.le_refl _

/-- The state after `kissat_init` and `kissat_reserve (n)`. -/
structure Reserved (s : Solver) (opts : Options) (n : Nat) : Prop where
  fresh : s.Fresh
  imp : ImportOKS s
  exp : ExportOK s
  vars : s.vars.toNat = n
  active : ∀ v, v < n → s.isActive (UInt32.ofNat v) = true
  options : s.options = opts
  clause : s.clause.size = 0
  marks : ∀ j, s.marks.get! j = 0
  marksSize : 2 * n ≤ s.marks.size
  inconsistent : s.inconsistent = false
  watching : s.watching = true
  stable : s.stable = false
  cs : s.clauseSatisfied = false
  ct : s.clauseTrivial = false
  csh : s.clauseShrink = false
  notFlagged : s.overflowed = false ∧ s.outOfResources = false ∧ s.notPorted = false
  ll : ∀ i, i < s.lastLearned.size → s.lastLearned[i]! = INVALID_REF
  fr : s.firstReducible = INVALID_REF
  dec : DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable
  bound : ∀ v, actF s.flags v = true → v < s.vars.toNat
  fxz : ∀ v, fixF s.flags v = false ∧ elimF s.flags v = false
  fsize : s.vars.toNat ≤ s.flags.size
  bsize : s.importBits.size = s.importLit.size
  range : ∀ e, s.Imported e → 1 ≤ e ∧ e ≤ n
  bits : ∀ e, ¬ s.Imported e → s.importBits.get! e = 0
  all : ∀ e, 1 ≤ e → e ≤ n → s.Imported e
  emsz : s.exportMap.size = s.vars.toNat

theorem reserveActivate_sz (n : Nat) : ∀ (s : Solver) (idx : Nat), SzMono (s.reserveActivateP idx n) s := by
  intro s idx
  fun_induction reserveActivateP s idx n with
  | case1 s idx h ih => exact ih.trans (activateLiteral_sz _ _)
  | case2 => exact SzMono.refl _

theorem EXTERNAL_MAX_VAR_eq : EXTERNAL_MAX_VAR = 2 ^ 30 - 1 := by decide

theorem reserve_ok (s : Solver) (n : Nat) (hn : n < 2 ^ 30) :
    s.reserveP n = (let s := s.increaseSize (UInt32.ofNat n)
      if s.options.tumble == 0 then (s.reserveImport 1 n).reserveActivateP 0 n else s) := by
  unfold reserveP; rw [ite_eq_right (by rw [EXTERNAL_MAX_VAR_eq]; omega)]

/-- `kissat_increase_size` from an empty state sets `size` to the requested size. -/
theorem increaseSize_empty_size (s0 : Solver) (n : Nat) (hn : n < 2 ^ 30) (hz : s0.size = 0) :
    (s0.increaseSize (UInt32.ofNat n)).size.toNat = n := by
  have hn' : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have z0 : (0 : UInt32).toNat = 0 := rfl
  unfold increaseSize
  by_cases h0 : n = 0
  · subst h0
    rw [ite_eq_left (by rw [hz]; exact UInt32.zero_le)]; rw [hz]; rfl
  · rw [ite_eq_right (by rw [hz]; simp only [ge_iff_le, UInt32.le_iff_toNat_le, hn', z0]; omega)]
    exact hn'

/-- `kissat_increase_size` from an empty heap gives a heap of capacity at most the new size. -/
theorem increaseSize_empty_heap (s0 : Solver) (n : Nat) (hn : n < 2 ^ 30) (hz : s0.size = 0)
    (hh : s0.scores.size = 0) : (s0.increaseSize (UInt32.ofNat n)).scores.size ≤ n := by
  have hn' : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have z0 : (0 : UInt32).toNat = 0 := rfl
  unfold increaseSize
  by_cases h0 : n = 0
  · subst h0
    rw [ite_eq_left (by rw [hz]; exact UInt32.zero_le)]; rw [hh]; exact Nat.le_refl _
  · rw [ite_eq_right (by rw [hz]; simp only [ge_iff_le, UInt32.le_iff_toNat_le, hn', z0]; omega)]
    show (s0.scores.resize (UInt32.ofNat n).toNat).size ≤ n
    rw [hn']
    generalize s0.scores = H at hh
    obtain ⟨tainted, vars, size, stack, score, pos⟩ := H
    simp only at hh; subst hh
    unfold Heap.resize; dsimp only
    split
    · dsimp only; omega
    · dsimp only; omega

theorem init_reserve_spec (opts : Options) (n : Nat) (hn : n < 2 ^ 30) (ht : opts.tumble = 0) :
    Reserved ((Solver.init opts).reserveP n) opts n ∧ CapOK n ((Solver.init opts).reserveP n) ∧
      ((Solver.init opts).reserveP n).size.toNat = n ∧ ((Solver.init opts).reserveP n).scores.size ≤ n := by
  rw [reserve_ok _ n hn]
  generalize hs0 : Solver.init opts = s0
  have i1 : s0.vars = 0 := by rw [← hs0]; rfl
  have i2 : s0.size = 0 := by rw [← hs0]; rfl
  have i3 : s0.importLit.size = 0 := by rw [← hs0]; rfl
  have i4 : s0.importBits.size = 0 := by rw [← hs0]; rfl
  have i5 : s0.options = opts := by rw [← hs0]; rfl
  have i6 : s0.asg = {} := by rw [← hs0]; rfl
  have i7 : s0.watches = #[] := by rw [← hs0]; rfl
  have i8 : s0.flags = .empty := by rw [← hs0]; rfl
  have i9 : s0.marks = .empty := by rw [← hs0]; rfl
  have i10 : s0.arena.words.size = 0 := by rw [← hs0]; rfl
  have i11 : s0.delayed.size = 0 := by rw [← hs0]; rfl
  have i12 : s0.level = 0 := by rw [← hs0]; rfl
  have i13 : s0.frameTrail.size = 1 := by rw [← hs0]; rfl
  have i13d : s0.frameDecision.size = 1 := by rw [← hs0]; rfl
  have i13u : s0.frameUsed.size = 1 := by rw [← hs0]; rfl
  have i13z : ∀ j, s0.frameUsed.get! j = 0 := by
    intro j; rw [← hs0]; show (U32Vec.empty.push 0).get! j = 0; rw [U32Vec.get!_push]; split <;> (try split) <;> rfl
  have i13l : s0.levels.size = 0 := by rw [← hs0]; rfl
  have i13s : s0.shrinkable.size = 0 := by rw [← hs0]; rfl
  have i13a : s0.analyzed.size = 0 := by rw [← hs0]; rfl
  have i14 : s0.propagate = 0 := by rw [← hs0]; rfl
  have i15 : s0.clause.size = 0 := by rw [← hs0]; rfl
  have i16 : s0.inconsistent = false := by rw [← hs0]; rfl
  have i17 : s0.watching = true := by rw [← hs0]; rfl
  have i18 : s0.stable = false := by rw [← hs0]; rfl
  have i21 : s0.queue = ({} : Queue).init := by rw [← hs0]; rfl
  have i22 : s0.scores = {} := by rw [← hs0]; rfl
  have i19 : s0.clauseSatisfied = false ∧ s0.clauseTrivial = false ∧ s0.clauseShrink = false := by rw [← hs0]; exact ⟨rfl, rfl, rfl⟩
  have i20 : s0.overflowed = false ∧ s0.outOfResources = false ∧ s0.notPorted = false := by rw [← hs0]; exact ⟨rfl, rfl, rfl⟩
  dsimp only
  have G := increaseSize_empty s0 n hn i6 i7 i8 i9 i2 i21 i22
  have hEM1 : (s0.increaseSize (UInt32.ofNat n)).exportMap = s0.exportMap := by
    unfold increaseSize; dsimp only; split <;> rfl
  have hS1 := increaseSize_empty_size s0 n hn i2
  have hH1 := increaseSize_empty_heap s0 n hn i2 (by rw [i22])
  generalize s0.increaseSize (UInt32.ofNat n) = s1 at G hEM1 hS1 hH1
  have g1 : s1.options = opts := by rw [← i5]; exact G.ifr.options
  rw [ite_eq_left (by simp [g1, ht])]
  obtain ⟨m1, m2, m3⟩ := reserveImport_spec n hn s1 1 (by omega) (by omega)
    ⟨fun _ => ⟨by rw [G.importLit, i3], by rw [G.importBits, i4]⟩, fun h => by omega, fun e h1 h2 => by omega,
      fun v h => by omega, by rw [hEM1, ← hs0]; rfl⟩
    (by rw [G.vars, i1]; rfl) G.size (by rw [g1]; exact ht)
  generalize s1.reserveImport 1 n = s2 at m1 m2 m3
  have hfl2 : s2.flags = s1.flags := m3.flags
  obtain ⟨a1, a2, a3, a4⟩ := reserveActivate_spec n hn s2 0 (by omega)
    (fun v hv => by
      constructor
      · intro h; unfold isActive varFlags at h; rw [hfl2, G.flags] at h; simp at h
      · intro h; omega)
    (by rw [hfl2]; exact G.flagsSize) (by rw [m3.asg, G.unassigned]; rfl)
  have hnv : ∀ v, nvF s2.flags s2.asg v = true := by
    intro v; unfold nvF actF asgF; rw [hfl2, G.flags, m3.asg, G.values]; rfl
  have hst2 : s2.stable = false := by rw [m3.stable]; exact G.ifr.stable.trans i18
  have hD2 : DecF s2.flags s2.asg n s2.queue s2.scores s2.stable := by
    have hq2 : s2.queue = s1.queue := m3.queue
    have hh2 : s2.scores = s1.scores := m3.scores
    refine ⟨Queue.QOK.mk' (Or.inl (by rw [hq2]; exact G.qsearch)) (Or.inl (by rw [hq2]; exact G.qlast))
      (fun v hv => absurd hv.2 (by rw [hnv]; simp)) (fun v hv => absurd hv.2 (by rw [hnv]; simp)),
      ⟨by rw [hq2]; exact G.qprev, by rw [hq2]; exact G.qnext⟩, by rw [hh2]; exact Heap.wf_of_empty _ G.hstack G.hvars,
      by rw [hh2]; exact G.hpos, by rw [hh2, G.hvars]; omega,
      fun v hv => by rw [hh2, Heap.cont_of_empty _ G.hvars] at hv; simp at hv,
      fun hst => by rw [hst2] at hst; simp at hst,
      by rw [hq2]; exact (Queue.QVA.ofEmpty
        (G.ql _ (fun i _ => by have := hnv i; unfold nvF at this; revert this; cases actF s2.flags i <;> simp))
        (fun i _ => by have := hnv i; unfold nvF at this; revert this; cases actF s2.flags i <;> simp) G.qsstamp),
      by rw [hq2]; exact G.qssz⟩
  obtain ⟨d1, d2⟩ := reserveActivate_dec n hn s2 0 (by omega)
    (fun v hv => by have := hnv v; unfold nvF at this; rw [hv] at this; simp at this)
    (by rw [hfl2]; exact G.flagsSize) (fun v => by unfold asgF; rw [m3.asg, G.values]; rfl) hD2
  have hsz3 := reserveActivate_sz n s2 0
  have hx3 := fxS_reserveActivate n s2 0
  generalize s2.reserveActivateP 0 n = s3 at a1 a2 a3 a4 d1 d2 hsz3 hx3
  have eA : s3.asg.values = s1.asg.values := a1.values.trans (by rw [m3.asg])
  have hv3 : s3.vars.toNat = n := by rw [a1.vars, m2]
  have f1 : s1.arena = s0.arena := G.ifr.arena
  have f2 : s1.delayed = s0.delayed := G.ifr.delayed
  have f3 : s1.level = s0.level := G.ifr.level
  have f4 : s1.frameTrail = s0.frameTrail := G.ifr.frameTrail
  have f4d : s1.frameDecision = s0.frameDecision := G.ifr.frameDecision
  have f5 : s1.propagate = s0.propagate := G.ifr.propagate
  have f6 : s1.clause = s0.clause := G.ifr.clause
  have f7 : s1.inconsistent = s0.inconsistent := G.ifr.inconsistent
  have f8 : s1.watching = s0.watching := G.ifr.watching
  have f9 : s1.stable = s0.stable := G.ifr.stable
  have f10 : s1.clauseSatisfied = s0.clauseSatisfied ∧ s1.clauseTrivial = s0.clauseTrivial ∧
      s1.clauseShrink = s0.clauseShrink := ⟨G.ifr.cs, G.ifr.ct, G.ifr.csh⟩
  have f11 : s1.overflowed = s0.overflowed ∧ s1.outOfResources = s0.outOfResources ∧ s1.notPorted = s0.notPorted :=
    ⟨G.ifr.overflowed, G.ifr.outOfResources, G.ifr.notPorted⟩
  have hllI : ∀ i, i < s3.lastLearned.size → s3.lastLearned[i]! = INVALID_REF := by
    have hll : s3.lastLearned = s0.lastLearned := by rw [a1.ll, m3.ll, G.ifr.ll]
    rw [hll, ← hs0]
    intro i hi
    have hsz : (Solver.init opts).lastLearned.size = 4 := rfl
    have : i < 4 := by rw [hsz] at hi; exact hi
    show (#[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] : Array Ref)[i]! = INVALID_REF
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hext3 : s3.extend = #[] ∧ s3.extended = false ∧ s3.etrail.size = 0 ∧ (∀ i, s3.eliminated.get! i = 0) ∧
      s3.eliminated.size = 0 := by
    have iE : s0.eliminated.size = 0 := by rw [← hs0]; rfl
    rw [a1.extend, m3.extend, G.ifr.extend, a1.extended, m3.extended, G.ifr.extended, a1.etrail, m3.etrail,
      G.ifr.etrail, a1.eliminated, m3.eliminated, G.ifr.eliminated]
    refine ⟨by rw [← hs0]; rfl, by rw [← hs0]; rfl, by rw [← hs0]; rfl, fun i => ByteArray.get!_oob _ _ (by rw [iE]; omega),
      iE⟩
  -- the identity import map is well formed
  obtain ⟨m1a, m1b, m1c, m1d, m1e⟩ := m1
  have hrng : ∀ e, s3.Imported e → 1 ≤ e ∧ e ≤ n := by
    intro e he
    unfold Imported at he; rw [a1.importBits] at he
    by_cases hn0 : n = 0
    · have := (m1a hn0).2
      rw [ByteArray.get!_oob _ _ (by omega)] at he; exact absurd rfl he.1
    · obtain ⟨z1, z2, z3⟩ := m1b (by omega)
      refine ⟨?_, ?_⟩
      · by_cases e0 : e = 0
        · subst e0; rw [z3] at he; exact absurd rfl he.1
        · omega
      · by_cases hle : e ≤ n
        · exact hle
        · rw [ByteArray.get!_oob _ _ (by omega)] at he; exact absurd rfl he.1
  have hent : ∀ e, 1 ≤ e → e ≤ n → s3.importLit.get! e = LIT (UInt32.ofNat (e - 1)) ∧
      s3.importBits.get! e = ImportBits.imported := by
    intro e h1 h2
    obtain ⟨e1, e2⟩ := m1c e h1 h2
    refine ⟨?_, by rw [a1.importBits, e2]⟩
    rw [a1.importLit, e1]; unfold LIT; rw [UInt32.mul_comm, BitTac.u32_mul_two]
  have hexp : ExportOK s3 := by
    intro v hv
    rw [hv3] at hv
    have hg : s3.exportMap.get! v = UInt32.ofNat (v + 1) := by rw [a1.exportMap]; exact m1d v hv
    have hE : (UInt32.ofNat (v + 1)).toNat = v + 1 := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    rw [hg, hE]
    obtain ⟨g1, g2⟩ := hent (v + 1) (by omega) (by omega)
    refine ⟨by omega, Or.inr ⟨by unfold Imported; rw [g2]; decide, by rw [g1]; simp⟩⟩
  have himp : ImportOKS s3 := by
    refine ⟨fun e he => ?_, fun e e' he he' heq => ?_⟩
    · obtain ⟨r1, r2⟩ := hrng e he
      obtain ⟨g1, g2⟩ := hent e r1 r2
      obtain ⟨z1, _⟩ := m1b (by omega)
      have hlt : (UInt32.ofNat (e - 1)).toNat < 2 ^ 31 := by simp; omega
      refine ⟨by rw [a1.importLit, z1]; omega, ?_, ?_, by rw [g2]; decide⟩
      · rw [g1, IDX_LIT_toNat _ hlt, hv3]; simp; omega
      · rw [g1, IDX_LIT' _ hlt]
    · obtain ⟨r1, r2⟩ := hrng e he
      obtain ⟨r1', r2'⟩ := hrng e' he'
      rw [(hent e r1 r2).1, (hent e' r1' r2').1] at heq
      have h1 : (IDX (LIT (UInt32.ofNat (e - 1)))).toNat = (IDX (LIT (UInt32.ofNat (e' - 1)))).toNat := by rw [heq]
      rw [IDX_LIT_toNat _ (by simp; omega), IDX_LIT_toNat _ (by simp; omega)] at h1
      simp at h1; omega
  have hall : ∀ e, 1 ≤ e → e ≤ n → s3.Imported e := by
    intro e h1 h2; unfold Imported; rw [(hent e h1 h2).2]; decide
  have hbits : ∀ e, ¬ s3.Imported e → s3.importBits.get! e = 0 := by
    intro e he
    rw [a1.importBits]
    by_cases e0 : e = 0
    · subst e0
      by_cases hn0 : n = 0
      · exact ByteArray.get!_oob _ _ (by rw [(m1a hn0).2]; omega)
      · exact (m1b (by omega)).2.2
    · by_cases hle : e ≤ n
      · exact absurd (hall e (by omega) hle) he
      · apply ByteArray.get!_oob
        by_cases hn0 : n = 0
        · rw [(m1a hn0).2]; omega
        · rw [(m1b (by omega)).2.1]; omega
  have hbsize : s3.importBits.size = s3.importLit.size := by
    rw [a1.importBits, a1.importLit]
    by_cases hn0 : n = 0
    · rw [(m1a hn0).1, (m1a hn0).2]
    · rw [(m1b (by omega)).1, (m1b (by omega)).2.1]
  have hcap1 : CapOK n s1 := ⟨hn, G.size, G.valuesSize, G.aLevel, G.aReason, G.aBitsSize, G.watchesSize, G.marksSize,
    G.flagsSize, G.qprev, G.qnext, G.hpos⟩
  have hsz2 : SzMono s2 s1 := SzMono.of_eq m3.size (by rw [m3.asg]) (by rw [m3.asg]) (by rw [m3.asg]) (by rw [m3.asg])
    (by rw [m3.watches]) (by rw [m3.marks]) (by rw [m3.flags]) (by rw [m3.queue]) (by rw [m3.queue]) (by rw [m3.scores])
    (by rw [m3.scores])
  refine ⟨⟨⟨by omega, fun j => by rw [eA]; exact G.values j, by rw [eA, hv3]; exact G.valuesSize,
    by rw [a1.trail, m3.asg]; exact G.trail, by rw [a1.aLevel, m3.asg, hv3]; exact G.aLevel,
    by rw [a1.aReason, m3.asg, hv3]; exact G.aReason, fun j => by rw [a1.aBits, m3.asg]; exact G.aBits j,
    by rw [a1.aBits, m3.asg, hv3]; exact G.aBitsSize, by rw [a2, hv3], by rw [a1.arena, m3.arena, f1]; exact i10,
    fun j => by rw [a1.watches, m3.watches]; exact G.watches j, by rw [a1.watches, m3.watches, hv3]; exact G.watchesSize,
    by rw [a1.delayed, m3.delayed, f2]; exact i11, by rw [a1.level, m3.level, f3]; exact i12,
    by rw [a1.frameTrail, m3.frameTrail, f4]; exact i13, by rw [a1.frameDecision, m3.frameDecision, f4d]; exact i13d,
    by rw [a1.propagate, m3.propagate, f5]; exact i14,
    by rw [a1.unflushed, m3.asg]; exact G.unflushed, hext3, by rw [a1.frameUsed, m3.frameUsed, G.ifr.frameUsed]; exact i13u,
    fun j => by rw [a1.frameUsed, m3.frameUsed, G.ifr.frameUsed]; exact i13z j,
    by rw [a1.levels, m3.levels, G.ifr.levels]; exact i13l, by rw [a1.aLevel, a1.aTrail, m3.asg]; exact G.tsz, by rw [a1.shrinkable, m3.shrinkable, G.ifr.shrinkable]; exact i13s, by rw [a1.analyzed, m3.analyzed, G.ifr.analyzed]; exact i13a⟩,
    himp, hexp, hv3, a3, by rw [a1.options, m3.options, g1], by rw [a1.clause, m3.clause, f6]; exact i15,
    fun j => by rw [a1.marks, m3.marks]; exact G.marks j, by rw [a1.marks, m3.marks]; exact G.marksSize,
    by rw [a1.inconsistent, m3.inconsistent, f7]; exact i16, by rw [a1.watching, m3.watching, f8]; exact i17,
    by rw [a1.stable, m3.stable, f9]; exact i18, by rw [a1.cs, m3.cs, f10.1]; exact i19.1,
    by rw [a1.ct, m3.ct, f10.2.1]; exact i19.2.1, by rw [a1.csh, m3.csh, f10.2.2]; exact i19.2.2,
    ⟨by rw [a1.overflowed, m3.overflowed, f11.1]; exact i20.1,
      by rw [a1.outOfResources, m3.outOfResources, f11.2.1]; exact i20.2.1,
      by rw [a1.notPorted, m3.notPorted, f11.2.2]; exact i20.2.2⟩, hllI,
    by rw [LKey.fr a1.li, m3.fr, G.ifr.fr, ← hs0]; rfl, by rw [hv3]; exact d1,
    fun v hv => by rw [hv3]; exact d2 v hv,
    fun v => by
      rw [fxK_fix (fxS_fxK hx3), fxK_elim (fxS_fxK hx3), hfl2]; unfold fixF elimF; rw [G.flags]; decide,
    by rw [hv3, a4, hfl2]; exact G.flagsSize, hbsize, hrng, hbits, hall, by rw [a1.exportMap, m1e, hv3]⟩,
    hcap1.mono (hsz3.trans hsz2), by rw [(hsz3.trans hsz2).size]; exact hS1,
    by rw [(hsz3.trans hsz2).hsize]; exact hH1⟩

/-- `kissat_reserve` with `tumble ≠ 0` only enlarges the per-variable arrays; variables are imported
  lazily by `kissat_add`. -/
theorem init_reserve_lazy (opts : Options) (n : Nat) (hn : n < 2 ^ 30) (ht : opts.tumble ≠ 0) :
    Reserved ((Solver.init opts).reserveP n) opts 0 ∧ CapOK n ((Solver.init opts).reserveP n) ∧
      ((Solver.init opts).reserveP n).size.toNat = n ∧ ((Solver.init opts).reserveP n).scores.size ≤ n := by
  rw [reserve_ok _ n hn]
  generalize hs0 : Solver.init opts = s0
  have i1 : s0.vars = 0 := by rw [← hs0]; rfl
  have i2 : s0.size = 0 := by rw [← hs0]; rfl
  have i3 : s0.importLit.size = 0 := by rw [← hs0]; rfl
  have i4 : s0.importBits.size = 0 := by rw [← hs0]; rfl
  have i5 : s0.options = opts := by rw [← hs0]; rfl
  have i6 : s0.asg = {} := by rw [← hs0]; rfl
  have i7 : s0.watches = #[] := by rw [← hs0]; rfl
  have i8 : s0.flags = .empty := by rw [← hs0]; rfl
  have i9 : s0.marks = .empty := by rw [← hs0]; rfl
  have i10 : s0.arena.words.size = 0 := by rw [← hs0]; rfl
  have i11 : s0.delayed.size = 0 := by rw [← hs0]; rfl
  have i12 : s0.level = 0 := by rw [← hs0]; rfl
  have i13 : s0.frameTrail.size = 1 := by rw [← hs0]; rfl
  have i13d : s0.frameDecision.size = 1 := by rw [← hs0]; rfl
  have i13u : s0.frameUsed.size = 1 := by rw [← hs0]; rfl
  have i13z : ∀ j, s0.frameUsed.get! j = 0 := by
    intro j; rw [← hs0]; show (U32Vec.empty.push 0).get! j = 0; rw [U32Vec.get!_push]; split <;> (try split) <;> rfl
  have i13l : s0.levels.size = 0 := by rw [← hs0]; rfl
  have i13s : s0.shrinkable.size = 0 := by rw [← hs0]; rfl
  have i13a : s0.analyzed.size = 0 := by rw [← hs0]; rfl
  have i14 : s0.propagate = 0 := by rw [← hs0]; rfl
  have i15 : s0.clause.size = 0 := by rw [← hs0]; rfl
  have i16 : s0.inconsistent = false := by rw [← hs0]; rfl
  have i17 : s0.watching = true := by rw [← hs0]; rfl
  have i18 : s0.stable = false := by rw [← hs0]; rfl
  have i21 : s0.queue = ({} : Queue).init := by rw [← hs0]; rfl
  have i22 : s0.scores = {} := by rw [← hs0]; rfl
  have i19 : s0.clauseSatisfied = false ∧ s0.clauseTrivial = false ∧ s0.clauseShrink = false := by rw [← hs0]; exact ⟨rfl, rfl, rfl⟩
  have i20 : s0.overflowed = false ∧ s0.outOfResources = false ∧ s0.notPorted = false := by rw [← hs0]; exact ⟨rfl, rfl, rfl⟩
  have i23 : ∀ i, i < s0.lastLearned.size → s0.lastLearned[i]! = INVALID_REF := by
    rw [← hs0]
    intro i hi
    have hsz : (Solver.init opts).lastLearned.size = 4 := rfl
    have : i < 4 := by rw [hsz] at hi; exact hi
    show (#[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] : Array Ref)[i]! = INVALID_REF
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  dsimp only
  have G := increaseSize_empty s0 n hn i6 i7 i8 i9 i2 i21 i22
  have hEM1 : (s0.increaseSize (UInt32.ofNat n)).exportMap = s0.exportMap := by
    unfold increaseSize; dsimp only; split <;> rfl
  have hS1 := increaseSize_empty_size s0 n hn i2
  have hH1 := increaseSize_empty_heap s0 n hn i2 (by rw [i22])
  generalize s0.increaseSize (UInt32.ofNat n) = s1 at G hEM1 hS1 hH1
  have g1 : s1.options = opts := by rw [← i5]; exact G.ifr.options
  rw [ite_eq_right (by simp [g1, ht])]
  have hv1 : s1.vars.toNat = 0 := by rw [G.vars, i1]; rfl
  have hIB : ∀ e, s1.importBits.get! e = 0 := fun e => ByteArray.get!_oob _ _ (by rw [G.importBits, i4]; omega)
  have hnI : ∀ e, ¬ s1.Imported e := fun e h => by unfold Imported at h; rw [hIB] at h; exact h.1 rfl
  have hst1 : s1.stable = false := G.ifr.stable.trans i18
  have hD : DecF s1.flags s1.asg s1.vars.toNat s1.queue s1.scores s1.stable := by
    refine ⟨Queue.QOK.mk' (Or.inl G.qsearch) (Or.inl G.qlast)
      (fun v hv => absurd hv.1 (by rw [hv1]; omega)) (fun v hv => absurd hv.1 (by rw [hv1]; omega)),
      ⟨by rw [hv1]; omega, by rw [hv1]; omega⟩, Heap.wf_of_empty _ G.hstack G.hvars,
      by rw [hv1]; omega, by rw [G.hvars]; omega,
      fun v hv => by rw [Heap.cont_of_empty _ G.hvars] at hv; simp at hv,
      fun hst => by rw [hst1] at hst; simp at hst,
      by rw [hv1]; exact (Queue.QVA.ofEmpty (G.ql (fun _ => false) (fun _ _ => rfl)).zero_of_none
        (fun i hi => absurd hi (Nat.not_lt_zero i)) G.qsstamp),
      G.qssz⟩
  refine ⟨⟨⟨by omega, G.values, by omega, G.trail, by omega, by omega, G.aBits, by omega,
    by rw [G.unassigned, hv1]; rfl, by rw [G.ifr.arena]; exact i10, G.watches, by omega,
    by rw [G.ifr.delayed]; exact i11, by rw [G.ifr.level]; exact i12, by rw [G.ifr.frameTrail]; exact i13,
    by rw [G.ifr.frameDecision]; exact i13d, by rw [G.ifr.propagate]; exact i14, G.unflushed,
    ⟨by rw [G.ifr.extend, ← hs0]; rfl, by rw [G.ifr.extended, ← hs0]; rfl, by rw [G.ifr.etrail, ← hs0]; rfl,
      fun i => by
        have iE : s0.eliminated.size = 0 := by rw [← hs0]; rfl
        rw [G.ifr.eliminated]; exact ByteArray.get!_oob _ _ (by rw [iE]; omega),
      by rw [G.ifr.eliminated, ← hs0]; rfl⟩, by rw [G.ifr.frameUsed]; exact i13u,
    fun j => by rw [G.ifr.frameUsed]; exact i13z j, by rw [G.ifr.levels]; exact i13l, G.tsz, by rw [G.ifr.shrinkable]; exact i13s, by rw [G.ifr.analyzed]; exact i13a⟩,
    ⟨fun e he => absurd he (hnI e), fun e _ he => absurd he (hnI e)⟩, fun v hv => by rw [hv1] at hv; omega, hv1,
    fun v hv => absurd hv (by omega), g1,
    by rw [G.ifr.clause]; exact i15, G.marks, by omega, by rw [G.ifr.inconsistent]; exact i16,
    by rw [G.ifr.watching]; exact i17, hst1, by rw [G.ifr.cs]; exact i19.1, by rw [G.ifr.ct]; exact i19.2.1,
    by rw [G.ifr.csh]; exact i19.2.2,
    ⟨by rw [G.ifr.overflowed]; exact i20.1, by rw [G.ifr.outOfResources]; exact i20.2.1,
      by rw [G.ifr.notPorted]; exact i20.2.2⟩, by rw [G.ifr.ll]; exact i23, by rw [G.ifr.fr, ← hs0]; rfl, hD,
    fun v hv => by unfold actF at hv; rw [G.flags] at hv; simp at hv,
    fun v => by unfold fixF elimF; rw [G.flags]; decide, by rw [hv1]; omega,
    by rw [G.importBits, G.importLit, i3, i4], fun e he => absurd he (hnI e), fun e _ => hIB e,
    fun e h1 h2 => by omega, by rw [hEM1, hv1, ← hs0]; rfl⟩,
    ⟨hn, G.size, G.valuesSize, G.aLevel, G.aReason, G.aBitsSize, G.watchesSize, G.marksSize, G.flagsSize, G.qprev,
      G.qnext, G.hpos⟩, hS1, hH1⟩

/-- The bookkeeping after watching a new large clause. -/
def nlcTailG (t : Solver) (orig red : Bool) (res : Ref) (lits : U32Vec) : Solver :=
  (if red then (if t.firstReducible == INVALID_REF then { t with firstReducible := res } else t)
   else { t.markAddedLiterals lits.toArray with lastIrredundant := res }).incClause orig red false

theorem markAddedLiterals_quiet (lits : List Lit) : ∀ (t : Solver), Quiet (lits.foldl markAddedLiteral t) t := by
  induction lits with
  | nil => intro t; exact Quiet.refl _
  | cons x xs ih => intro t; exact (ih _).trans (markAddedLiteral_quiet _ _)

theorem markAddedLiterals_marks (lits : List Lit) : ∀ (t : Solver), (lits.foldl markAddedLiteral t).marks = t.marks := by
  induction lits with
  | nil => intro t; rfl
  | cons x xs ih => intro t; exact (ih _).trans rfl

/-- The arena bounds after adding the large clause `res` (`new_large_clause`). -/
def nlcK (t : Solver) (red : Bool) (res : Ref) : Solver :=
  if red then { t with firstReducible := nlcFr t res } else { t with lastIrredundant := res }

theorem nlcTailG_quiet (t : Solver) (orig red : Bool) (res : Ref) (lits : U32Vec) :
    Quiet (nlcTailG t orig red res lits) (nlcK t red res) ∧
      (nlcTailG t orig red res lits).marks = t.marks := by
  unfold nlcTailG nlcK
  refine ⟨(incClause_quiet _ _ _ _).trans ?_, ?_⟩
  · split
    · unfold nlcFr
      split
      · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
      · exact Quiet.refl _
    · have := markAddedLiterals_quiet lits.toArray.toList t
      unfold markAddedLiterals; rw [Array.foldl_toList] at this
      exact this.setLi res
  · show (if red then (if t.firstReducible == INVALID_REF then { t with firstReducible := res } else t)
      else { t.markAddedLiterals lits.toArray with lastIrredundant := res }).marks = t.marks
    split
    · split <;> rfl
    · have := markAddedLiterals_marks lits.toArray.toList t
      unfold markAddedLiterals; rw [Array.foldl_toList] at this; exact this

theorem newLargeClause_eqG (s : Solver) (orig red : Bool) (glue : UInt32) (lits : U32Vec) (b : Arena) (res : Ref)
    (h : s.arena.allocate red glue lits = (some res, b)) (hw : s.watching = true) :
    s.newLargeClause orig red glue lits =
      (res, nlcTailG ((({ s with arena := b } : Solver).watchBlocking (lits.get! 0) (lits.get! 1) res).watchBlocking
          (lits.get! 1) (lits.get! 0) res) orig red res lits) := by
  unfold newLargeClause
  simp only [h]
  simp only [hw, ite_true]
  unfold nlcTailG
  split <;> rfl

theorem newLargeClause_noneG (s : Solver) (orig red : Bool) (glue : UInt32) (lits : U32Vec) (b : Arena)
    (h : s.arena.allocate red glue lits = (none, b)) :
    (s.newLargeClause orig red glue lits).1 = INVALID_REF ∧ (s.newLargeClause orig red glue lits).2.outOfResources = true := by
  unfold newLargeClause; simp only [h]; simp

/-- Adding a large clause (original or learned, redundant or irredundant). -/
theorem newLargeClause_specG {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (hw : s.watching = true)
    (orig red : Bool) (glue : UInt32) (lits : U32Vec) (hn : 3 ≤ lits.size) (hnd : lits.view.Nodup)
    (hv : ∀ x ∈ lits.view, s.ValidLit x) (himp : Implied Φ lits.view)
    (hok : (s.newLargeClause orig red glue lits).1 ≠ INVALID_REF) :
    SInv Φ (s.newLargeClause orig red glue lits).2 ∧
    (s.newLargeClause orig red glue lits).2.LiveRef (s.newLargeClause orig red glue lits).1 ∧
    (s.newLargeClause orig red glue lits).2.clauseL (s.newLargeClause orig red glue lits).1 = lits.view ∧
    (s.newLargeClause orig red glue lits).2.arena.redundant (s.newLargeClause orig red glue lits).1 = red ∧
    (∀ c, (s.newLargeClause orig red glue lits).2.InDB c ↔ s.InDB c ∨ c = lits.view) ∧
    (s.newLargeClause orig red glue lits).2.asg = s.asg ∧
    anaSide (s.newLargeClause orig red glue lits).2 = anaSide (nlcK s red (s.newLargeClause orig red glue lits).1) ∧
    (s.newLargeClause orig red glue lits).2.level = s.level ∧
    (s.newLargeClause orig red glue lits).2.propagate = s.propagate ∧
    (s.newLargeClause orig red glue lits).2.frameTrail = s.frameTrail ∧
    (s.newLargeClause orig red glue lits).2.delayed = s.delayed ∧
    (s.newLargeClause orig red glue lits).2.marks = s.marks ∧
    IrrMono s (s.newLargeClause orig red glue lits).2 := by
  have hn32 : lits.size < 2 ^ 32 := by
    have := nodup_valid_length hs.ws _ hnd hv; simpa using this
  generalize hal : s.arena.allocate red glue lits = R
  obtain ⟨o, b⟩ := R
  cases o with
  | none => exact absurd (newLargeClause_noneG s orig red glue lits b hal).1 hok
  | some res =>
  rw [newLargeClause_eqG s orig red glue lits b res hal hw]
  simp only
  obtain ⟨hA, hLb, hch⟩ := Arena.allocate_layout hs.layout hal hn32
  obtain ⟨w1, w2, w3, w4, w5⟩ := allocWatch_ws hs.ws hs.layout hA hch hn hn32 hnd hv rfl rfl rfl rfl
  generalize hT : ((({ s with arena := b } : Solver).watchBlocking (lits.get! 0) (lits.get! 1) res).watchBlocking (lits.get! 1) (lits.get! 0) res) = t0 at w1 w2 w3 w4 w5 ⊢
  have f1 : t0.asg = s.asg := by rw [← hT]; rfl
  have f2 : t0.arena = b := by rw [← hT]; rfl
  have f3 : anaSide t0 = anaSide s := by rw [← hT]; rfl
  have f4 : t0.level = s.level := by rw [← hT]; rfl
  have f5 : t0.propagate = s.propagate := by rw [← hT]; rfl
  have f6 : t0.frameTrail = s.frameTrail := by rw [← hT]; rfl
  have _f6d : t0.frameDecision = s.frameDecision := by rw [← hT]; rfl
  have _f6u : t0.frameUsed = s.frameUsed := by rw [← hT]; rfl
  have _f6l : t0.levels = s.levels := by rw [← hT]; rfl
  have f7 : t0.vars = s.vars := by rw [← hT]; rfl
  have f8 : t0.options = s.options := by rw [← hT]; rfl
  have f9 : t0.marks = s.marks := by rw [← hT]; rfl
  have f10 : t0.delayed = s.delayed := by rw [← hT]; rfl
  have hdb : ∀ c, t0.InDB c ↔ s.InDB c ∨ c = lits.view := by
    intro c
    unfold InDB
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨a, b', hab, rfl⟩)
      · rcases (w3 x).mp hx with hx' | rfl
        · exact Or.inl (Or.inl ⟨x, hx', w4 x hx'⟩)
        · exact Or.inr w5
      · exact Or.inl (Or.inr ⟨a, b', (w2 a b').mp hab, rfl⟩)
    · rintro ((⟨x, hx, rfl⟩ | ⟨a, b', hab, rfl⟩) | rfl)
      · exact Or.inl ⟨x, (w3 x).mpr (Or.inl hx), (w4 x hx).symm⟩
      · exact Or.inr ⟨a, b', (w2 a b').mpr hab, rfl⟩
      · exact Or.inl ⟨res, (w3 res).mpr (Or.inr rfl), w5.symm⟩
  have hs0 : SInv Φ t0 := sinv_extend hs f1 f7 f4 f6 f5 f8 w1 (by rw [f2]; exact hLb)
    (fun x hx => (w3 x).mpr (Or.inl hx)) (fun x hx => w4 x hx) (fun a b' h => (w2 a b').mpr h)
    (fun c hc => by rcases (hdb c).mp hc with h | rfl; exact Or.inl h; exact Or.inr himp)
  have hmono : IrrMono s t0 := by
    apply IrrMono.of_large
    · intro r hr hred
      refine ⟨(w3 r).mpr (Or.inl hr), ?_, fun x hx => by rw [w4 r hr] at hx; exact hx⟩
      rw [f2, redundant_of_word0 (hA.oldReads hs.layout hr.1).1]; exact hred
    · intro a b' h; exact (w2 a b').mpr h
    · intro l hl; simpa [RootTrue, IsTrue, lvl, f1] using hl
  obtain ⟨hq, hqm⟩ := nlcTailG_quiet t0 orig red res lits
  have hS0 : Same (nlcK t0 red res) t0 := by
    unfold nlcK; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hS : Same (nlcTailG t0 orig red res lits) t0 := ⟨hq.same.asg.trans hS0.asg, hq.same.arena.trans hS0.arena,
    hq.same.watches.trans hS0.watches, hq.same.delayed.trans hS0.delayed, hq.same.vars.trans hS0.vars,
    hq.same.level.trans hS0.level, hq.same.frameTrail.trans hS0.frameTrail, hq.same.propagate.trans hS0.propagate,
    hq.same.options.trans hS0.options, hq.same.frameDecision.trans hS0.frameDecision, hq.same.frameUsed.trans hS0.frameUsed, hq.same.levels.trans hS0.levels, hq.same.shrinkable.trans hS0.shrinkable, hq.same.analyzed.trans hS0.analyzed⟩
  have f3' : anaSide (nlcK t0 red res) = anaSide (nlcK s red res) := by
    rw [← hT]; unfold nlcK; split <;> rfl
  refine ⟨hS.sinv hs0, ?_, ?_, ?_, fun c => (hS.inDB c).trans (hdb c), by rw [hS.asg, f1], by rw [hq.ana, f3'],
    by rw [hS.level, f4], by rw [hS.propagate, f5], by rw [hS.frameTrail, f6], by rw [hS.delayed, f10],
    by rw [hqm, f9], hmono.trans (IrrMono.of_eq hS.asg hS.arena hS.watches)⟩
  · have := (w3 res).mpr (Or.inr rfl)
    unfold LiveRef refsL at *; rw [hS.arena]; exact this
  · unfold Solver.clauseL at *; rw [hS.arena]; exact w5
  · rw [hS.arena, f2]; exact alloc_redundant hA

/-- Adding a non-tautological large clause keeps the database facts (an irredundant clause becomes the last
  irredundant one). -/
theorem newLargeClause_xinv {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (hw : s.watching = true)
    (orig red : Bool) (glue : UInt32) (lits : U32Vec) (hn : 3 ≤ lits.size) (hnd : lits.view.Nodup)
    (hv : ∀ x ∈ lits.view, s.ValidLit x) (hok : (s.newLargeClause orig red glue lits).1 ≠ INVALID_REF)
    (hx : XInv s) (hnt : NoTaut lits.view) : XInv (s.newLargeClause orig red glue lits).2 := by
  have hn32 : lits.size < 2 ^ 32 := by
    have := nodup_valid_length hs.ws _ hnd hv; simpa using this
  generalize hal : s.arena.allocate red glue lits = R
  obtain ⟨o, b⟩ := R
  cases o with
  | none => exact absurd (newLargeClause_noneG s orig red glue lits b hal).1 hok
  | some res =>
  have hok' := hok
  rw [newLargeClause_eqG s orig red glue lits b res hal hw] at hok' ⊢
  simp only at hok' ⊢
  obtain ⟨hA, hLb, hch⟩ := Arena.allocate_layout hs.layout hal hn32
  obtain ⟨w1, w2, w3, w4, w5⟩ := allocWatch_ws hs.ws hs.layout hA hch hn hn32 hnd hv rfl rfl rfl rfl
  generalize hT : ((({ s with arena := b } : Solver).watchBlocking (lits.get! 0) (lits.get! 1) res).watchBlocking (lits.get! 1) (lits.get! 0) res) = t0 at w1 w2 w3 w4 w5 ⊢
  have f2 : t0.arena = b := by rw [← hT]; rfl
  have fl : t0.lastIrredundant = s.lastIrredundant ∧ t0.firstReducible = s.firstReducible := by
    rw [← hT]; exact ⟨rfl, rfl⟩
  obtain ⟨hq, -⟩ := nlcTailG_quiet t0 orig red res lits
  have hS0 : Same (nlcK t0 red res) t0 := by
    unfold nlcK; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSa : (nlcTailG t0 orig red res lits).arena = t0.arena := hq.same.arena.trans hS0.arena
  have hSw : (nlcTailG t0 orig red res lits).watches = t0.watches := hq.same.watches.trans hS0.watches
  have hk := anaSide_li hq.ana
  have hli : (nlcTailG t0 orig red res lits).lastIrredundant = if red then s.lastIrredundant else res := by
    rw [LKey.li hk]; unfold nlcK; split
    · exact fl.1
    · rfl
  have hfr : (nlcTailG t0 orig red res lits).firstReducible =
      if red = true ∧ s.firstReducible = INVALID_REF then res else s.firstReducible := by
    rw [LKey.fr hk]; unfold nlcK; split
    · rename_i hr
      show nlcFr t0 res = _
      unfold nlcFr; rw [fl.2]
      by_cases h : s.firstReducible = INVALID_REF
      · simp only [h, beq_self_eq_true, ite_true, hr, and_self]
      · simp [h]
    · rename_i hr
      rw [ite_eq_right (fun e => hr e.1)]; exact fl.2
  generalize nlcTailG t0 orig red res lits = R at hq hSa hSw hli hfr
  have hlive : ∀ x, R.LiveRef x ↔ s.LiveRef x ∨ x = res := fun x => by
    rw [← w3 x]; unfold LiveRef refsL; rw [hSa]
  have hred : ∀ x, s.LiveRef x → R.arena.redundant x = s.arena.redundant x := fun x hx => by
    rw [hSa, f2]; exact redundant_of_word0 (hA.oldReads hs.layout hx.1).1
  have hlt : ∀ x ∈ s.refsL, x < res := fun x hx => by
    have h1 := hs.layout.mem_bounds hx
    have h2 := Arena.wardsOfClause_pos (s.arena.ext x)
    have h3 := hA.ref
    exact UInt32.lt_iff_toNat_lt.mpr (by omega)
  have hRr : R.refsL = s.refsL ++ [res] := by unfold refsL; rw [hSa, f2, hch]
  refine hx.append (red := red) hlive hred (by rw [hSa, f2]; exact alloc_redundant hA) hlt hok'
    (fun x hx => by rw [hRr]; exact List.mem_append_left _ hx) (by rw [hRr]; simp) hli hfr
    (fun x hx' => by unfold clauseL at *; rw [hSa]; exact w4 x hx')
    (by unfold clauseL at *; rw [hSa]; rw [w5]; exact hnt) (fun a c hac => (w2 a c).mp ?_)
    (fun x hx => by rw [hSa, f2]; unfold Arena.reason Arena.flag; rw [(hA.oldReads hs.layout hx.1).1])
    (by rw [hSa, f2]; exact hA.newReason)
  unfold BinWatched entries watchesOf at hac ⊢; rw [← hSw]; exact hac

end Solver
end LeanKissat
