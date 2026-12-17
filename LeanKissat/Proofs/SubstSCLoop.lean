import LeanKissat.Proofs.SubstSC

/-!
# The loop of `substitute_clauses`

`SCI`: the invariant of the loop over the clauses from the state `u0` (binary watches only). Every
processed live clause is garbage (satisfied, tautological or replaced by a binary clause), waits as
a unit to be removed, or is rewritten to unassigned representatives (`Fate`).
-/

namespace LeanKissat
namespace Solver
open Arena

section Defs
variable {Φ : (Nat → Bool) → Prop}

theorem layoutFrom_sorted {a : Arena} : ∀ (L : List Ref) (r : Ref), LayoutFrom a r L →
    (∀ x ∈ L, r.toNat ≤ x.toNat) ∧ L.Pairwise (fun x y => x.toNat < y.toNat) := by
  intro L
  induction L with
  | nil => intro r _; exact ⟨by simp, List.Pairwise.nil⟩
  | cons r' rs ih =>
    intro r h
    obtain ⟨e, -, -, hn, h'⟩ := h
    obtain ⟨i1, i2⟩ := ih _ h'
    have hw := wardsOfClause_pos (a.ext r)
    refine ⟨fun x hx => ?_, List.Pairwise.cons (fun y hy => ?_) i2⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [e]; exact Nat.le_refl _
      · have := i1 x hx; omega
    · have := i1 y hy; rw [e]; omega

theorem Layout.nodup {a : Arena} (h : a.Layout) : (a.chain 0 a.sizeWards).Nodup :=
  (layoutFrom_sorted _ _ h.chain).2.imp (fun h e => by rw [e] at h; omega)

theorem implied_rewrite {C D : List Lit} (hC : Implied Φ C)
    (h : ∀ x ∈ C, Implied Φ [NOT x] ∨ ∃ y ∈ D, Equiv Φ x y) : Implied Φ D := by
  intro β hβ
  obtain ⟨x, hx, hv⟩ := hC β hβ
  rcases h x hx with h1 | ⟨y, hy, he⟩
  · obtain ⟨z, hz, hz'⟩ := h1 β hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz
    rw [litVal_NOT, hv] at hz'; simp at hz'
  · exact ⟨y, hy, by rw [← he.val hβ]; exact hv⟩

theorem false_implied {Y : Solver} (hY : SearchInv Φ Y) (h0 : Y.level = 0) {x : Lit} (hx : Y.IsFalse x) :
    Implied Φ [NOT x] := by
  have hc := hY.inv.core
  have ht : Y.IsTrue (NOT x) := (hc.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hx)
  exact hY.inv.roots _ ht (by have := hY.inv.levelOK.trueLe _ ht; rw [h0] at this; simpa using this)

theorem implied_not_equiv {x y : Lit} (h : Implied Φ [NOT y]) (he : Equiv Φ x y) : Implied Φ [NOT x] := by
  intro β hβ
  obtain ⟨z, hz, hv⟩ := h β hβ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz
  exact ⟨NOT x, by simp, by rw [litVal_NOT] at hv ⊢; rw [he.val hβ]; exact hv⟩

/-- The representatives at the state before `substitute_clauses`. -/
structure RepB (Φ : (Nat → Bool) → Prop) (u0 : Solver) (n : Nat) (repr : Array UInt32) : Prop where
  lt : ∀ l : Lit, l.toNat < n → (rpA repr l).toNat < n
  idem : ∀ l : Lit, l.toNat < n → rpA repr (rpA repr l) = rpA repr l
  equiv : ∀ l : Lit, l.toNat < n → Equiv Φ l (rpA repr l)
  nv : ∀ l : Lit, l.toNat < n → rpA repr l ≠ l → nvF u0.flags u0.asg (IDX (rpA repr l)).toNat = false

/-- `y` is the representative of a literal of `L`. -/
def InRep (repr : Array UInt32) (L : List Lit) (y : Lit) : Prop := ∃ x ∈ L, rpA repr x = y

/-- A binary clause of the loop. -/
def BinF (Φ : (Nat → Bool) → Prop) (u0 : Solver) (n : Nat) (a b : Lit) : Prop :=
  a.toNat < n ∧ b.toNat < n ∧ a ≠ b ∧ Implied Φ [a, b] ∧ nvF u0.flags u0.asg (IDX a).toNat = false ∧
  nvF u0.flags u0.asg (IDX b).toNat = false ∧ (u0.IsFalse b → u0.IsTrue a) ∧ (u0.IsFalse a → u0.IsTrue b) ∧
  b ≠ NOT a

/-- A unit of the loop. -/
def UnitF (Φ : (Nat → Bool) → Prop) (u0 : Solver) (repr : Array UInt32) (n : Nat) (u : Lit) : Prop :=
  Implied Φ [u] ∧ u.toNat < n ∧ nvF u0.flags u0.asg (IDX u).toNat = false ∧ rpA repr u = u ∧
  ¬ u0.IsTrue u ∧ ¬ u0.IsFalse u

/-- What became of the live clause `r` of `u0` in `t`. -/
def Fate (u0 t : Solver) (repr : Array UInt32) (n : Nat) (units : List Lit) (gl : List Ref) (r : Ref) : Prop :=
  (t.arena.garbage r = true ∧ ((∃ x ∈ u0.clauseL r, u0.IsTrue x ∨ u0.IsTrue (rpA repr x)) ∨
     (∃ x ∈ u0.clauseL r, ∃ y ∈ u0.clauseL r, rpA repr y = NOT (rpA repr x)) ∨
     (∃ a b, t.BinWatched a b ∧ InRep repr (u0.clauseL r) a ∧ InRep repr (u0.clauseL r) b))) ∨
  (t.arena.garbage r = false ∧ t.arena.redundant r = u0.arena.redundant r ∧ t.arena.reason r = u0.arena.reason r ∧
     t.clauseL r = u0.clauseL r ∧ r ∈ gl ∧ ∃ u ∈ units, InRep repr (u0.clauseL r) u) ∨
  (t.arena.garbage r = false ∧ t.arena.redundant r = u0.arena.redundant r ∧ t.arena.reason r = u0.arena.reason r ∧
     (∀ y ∈ t.clauseL r, InRep repr (u0.clauseL r) y ∧ ¬ u0.IsTrue y ∧ ¬ u0.IsFalse y ∧ rpA repr y = y ∧
       y.toNat < n) ∧
     (t.clauseL r).Nodup ∧ NoTaut (t.clauseL r) ∧ 3 ≤ (t.arena.size r).toNat ∧
     (∀ x ∈ u0.clauseL r, u0.IsFalse x ∨ u0.IsFalse (rpA repr x) ∨ rpA repr x ∈ t.clauseL r))

theorem Fate.mono {u0 t t' : Solver} {repr : Array UInt32} {n : Nat} {units units' : List Lit}
    {gl gl' : List Ref} {r : Ref} (h : Fate u0 t repr n units gl r)
    (hw : t'.arena.word0 r = t.arena.word0 r) (hs : t'.arena.size r = t.arena.size r)
    (hl : t'.arena.litsL r = t.arena.litsL r) (hb : ∀ a b, t.BinWatched a b → t'.BinWatched a b)
    (hu : ∀ u ∈ units, u ∈ units') (hg : ∀ c ∈ gl, c ∈ gl') : Fate u0 t' repr n units' gl' r := by
  have eg : t'.arena.garbage r = t.arena.garbage r := garbage_of_word0 hw
  have er : t'.arena.redundant r = t.arena.redundant r := redundant_of_word0 hw
  have ec : t'.clauseL r = t.clauseL r := by rw [clauseL_eq_litsL, clauseL_eq_litsL, hl]
  have es : t'.arena.reason r = t.arena.reason r := flag_eq_of_word0 hw _
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h2', h3, h4, u, hu', h5⟩ | ⟨h1, h2, h2', h3, h4, h4', h5, h6⟩
  · refine Or.inl ⟨by rw [eg]; exact h1, ?_⟩
    rcases h2 with h2 | h2 | ⟨a, b, hab, ha, hb'⟩
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨a, b, hb a b hab, ha, hb'⟩)
  · exact Or.inr (Or.inl ⟨by rw [eg]; exact h1, by rw [er]; exact h2, by rw [es]; exact h2', by rw [ec]; exact h3,
      hg _ h4, u, hu u hu', h5⟩)
  · refine Or.inr (Or.inr ⟨by rw [eg]; exact h1, by rw [er]; exact h2, by rw [es]; exact h2', by rw [ec]; exact h3,
      by rw [ec]; exact h4,
      by rw [ec]; exact h4',
      by rw [hs]; exact h5, by rw [ec]; exact h6⟩)

/-- The invariant of the loop of `substitute_clauses` from `u0` after the clauses `P`, before
  `L`. -/
structure SCI (Φ : (Nat → Bool) → Prop) (u0 : Solver) (repr : Array UInt32) (n : Nat) (P L : List Ref) (t : Solver)
    (units : Array Lit) (gl : Array Ref) : Prop where
  split : u0.refsL = P ++ L
  frame : stF t = stF u0
  actF : actF t.flags = actF u0.flags
  fxS : fxS t.flags = fxS u0.flags
  marks0 : ∀ j, t.marks.get! j = 0
  marksSz : t.marks.size = u0.marks.size
  lay : t.arena.Layout
  chain : t.arena.chain 0 t.arena.sizeWards = u0.arena.chain 0 u0.arena.sizeWards
  todo : ∀ r ∈ L, t.arena.word0 r = u0.arena.word0 r ∧ t.arena.size r = u0.arena.size r ∧
    t.arena.litsL r = u0.arena.litsL r
  gar : ∀ r ∈ P, u0.arena.garbage r = true → t.arena.garbage r = true
  fate : ∀ r ∈ P, u0.arena.garbage r = false → Fate u0 t repr n units.toList gl.toList r
  words : ∀ l, WordsOK (t.watchesOf l).data.toList
  allBin : AllBin t n
  hi : ∀ j, n ≤ j → t.watches[j]! = u0.watches[j]!
  wsz : t.watches.size = u0.watches.size
  bin : ∀ a b, t.BinWatched a b → BinF Φ u0 n a b ∧ t.BinWatched b a
  cnt : ∀ a b, (t.entries a).count (.bin b) = (t.entries b).count (.bin a)
  mono : ∀ a b, u0.BinWatched a b → t.BinWatched a b
  uok : ∀ u ∈ units.toList, UnitF Φ u0 repr n u
  garb : ∀ c ∈ gl.toList, c ∈ P ∧ u0.arena.garbage c = false ∧ ∃ u ∈ units.toList, InRep repr (u0.clauseL c) u
  newb : ∀ a b, t.BinWatched a b → u0.BinWatched a b ∨ (rpA repr a = a ∧ rpA repr b = b)

theorem sci_init {u0 : Solver} {repr : Array UInt32} {n : Nat} (hB : BSt Φ u0) (hn : n = 2 * u0.vars.toNat) :
    SCI Φ u0 repr n [] u0.refsL u0 #[] #[] := by
  have hY := hB.shd
  have hws := hY.inv.ws
  have hl0 : (sh u0).level = 0 := hB.level
  have hp : (sh u0).propagate = (sh u0).trailL.length := hB.prop
  refine ⟨rfl, rfl, rfl, rfl, hY.marks.1, rfl, hB.lay, rfl, fun r _ => ⟨rfl, rfl, rfl⟩,
    fun r h => absurd h (by simp), fun r h => absurd h (by simp), hws.words, by rw [hn]; exact hB.allBin,
    fun _ _ => rfl, rfl, fun a b hab => ?_, hws.binCnt, fun _ _ h => h, fun u h => by simp at h,
    fun c h => by simp at h, fun _ _ h => Or.inl h⟩
  obtain ⟨h1, h2, h3, h4⟩ := hws.bin a b hab
  have hd := hY.act.db [a, b] (Or.inr ⟨a, b, hab, rfl⟩)
  refine ⟨⟨by rw [hn]; exact validLit_lt h2, by rw [hn]; exact validLit_lt h3, h4,
    hY.inv.db [a, b] (Or.inr ⟨a, b, hab, rfl⟩), hd a (by simp) h2, hd b (by simp) h3,
    fun hf => binComp_of (Y := sh u0) hY hl0 hp hab hf, fun hf => binComp_of (Y := sh u0) hY hl0 hp h1 hf,
    hY.x.btaut a b hab⟩, h1⟩

/-- One clause of the loop: the bookkeeping. -/
theorem sci_next {u0 t t' : Solver} {repr : Array UInt32} {n : Nat} {P cs : List Ref} {c : Ref}
    {units units' : Array Lit} {gl gl' : Array Ref}
    (hI : SCI Φ u0 repr n P (c :: cs) t units gl) (hnd : (P ++ c :: cs).Nodup)
    (fr : stF t' = stF u0) (fa : actF t'.flags = actF u0.flags) (ff : fxS t'.flags = fxS u0.flags)
    (fm : ∀ j, t'.marks.get! j = 0) (fms : t'.marks.size = u0.marks.size) (fl : t'.arena.Layout)
    (fc : t'.arena.chain 0 t'.arena.sizeWards = u0.arena.chain 0 u0.arena.sizeWards)
    (fo : ∀ r ∈ u0.refsL, r ≠ c → t'.arena.word0 r = t.arena.word0 r ∧ t'.arena.size r = t.arena.size r ∧
      t'.arena.litsL r = t.arena.litsL r)
    (fg : u0.arena.garbage c = true → t'.arena.garbage c = true)
    (ffate : u0.arena.garbage c = false → Fate u0 t' repr n units'.toList gl'.toList c)
    (fw : ∀ l, WordsOK (t'.watchesOf l).data.toList) (fab : AllBin t' n)
    (fhi : ∀ j, n ≤ j → t'.watches[j]! = u0.watches[j]!) (fwsz : t'.watches.size = u0.watches.size)
    (fbin : ∀ a b, t'.BinWatched a b → BinF Φ u0 n a b ∧ t'.BinWatched b a)
    (fcnt : ∀ a b, (t'.entries a).count (.bin b) = (t'.entries b).count (.bin a))
    (fmono : ∀ a b, t.BinWatched a b → t'.BinWatched a b)
    (fu : ∀ u ∈ units.toList, u ∈ units'.toList) (fu' : ∀ u ∈ units'.toList, UnitF Φ u0 repr n u)
    (fgl : ∀ x ∈ gl.toList, x ∈ gl'.toList) (fgl' : ∀ x ∈ gl'.toList, x ∈ gl.toList ∨ x = c)
    (fglc : c ∈ gl'.toList → u0.arena.garbage c = false ∧ ∃ u ∈ units'.toList, InRep repr (u0.clauseL c) u)
    (fnewb : ∀ a b, t'.BinWatched a b → u0.BinWatched a b ∨ (rpA repr a = a ∧ rpA repr b = b)) :
    SCI Φ u0 repr n (P ++ [c]) cs t' units' gl' := by
  have hcP : c ∉ P := fun h => (List.nodup_append.mp hnd).2.2 c h c (by simp) rfl
  have hcs : c ∉ cs := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hmemP : ∀ r ∈ P, r ∈ u0.refsL := fun r h => by rw [hI.split]; exact List.mem_append_left _ h
  have hmemL : ∀ r ∈ cs, r ∈ u0.refsL := fun r h => by
    rw [hI.split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  refine ⟨by rw [hI.split]; simp, fr, fa, ff, fm, fms, fl, fc, fun r hr => ?_, fun r hr hg => ?_,
    fun r hr hg => ?_, fw, fab, fhi, fwsz, fbin, fcnt, fun a b h => fmono a b (hI.mono a b h), fu', fun x hx => ?_,
    fnewb⟩
  · have hne : r ≠ c := fun e => hcs (e ▸ hr)
    obtain ⟨o1, o2, o3⟩ := fo r (hmemL r hr) hne
    obtain ⟨t1, t2, t3⟩ := hI.todo r (List.mem_cons_of_mem _ hr)
    exact ⟨o1.trans t1, o2.trans t2, o3.trans t3⟩
  · rcases List.mem_append.mp hr with hr | hr
    · have hne : r ≠ c := fun e => hcP (e ▸ hr)
      have := hI.gar r hr hg
      rw [garbage_of_word0 (fo r (hmemP r hr) hne).1]; exact this
    · simp at hr; subst hr; exact fg hg
  · rcases List.mem_append.mp hr with hr | hr
    · have hne : r ≠ c := fun e => hcP (e ▸ hr)
      obtain ⟨o1, o2, o3⟩ := fo r (hmemP r hr) hne
      exact (hI.fate r hr hg).mono o1 o2 o3 fmono fu fgl
    · simp at hr; subst hr; exact ffate hg
  · rcases fgl' x hx with h | rfl
    · obtain ⟨g1, g2, u, hu, g3⟩ := hI.garb x h
      exact ⟨List.mem_append_left _ g1, g2, u, fu u hu, g3⟩
    · exact ⟨by simp, fglc hx⟩

theorem BinF.symm {u0 : Solver} {n : Nat} {a b : Lit} (h : BinF Φ u0 n a b) : BinF Φ u0 n b a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h2, h1, Ne.symm h3, h4.perm (fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl <;> simp), h6, h5, h8, h7,
    fun e => h9 (by rw [e, NOT_NOT])⟩

theorem arr_modify_ne (arr : Array WVec) (k j : Nat) (f : WVec → WVec) (h : k ≠ j) :
    (arr.modify k f)[j]! = arr[j]! := by
  by_cases hj : j < arr.size
  · rw [getElem!_pos _ j (by simpa using hj), getElem!_pos arr j hj, Array.getElem_modify]; simp [h]
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg arr j hj]

theorem arr_modify_eq (arr : Array WVec) (k : Nat) (f : WVec → WVec) (hk : k < arr.size) :
    (arr.modify k f)[k]! = f arr[k]! := by
  rw [getElem!_pos _ k (by simpa using hk), getElem!_pos arr k hk, Array.getElem_modify]; simp

theorem allBin_push {t : Solver} {n : Nat} (hab : AllBin t n) {l o : Lit} (hl : l.toNat < t.watches.size)
    (ho : o.toNat < n) (hn31 : n < 2 ^ 31) : AllBin (t.watchOther l o) n := by
  intro i hi
  show WAllBin (t.watches.modify l.toNat (·.push (binaryWatch o)))[i]! n
  by_cases e : l.toNat = i
  · subst e
    rw [arr_modify_eq _ _ _ hl]
    intro w hw
    simp only [WVec.push, Array.toList_push, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hab _ hi w hw
    · exact ⟨binary_is_binary o (by omega), by rw [watchLit_binary o (by omega)]; exact ho⟩
  · rw [arr_modify_ne _ _ _ _ e]; exact hab i hi

theorem hi_push {t : Solver} {n : Nat} {l o : Lit} (hl : l.toNat < n) :
    ∀ j, n ≤ j → (t.watchOther l o).watches[j]! = t.watches[j]! := by
  intro j hj
  show (t.watches.modify l.toNat (·.push (binaryWatch o)))[j]! = _
  exact arr_modify_ne _ _ _ _ (by omega)

theorem count_ite_bin' (P : Prop) [Decidable P] (y z : Lit) :
    (if P then [WEntry.bin z] else []).count (.bin y) = if P ∧ z = y then 1 else 0 := by
  by_cases hP : P <;> by_cases e : z = y <;> simp [hP, e]

/-- Adding a binary clause in the loop. -/
theorem sc_addBin {u0 t : Solver} {n : Nat} {a b : Lit}
    (hn31 : n < 2 ^ 31) (hnw : n ≤ t.watches.size)
    (hw : ∀ l, WordsOK (t.watchesOf l).data.toList) (hab : AllBin t n)
    (hbin : ∀ x y, t.BinWatched x y → BinF Φ u0 n x y ∧ t.BinWatched y x)
    (hcnt : ∀ x y, (t.entries x).count (.bin y) = (t.entries y).count (.bin x))
    (hF : BinF Φ u0 n a b) :
    (∀ l, WordsOK ((t.newBinaryClause a b).watchesOf l).data.toList) ∧ AllBin (t.newBinaryClause a b) n ∧
    (∀ j, n ≤ j → (t.newBinaryClause a b).watches[j]! = t.watches[j]!) ∧
    (t.newBinaryClause a b).watches.size = t.watches.size ∧
    (∀ x y, (t.newBinaryClause a b).BinWatched x y → BinF Φ u0 n x y ∧ (t.newBinaryClause a b).BinWatched y x) ∧
    (∀ x y, ((t.newBinaryClause a b).entries x).count (.bin y) = ((t.newBinaryClause a b).entries y).count (.bin x)) ∧
    (∀ x y, t.BinWatched x y → (t.newBinaryClause a b).BinWatched x y) ∧ (t.newBinaryClause a b).BinWatched a b ∧
    (∀ x y, (t.newBinaryClause a b).BinWatched x y → t.BinWatched x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  have hF' := hF
  obtain ⟨ha, hb, hne, -⟩ := hF
  obtain ⟨F1, F2, F3, F4⟩ := newBinaryClause_frame t a b
  obtain ⟨W1, W2, W3⟩ := watchBinary_entries t a b (by omega) (by omega) (by omega) (by omega) hw
  have hE : ∀ l, (t.newBinaryClause a b).entries l =
      t.entries l ++ (if l = a then [WEntry.bin b] else []) ++ (if l = b then [WEntry.bin a] else []) := by
    intro l
    have : (t.newBinaryClause a b).entries l = (t.watchBinary a b).entries l := by unfold entries watchesOf; rw [F2]
    rw [this]; exact W2 l
  have hB : ∀ x y, (t.newBinaryClause a b).BinWatched x y ↔ t.BinWatched x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y; unfold BinWatched; rw [hE]
    simp only [List.mem_append]
    constructor
    · rintro ((h1 | h1) | h1)
      · exact Or.inl h1
      · split at h1
        · simp at h1; exact Or.inr (Or.inl ⟨‹_›, h1⟩)
        · simp at h1
      · split at h1
        · simp at h1; exact Or.inr (Or.inr ⟨‹_›, h1⟩)
        · simp at h1
    · rintro (h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (by simp))
      · exact Or.inr (by simp)
  have hwA : (t.watchBinary a b).watches = ((t.watchOther a b).watchOther b a).watches := rfl
  refine ⟨fun l => ?_, ?_, fun j hj => ?_, by rw [F2, W3], fun x y hxy => ?_, fun x y => ?_,
    fun x y h => (hB x y).mpr (Or.inl h), (hB a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun x y h => (hB x y).mp h⟩
  · have := W1 l; unfold watchesOf at *; rw [F2]; exact this
  · intro i hi; rw [F2, hwA]
    have h1 := allBin_push hab (l := a) (o := b) (by omega) hb hn31
    have hs1 : (t.watchOther a b).watches.size = t.watches.size := modifyWatches_size' _ _ _
    exact allBin_push h1 (l := b) (o := a) (by rw [hs1]; omega) ha hn31 i hi
  · rw [F2, hwA, hi_push hb j hj, hi_push ha j hj]
  · rcases (hB x y).mp hxy with h1 | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · obtain ⟨k1, k2⟩ := hbin x y h1
      exact ⟨k1, (hB y x).mpr (Or.inl k2)⟩
    · rw [e1, e2]; exact ⟨hF', (hB b a).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · rw [e1, e2]; exact ⟨hF'.symm, (hB a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · rw [hE, hE]
    simp only [List.count_append, count_ite_bin']
    have := hcnt x y
    have k1 : (if x = a ∧ b = y then 1 else 0) = (if y = b ∧ a = x then 1 else 0) := by
      by_cases h1 : x = a ∧ b = y
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.2.symm, h1.1.symm⟩]
      · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 ⟨h2.2.symm, h2.1.symm⟩)]
    have k2 : (if x = b ∧ a = y then 1 else 0) = (if y = a ∧ b = x then 1 else 0) := by
      by_cases h1 : x = b ∧ a = y
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.2.symm, h1.1.symm⟩]
      · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 ⟨h2.2.symm, h2.1.symm⟩)]
    omega

/-- The scan of a clause of the loop, relative to `u0`. -/
theorem sc_scan {u0 t : Solver} {repr : Array UInt32} {n : Nat} {P cs : List Ref} {c : Ref}
    {units : Array Lit} {gl : Array Ref} (hB : BSt Φ u0) (hRB : RepB Φ u0 n repr) (hn : n = 2 * u0.vars.toNat)
    (hI : SCI Φ u0 repr n P (c :: cs) t units gl) (hg0 : u0.arena.garbage c = false) :
    ScanOut t repr c n t.marks.size (scScan t repr c 0 { marks := t.marks }) ∧ t.clauseL c = u0.clauseL c ∧
    t.arena.size c = u0.arena.size c ∧ t.arena.word0 c = u0.arena.word0 c ∧ t.asg = u0.asg ∧ t.vars = u0.vars ∧
    n ≤ t.marks.size ∧ t.Core := by
  obtain ⟨g1, g2, g3⟩ := hI.todo c (List.mem_cons_self ..)
  have ha : t.asg = u0.asg := by have := congrArg Solver.asg hI.frame; exact this
  have hv : t.vars = u0.vars := by have := congrArg Solver.vars hI.frame; exact this
  have hlive : u0.LiveRef c := ⟨by rw [hI.split]; simp, hg0⟩
  have hcl : t.clauseL c = u0.clauseL c := by rw [clauseL_eq_litsL, clauseL_eq_litsL, g3]
  have hc : t.Core := core_congr (t := t) (v := sh u0) ha hv hB.shd.inv.core
  have hnM : n ≤ t.marks.size := by rw [hI.marksSz, hn]; exact hB.shd.marks.2
  refine ⟨scScan_spec t repr c n t.marks.size hc (fun k hk => ?_) hnM 0 _ (Nat.zero_le _)
    ⟨rfl, rfl, fun y hy => by simp at hy, fun x hx => by simp [preL] at hx, by simp,
      ⟨rfl, fun j => by rw [hI.marks0 j]; simp⟩, fun _ _ => by simp [preL], by simp, fun x hx => by simp at hx⟩,
    hcl, g2, g1, ha, hv, hnM, hc⟩
  have hm : t.arena.lit c k ∈ u0.clauseL c := by rw [← hcl, clauseL_eq_litsL]; exact lit_mem_litsL _ _ _ hk
  have hlt : (t.arena.lit c k).toNat < n := by rw [hn]; exact validLit_lt ((hB.live c hlive).2.2 _ hm)
  exact ⟨hRB.lt _ hlt, hRB.idem _ hlt⟩

/-- Marking a clause of the loop as garbage. -/
theorem sc_markGarbage {t : Solver} {c : Ref} (hlay : t.arena.Layout) (hc : c ∈ t.arena.chain 0 t.arena.sizeWards) :
    stF (t.markClauseAsGarbage c) = stF t ∧ actF (t.markClauseAsGarbage c).flags = actF t.flags ∧
    fxS (t.markClauseAsGarbage c).flags = fxS t.flags ∧ (t.markClauseAsGarbage c).marks = t.marks ∧
    (t.markClauseAsGarbage c).watches = t.watches ∧ (t.markClauseAsGarbage c).arena.Layout ∧
    (t.markClauseAsGarbage c).arena.chain 0 (t.markClauseAsGarbage c).arena.sizeWards =
      t.arena.chain 0 t.arena.sizeWards ∧
    (t.markClauseAsGarbage c).arena.garbage c = true ∧
    (∀ x ∈ t.arena.chain 0 t.arena.sizeWards, x ≠ c → (t.markClauseAsGarbage c).arena.word0 x = t.arena.word0 x ∧
      (t.markClauseAsGarbage c).arena.size x = t.arena.size x ∧
      (t.markClauseAsGarbage c).arena.litsL x = t.arena.litsL x) ∧
    (∀ x ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage x = true →
      (t.markClauseAsGarbage c).arena.garbage x = true) := by
  obtain ⟨l1, l2, l3, l4⟩ := markClauseAsGarbage_lf t c
  obtain ⟨g1, g2, g3⟩ := setGarbage_gset hlay hc
  rw [← l2] at g1 g2 g3
  have hm : (t.markClauseAsGarbage c).marks = t.marks := by
    have := congrArg (fun x => x.2.2.2.2.2.2.1) l1; exact this
  refine ⟨stF_markClauseAsGarbage t c, l4, markClauseAsGarbage_fxS t c, hm, l3, g1.layout hlay, g1.chain hlay, g2,
    fun x hx hne => ⟨g3 x hx hne, (g1.size hlay hx).1, (g1.size hlay hx).2.2⟩, fun x hx h => (g1.flags hx).2.2 h⟩

theorem ScanOut.transfer {t u : Solver} {repr : Array UInt32} {c : Ref} {n M : Nat} {r : SCScan}
    (h : ScanOut t repr c n M r) (hcl : t.clauseL c = u.clauseL c) (ha : t.asg = u.asg)
    (hsz : t.arena.size c = u.arena.size c) : ScanOut u repr c n M r := by
  have hT : ∀ x, t.IsTrue x = u.IsTrue x := fun x => by unfold IsTrue; rw [ha]
  have hF : ∀ x, t.IsFalse x = u.IsFalse x := fun x => by unfold IsFalse; rw [ha]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [hcl, hT, hF] at h1 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7, by rw [← hsz]; exact h8, h9⟩

/-- The common context of a live clause of the loop. -/
structure SCtx (Φ : (Nat → Bool) → Prop) (u0 : Solver) (repr : Array UInt32) (n : Nat) (P cs : List Ref) (c : Ref)
    (t : Solver) (units : Array Lit) (gl : Array Ref) (r : SCScan) : Prop where
  bst : BSt Φ u0
  rep : RepB Φ u0 n repr
  hn : n = 2 * u0.vars.toNat
  inv : SCI Φ u0 repr n P (c :: cs) t units gl
  nd : (P ++ c :: cs).Nodup
  g0 : u0.arena.garbage c = false
  scan : ScanOut u0 repr c n t.marks.size r
  cl : t.clauseL c = u0.clauseL c
  sz : t.arena.size c = u0.arena.size c
  w0 : t.arena.word0 c = u0.arena.word0 c
  asg : t.asg = u0.asg
  vars : t.vars = u0.vars
  nM : n ≤ t.marks.size

theorem SCtx.cP {Φ : (Nat → Bool) → Prop} {u0 : Solver} {repr : Array UInt32} {n : Nat} {P cs : List Ref} {c : Ref}
    {t : Solver} {units : Array Lit} {gl : Array Ref} {r : SCScan} (h : SCtx Φ u0 repr n P cs c t units gl r) :
    c ∉ P := fun hc => (List.nodup_append.mp h.nd).2.2 c hc c (by simp) rfl

theorem SCtx.live {Φ : (Nat → Bool) → Prop} {u0 : Solver} {repr : Array UInt32} {n : Nat} {P cs : List Ref} {c : Ref}
    {t : Solver} {units : Array Lit} {gl : Array Ref} {r : SCScan} (h : SCtx Φ u0 repr n P cs c t units gl r) :
    u0.LiveRef c := ⟨by rw [h.inv.split]; simp, h.g0⟩

theorem SCtx.clear {Φ : (Nat → Bool) → Prop} {u0 : Solver} {repr : Array UInt32} {n : Nat} {P cs : List Ref} {c : Ref}
    {t : Solver} {units : Array Lit} {gl : Array Ref} {r : SCScan} (h : SCtx Φ u0 repr n P cs c t units gl r) :
    (r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks).size = u0.marks.size ∧
    ∀ j, (r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks).get! j = 0 := by
  rw [← Array.foldl_toList]
  obtain ⟨k1, k2⟩ := clear_marks h.scan.marks (fun y hy => by have := (h.scan.cl y hy).2.2.2.2; have := h.nM; omega)
  exact ⟨by rw [k1, h.inv.marksSz], k2⟩

section Cases
variable {u0 : Solver} {repr : Array UInt32} {n : Nat} {P cs : List Ref} {c : Ref} {t : Solver}
  {units : Array Lit} {gl : Array Ref} {r : SCScan}

theorem SCtx.cfacts (h : SCtx Φ u0 repr n P cs c t units gl r) :
    t.arena.garbage c = false ∧ t.arena.redundant c = u0.arena.redundant c ∧ 3 ≤ (u0.arena.size c).toNat ∧
    (∀ x ∈ u0.clauseL c, x.toNat < n) ∧ Implied Φ (u0.clauseL c) ∧
    (∀ x ∈ u0.clauseL c, nvF u0.flags u0.asg (IDX x).toNat = false) := by
  have hl := h.bst.live c h.live
  refine ⟨by rw [garbage_of_word0 h.w0]; exact h.g0, redundant_of_word0 h.w0, hl.1,
    fun x hx => by rw [h.hn]; exact validLit_lt (hl.2.2 x hx), h.bst.db c h.live, fun x hx => h.bst.act c h.live x hx⟩

/-- The literals of the result of the scan: implied with the clause, of variables that are not
  never-activated. -/
theorem SCtx.result (h : SCtx Φ u0 repr n P cs c t units gl r) (hst : r.satisfied = false ∧ r.tautological = false) :
    Implied Φ r.clause.toList ∧ ∀ y ∈ r.clause.toList, nvF u0.flags u0.asg (IDX y).toNat = false := by
  obtain ⟨-, -, -, hlt, himp, hact⟩ := h.cfacts
  refine ⟨implied_rewrite himp (fun x hx => ?_), fun y hy => ?_⟩
  · rcases h.scan.cover hst.1 hst.2 x hx with h1 | h1 | h1
    · exact Or.inl (false_implied (Y := sh u0) h.bst.shd h.bst.level h1)
    · exact Or.inl (implied_not_equiv (false_implied (Y := sh u0) h.bst.shd h.bst.level h1) (h.rep.equiv x (hlt x hx)))
    · exact Or.inr ⟨_, h1, h.rep.equiv x (hlt x hx)⟩
  · obtain ⟨⟨x, hx, rfl⟩, -⟩ := h.scan.cl y hy
    by_cases e : rpA repr x = x
    · rw [e]; exact hact x hx
    · exact h.rep.nv x (hlt x hx) e

/-- A clause of the loop without change. -/
theorem sc_case_same (h : SCtx Φ u0 repr n P cs c t units gl r) (hst : r.satisfied = false ∧ r.tautological = false)
    (hss : r.substitute = false ∧ r.shrink = false) :
    SCI Φ u0 repr n (P ++ [c]) cs { t with marks := r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks } units gl := by
  have hI := h.inv
  obtain ⟨cg, cr, c3, -, -, -⟩ := h.cfacts
  have hsame := h.scan.same hst.1 hst.2 hss.1 hss.2
  have hcl' : ({ t with marks := r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks } : Solver).clauseL c =
      r.clause.toList := by rw [show ({ t with marks := r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks } : Solver).clauseL c = t.clauseL c from rfl, h.cl, hsame]
  refine sci_next hI h.nd (by rw [stF_marks]; exact hI.frame) hI.actF hI.fxS h.clear.2 h.clear.1 hI.lay hI.chain
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun e => by rw [h.g0] at e; simp at e) (fun _ => ?_) hI.words hI.allBin hI.hi
    hI.wsz hI.bin hI.cnt (fun _ _ x => x) (fun _ x => x) hI.uok (fun _ x => x) (fun _ x => Or.inl x)
    (fun x => absurd (hI.garb c x).1 h.cP) hI.newb
  refine Or.inr (Or.inr ⟨cg, cr, flag_eq_of_word0 h.w0 ClauseHeader.reasonBit, fun y hy => ?_, by rw [hcl']; exact h.scan.nodup,
    by rw [hcl']; exact h.scan.nt hst.1 hst.2, by
    show 3 ≤ (t.arena.size c).toNat; rw [h.sz]; exact c3, fun x hx => by rw [hcl']; exact h.scan.cover hst.1 hst.2 x hx⟩)
  rw [hcl'] at hy
  exact h.scan.cl y hy

/-- A clause of the loop whose watches are unchanged. -/
theorem sc_samew {u0 t X : Solver} {repr : Array UInt32} {n : Nat} {P cs : List Ref} {c : Ref}
    {units : Array Lit} {gl : Array Ref} (hI : SCI Φ u0 repr n P (c :: cs) t units gl) (hwat : X.watches = t.watches) :
    (∀ l, WordsOK (X.watchesOf l).data.toList) ∧ AllBin X n ∧ (∀ j, n ≤ j → X.watches[j]! = u0.watches[j]!) ∧
    X.watches.size = u0.watches.size ∧ (∀ a b, X.BinWatched a b → BinF Φ u0 n a b ∧ X.BinWatched b a) ∧
    (∀ a b, (X.entries a).count (.bin b) = (X.entries b).count (.bin a)) ∧
    (∀ a b, t.BinWatched a b → X.BinWatched a b) ∧ (∀ a b, X.BinWatched a b → t.BinWatched a b) := by
  have hE : ∀ l, X.entries l = t.entries l := fun l => by unfold entries watchesOf; rw [hwat]
  have hW : ∀ a b, X.BinWatched a b ↔ t.BinWatched a b := fun a b => by unfold BinWatched; rw [hE]
  exact ⟨fun l => by unfold watchesOf; rw [hwat]; exact hI.words l, fun i hi => by rw [hwat]; exact hI.allBin i hi,
    fun j hj => by rw [hwat]; exact hI.hi j hj, by rw [hwat]; exact hI.wsz,
    fun a b hab => by rw [hW] at hab; rw [hW]; exact hI.bin a b hab, fun a b => by rw [hE, hE]; exact hI.cnt a b,
    fun a b hab => (hW a b).mpr hab, fun a b hab => (hW a b).mp hab⟩

/-- A satisfied or tautological clause of the loop. -/
theorem sc_case_sat (h : SCtx Φ u0 repr n P cs c t units gl r) (hst : (r.satisfied || r.tautological) = true) :
    SCI Φ u0 repr n (P ++ [c]) cs
      { t.markClauseAsGarbage c with marks := r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks } units gl := by
  have hI := h.inv
  have hct : c ∈ t.arena.chain 0 t.arena.sizeWards := by rw [hI.chain]; exact h.live.1
  obtain ⟨m1, m2, m3, -, m5, m6, m7, m8, m9, -⟩ := sc_markGarbage hI.lay hct
  have hcl := h.clear
  generalize t.markClauseAsGarbage c = X at m1 m2 m3 m5 m6 m7 m8 m9
  generalize r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks = M at hcl
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := sc_samew (X := { X with marks := M }) hI m5
  refine sci_next hI h.nd (by rw [stF_marks, m1]; exact hI.frame) (by rw [← hI.actF]; exact m2)
    (by rw [← hI.fxS]; exact m3) hcl.2 hcl.1 m6 (by rw [← hI.chain]; exact m7)
    (fun x hx hne => m9 x (by rw [hI.chain]; exact hx) hne) (fun e => by rw [h.g0] at e; simp at e)
    (fun _ => ?_) w1 w2 w3 w4 w5 w6 w7 (fun _ x => x) hI.uok (fun _ x => x) (fun _ x => Or.inl x)
    (fun x => absurd (hI.garb c x).1 h.cP) (fun a b hab => hI.newb a b (w8 a b hab))
  refine Or.inl ⟨m8, ?_⟩
  cases hs : r.satisfied
  · have ht : r.tautological = true := by simpa [hs] using hst
    exact Or.inr (Or.inl (h.scan.taut hs ht))
  · exact Or.inl (h.scan.sat hs)

/-- A clause of the loop that becomes a unit. -/
theorem sc_case_unit (h : SCtx Φ u0 repr n P cs c t units gl r) (hst : r.satisfied = false ∧ r.tautological = false)
    (h1 : r.clause.size = 1) :
    SCI Φ u0 repr n (P ++ [c]) cs { t with marks := r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks }
      (units.push r.clause[0]!) (gl.push c) := by
  have hI := h.inv
  obtain ⟨cg, cr, -, -, -, -⟩ := h.cfacts
  obtain ⟨ri, ra⟩ := h.result hst
  have hcl1 : r.clause.toList = [r.clause[0]!] := by
    apply List.ext_getElem
    · simp [h1]
    · intro k hk _
      have : k = 0 := by simp [h1] at hk; omega
      subst this; simp [getElem!_pos r.clause 0 (by omega)]
  have hu : r.clause[0]! ∈ r.clause.toList := by rw [hcl1]; simp
  obtain ⟨⟨x, hx, hxe⟩, u2, u3, u4, u5⟩ := h.scan.cl _ hu
  have hUF : UnitF Φ u0 repr n r.clause[0]! := ⟨by rw [← hcl1]; exact ri, u5, ra _ hu, u4, u2, u3⟩
  refine sci_next hI h.nd (by rw [stF_marks]; exact hI.frame) hI.actF hI.fxS h.clear.2 h.clear.1 hI.lay hI.chain
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun e => by rw [h.g0] at e; simp at e) (fun _ => ?_) hI.words hI.allBin hI.hi
    hI.wsz hI.bin hI.cnt (fun _ _ x => x) (fun u hu' => by simp [hu']) (fun u hu' => ?_) (fun x hx' => by simp [hx'])
    (fun x hx' => by simpa using hx') (fun _ => ⟨h.g0, r.clause[0]!, by simp, x, hx, hxe⟩) hI.newb
  · exact Or.inr (Or.inl ⟨cg, cr, flag_eq_of_word0 h.w0 ClauseHeader.reasonBit, h.cl, by simp, r.clause[0]!, by simp, x, hx, hxe⟩)
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu'
    rcases hu' with hu' | rfl
    · exact hI.uok u hu'
    · exact hUF

/-- An empty clause in the loop refutes the formula. -/
theorem sc_case_empty (h : SCtx Φ u0 repr n P cs c t units gl r) (hst : r.satisfied = false ∧ r.tautological = false)
    (h0 : r.clause.size = 0) : ¬ ∃ β, Φ β := by
  obtain ⟨ri, -⟩ := h.result hst
  have : r.clause.toList = [] := List.eq_nil_of_length_eq_zero (by simp [h0])
  rw [this] at ri
  rintro ⟨β, hβ⟩
  obtain ⟨x, hx, -⟩ := ri β hβ
  simp at hx

/-- A clause of the loop that becomes a binary clause. -/
theorem sc_case_bin (h : SCtx Φ u0 repr n P cs c t units gl r) (hst : r.satisfied = false ∧ r.tautological = false)
    (h2 : r.clause.size = 2) :
    SCI Φ u0 repr n (P ++ [c]) cs
      { (t.newBinaryClause r.clause[0]! r.clause[1]!).markClauseAsGarbage c with
        marks := r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks } units gl := by
  have hI := h.inv
  obtain ⟨ri, ra⟩ := h.result hst
  have hcl2 : r.clause.toList = [r.clause[0]!, r.clause[1]!] := by
    apply List.ext_getElem
    · simp [h2]
    · intro k hk _
      have hk2 : k < 2 := by simp [h2] at hk; omega
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · simp [getElem!_pos r.clause 0 (by omega)]
      · simp [getElem!_pos r.clause 1 (by omega)]
  have ha : r.clause[0]! ∈ r.clause.toList := by rw [hcl2]; simp
  have hb : r.clause[1]! ∈ r.clause.toList := by rw [hcl2]; simp
  obtain ⟨ia, a2, a3, -, a5⟩ := h.scan.cl _ ha
  obtain ⟨ib, b2, b3, -, b5⟩ := h.scan.cl _ hb
  have hne : r.clause[0]! ≠ r.clause[1]! := by
    have := h.scan.nodup; rw [hcl2] at this; simpa using this
  have hF : BinF Φ u0 n r.clause[0]! r.clause[1]! :=
    ⟨a5, b5, hne, by rw [← hcl2]; exact ri, ra _ ha, ra _ hb, fun hf => absurd hf b3, fun hf => absurd hf a3,
      fun e => (h.scan.nt hst.1 hst.2) _ ha (by rw [← e]; exact hb)⟩
  have hn31 : n < 2 ^ 31 := by have := h.bst.shd.inv.ws.varsBound; rw [h.hn]; simp only [sh] at this; omega
  have hnw : n ≤ t.watches.size := by rw [hI.wsz, h.hn]; exact h.bst.shd.inv.ws.watchesSize
  obtain ⟨A1, A2, A3, A4, A5, A6, A7, A8, A9⟩ := sc_addBin hn31 hnw hI.words hI.allBin hI.bin hI.cnt hF
  obtain ⟨F1, -, F3, F4⟩ := newBinaryClause_frame t r.clause[0]! r.clause[1]!
  have hs1 := stF_newBinaryClause t r.clause[0]! r.clause[1]!
  generalize t.newBinaryClause r.clause[0]! r.clause[1]! = T1 at A1 A2 A3 A4 A5 A6 A7 A8 A9 F1 F3 F4 hs1
  have hct : c ∈ T1.arena.chain 0 T1.arena.sizeWards := by rw [F1, hI.chain]; exact h.live.1
  obtain ⟨m1, m2, m3, -, m5, m6, m7, m8, m9, -⟩ := sc_markGarbage (by rw [F1]; exact hI.lay) hct
  have hcl := h.clear
  generalize T1.markClauseAsGarbage c = X at m1 m2 m3 m5 m6 m7 m8 m9
  generalize r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks = M at hcl
  have hE : ∀ l, ({ X with marks := M } : Solver).entries l = T1.entries l := fun l => by
    unfold entries watchesOf; rw [show ({ X with marks := M } : Solver).watches = T1.watches from m5]
  have hW : ∀ a b, ({ X with marks := M } : Solver).BinWatched a b ↔ T1.BinWatched a b := fun a b => by
    unfold BinWatched; rw [hE]
  have hwat : ({ X with marks := M } : Solver).watches = T1.watches := m5
  refine sci_next hI h.nd (by rw [stF_marks, m1, hs1]; exact hI.frame) (by rw [m2, F3]; exact hI.actF)
    (by rw [m3, F4]; exact hI.fxS) hcl.2 hcl.1 m6 (by rw [m7, F1]; exact hI.chain)
    (fun x hx hne' => by rw [← F1]; exact m9 x (by rw [F1, hI.chain]; exact hx) hne')
    (fun e => by rw [h.g0] at e; simp at e) (fun _ => ?_)
    (fun l => by unfold watchesOf; rw [hwat]; exact A1 l) (fun i hi => by rw [hwat]; exact A2 i hi)
    (fun j hj => by rw [hwat, A3 j hj]; exact hI.hi j hj) (by rw [hwat, A4]; exact hI.wsz)
    (fun a b hab => by rw [hW] at hab; rw [hW]; exact A5 a b hab) (fun a b => by rw [hE, hE]; exact A6 a b)
    (fun a b hab => (hW a b).mpr (A7 a b hab)) (fun _ x => x) hI.uok (fun _ x => x) (fun _ x => Or.inl x)
    (fun x => absurd (hI.garb c x).1 h.cP) (fun x y hxy => ?_)
  rotate_left
  · rcases A9 x y ((hW x y).mp hxy) with k | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hI.newb x y k
    · rw [e1, e2]; exact Or.inr ⟨(h.scan.cl _ ha).2.2.2.1, (h.scan.cl _ hb).2.2.2.1⟩
    · rw [e1, e2]; exact Or.inr ⟨(h.scan.cl _ hb).2.2.2.1, (h.scan.cl _ ha).2.2.2.1⟩
  exact Or.inl ⟨m8, Or.inr (Or.inr ⟨_, _, (hW _ _).mpr A8, ia, ib⟩)⟩

/-- A clause of the loop rewritten in place. -/
theorem sc_case_rw (h : SCtx Φ u0 repr n P cs c t units gl r) (hst : r.satisfied = false ∧ r.tautological = false)
    (h3 : 3 ≤ r.clause.size) :
    SCI Φ u0 repr n (P ++ [c]) cs
      { t.scRewrite c r.clause with marks := r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks } units gl := by
  have hI := h.inv
  obtain ⟨cg, cr, -, hlt, -, -⟩ := h.cfacts
  have hct : c ∈ t.arena.chain 0 t.arena.sizeWards := by rw [hI.chain]; exact h.live.1
  have hn31 : n < 2 ^ 31 := by have := h.bst.shd.inv.ws.varsBound; rw [h.hn]; simp only [sh] at this; omega
  have hvalid : ∀ k, k < (t.arena.size c).toNat → t.arena.lit c k ≠ INVALID_LIT := by
    intro k hk e
    have hm : t.arena.lit c k ∈ u0.clauseL c := by rw [← h.cl, clauseL_eq_litsL]; exact lit_mem_litsL _ _ _ hk
    have := hlt _ hm; rw [e] at this; unfold INVALID_LIT at this
    have h2 : (UInt32.ofNat 0xFFFFFFFF).toNat = 4294967295 := rfl
    rw [h2] at this; omega
  obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8⟩ := scRewrite_spec hI.lay hct hvalid (by rw [h.sz]; exact h.scan.len)
  have hs1 := stF_scRewrite t c r.clause
  have hcl := h.clear
  generalize t.scRewrite c r.clause = X at R1 R2 R3 R4 R5 R6 R7 R8 hs1
  generalize r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks = M at hcl
  have hfl : X.flags = t.flags := by rw [R1]
  have hwat : ({ X with marks := M } : Solver).watches = t.watches := by show X.watches = t.watches; rw [R1]
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := sc_samew (X := { X with marks := M }) hI hwat
  have hcl' : ({ X with marks := M } : Solver).clauseL c = r.clause.toList := R7
  refine sci_next hI h.nd (by rw [stF_marks, hs1]; exact hI.frame) (by show actF X.flags = _; rw [hfl]; exact hI.actF)
    (by show fxS X.flags = _; rw [hfl]; exact hI.fxS) hcl.2 hcl.1 R2 (by rw [← hI.chain]; exact R3)
    (fun x hx hne => let k := R4 x (by rw [hI.chain]; exact hx) hne; ⟨k.1, k.2.1, k.2.2.1⟩)
    (fun e => by rw [h.g0] at e; simp at e)
    (fun _ => ?_) w1 w2 w3 w4 w5 w6 w7 (fun _ x => x) hI.uok (fun _ x => x) (fun _ x => Or.inl x)
    (fun x => absurd (hI.garb c x).1 h.cP) (fun a b hab => hI.newb a b (w8 a b hab))
  refine Or.inr (Or.inr ⟨by show X.arena.garbage c = false; rw [R5]; exact cg,
    by show X.arena.redundant c = _; rw [R6]; exact cr,
    by show X.arena.reason c = _; rw [R8]; exact flag_eq_of_word0 h.w0 ClauseHeader.reasonBit,
    fun y hy => ?_, by rw [hcl']; exact h.scan.nodup,
    by rw [hcl']; exact h.scan.nt hst.1 hst.2, ?_,
    fun x hx => by rw [hcl']; exact h.scan.cover hst.1 hst.2 x hx⟩)
  · rw [hcl'] at hy; exact h.scan.cl y hy
  · show 3 ≤ (X.arena.size c).toNat
    have := length_litsL X.arena c; rw [R7] at this; simp at this; omega

end Cases

/-- The loop of `substitute_clauses`. -/
theorem scLoop_spec {u0 : Solver} {repr : Array UInt32} {n : Nat} (hB : BSt Φ u0) (hRB : RepB Φ u0 n repr)
    (hn : n = 2 * u0.vars.toNat) (hinc : u0.inconsistent = false) :
    ∀ L P t units gl, SCI Φ u0 repr n P L t units gl →
      ((scLoop repr L t units gl).1.inconsistent = true → (¬ ∃ β, Φ β) ∧ (scLoop repr L t units gl).1.level = 0) ∧
      ((scLoop repr L t units gl).1.inconsistent = false →
        SCI Φ u0 repr n u0.refsL [] (scLoop repr L t units gl).1 (scLoop repr L t units gl).2.1
          (scLoop repr L t units gl).2.2) := by
  intro L
  induction L with
  | nil =>
    intro P t units gl hI
    have hi : t.inconsistent = u0.inconsistent := by have := congrArg Solver.inconsistent hI.frame; exact this
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · simp only [scLoop] at h; rw [hi, hinc] at h; simp at h
    · simp only [scLoop]
      have hs := hI.split; rw [List.append_nil] at hs
      rw [hs]; exact hI
  | cons c cs ih =>
    intro P t units gl hI
    have hnd : (P ++ c :: cs).Nodup := by rw [← hI.split]; exact Layout.nodup hB.lay
    have hcP : c ∉ P := fun h => (List.nodup_append.mp hnd).2.2 c h c (by simp) rfl
    obtain ⟨g1, g2, g3⟩ := hI.todo c (List.mem_cons_self ..)
    have hga : t.arena.garbage c = u0.arena.garbage c := garbage_of_word0 g1
    rw [scLoop_cons]
    by_cases hgc : t.arena.garbage c = true
    · rw [ite_eq_left hgc]
      have hg0 : u0.arena.garbage c = true := by rw [← hga]; exact hgc
      apply ih (P ++ [c]) t units gl
      exact sci_next hI hnd hI.frame hI.actF hI.fxS hI.marks0 hI.marksSz hI.lay hI.chain (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
        (fun _ => hgc) (fun h => by rw [hg0] at h; simp at h) hI.words hI.allBin hI.hi hI.wsz hI.bin hI.cnt
        (fun _ _ h => h) (fun _ h => h) hI.uok (fun _ h => h) (fun _ h => Or.inl h)
        (fun h => absurd (hI.garb c h).1 hcP) hI.newb
    · rw [ite_eq_right hgc]
      have hg0 : u0.arena.garbage c = false := by rw [← hga]; simpa using hgc
      obtain ⟨S, hcl, hsz, hw0, ha, hv, hnM, -⟩ := sc_scan hB hRB hn hI hg0
      have hS := S.transfer hcl ha hsz
      generalize scScan t repr c 0 { marks := t.marks } = r at hS
      have hC : SCtx Φ u0 repr n P cs c t units gl r := ⟨hB, hRB, hn, hI, hnd, hg0, hS, hcl, hsz, hw0, ha, hv, hnM⟩
      dsimp only
      by_cases hst : (r.satisfied || r.tautological) = true
      · rw [ite_eq_left hst]; exact ih _ _ _ _ (sc_case_sat hC hst)
      rw [ite_eq_right hst]
      have hst' : r.satisfied = false ∧ r.tautological = false := by simpa using hst
      by_cases hss : (r.substitute || r.shrink) = true
      · rw [ite_eq_left hss]
        by_cases h0 : (r.clause.size == 0) = true
        · rw [ite_eq_left h0]
          have h0' : r.clause.size = 0 := by simpa using h0
          refine ⟨fun _ => ⟨sc_case_empty hC hst' h0', ?_⟩, fun h => by simp at h⟩
          show t.level = 0
          have := congrArg Solver.level hI.frame; rw [show t.level = u0.level from this]; exact hB.level
        rw [ite_eq_right h0]
        by_cases h1 : (r.clause.size == 1) = true
        · rw [ite_eq_left h1]; exact ih _ _ _ _ (sc_case_unit hC hst' (by simpa using h1))
        rw [ite_eq_right h1]
        by_cases h2 : (r.clause.size == 2) = true
        · rw [ite_eq_left h2]; exact ih _ _ _ _ (sc_case_bin hC hst' (by simpa using h2))
        rw [ite_eq_right h2]
        have e0 : r.clause.size ≠ 0 := fun e => h0 (by rw [e]; rfl)
        have e1 : r.clause.size ≠ 1 := fun e => h1 (by rw [e]; rfl)
        have e2 : r.clause.size ≠ 2 := fun e => h2 (by rw [e]; rfl)
        have h3 : 3 ≤ r.clause.size := by omega
        exact ih _ _ _ _ (sc_case_rw hC hst' h3)
      · rw [ite_eq_right hss]
        have hss' : r.substitute = false ∧ r.shrink = false := by simpa using hss
        exact ih _ _ _ _ (sc_case_same hC hst' hss')

theorem SearchInv.withMarks {s : Solver} (hs : SearchInv Φ s) (m : ByteArray) (h0 : ∀ j, m.get! j = 0)
    (hsz : m.size = s.marks.size) : SearchInv Φ { s with marks := m } := by
  have hsame : Same { s with marks := m } s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hsame.sinv hs.inv, fun c hc => hs.invS c hc, fun i b hb => hs.clean i b hb, hs.clauseEmpty,
    hs.incons, hs.watching, hs.imp.congr rfl rfl rfl rfl, ⟨h0, by rw [hsz]; exact hs.marks.2⟩, hs.ll,
    hs.act.of_dec rfl rfl rfl (fun _ => Iff.rfl) (DecStep.of_eq rfl rfl rfl) rfl rfl,
    hs.x.congr (s := s) rfl rfl rfl, hs.levelsEmpty, hs.shrinkEmpty, hs.anaEmpty,
    hs.cap.mono (SzMono.of_eq rfl rfl rfl rfl rfl rfl hsz rfl rfl rfl rfl) rfl⟩

/-- The search invariants of a state without live large clauses carry over to the same state with
  another such arena. -/
theorem searchInv_sh_congr {Y T : Solver} (hY : SearchInv Φ Y) (hl0 : Y.level = 0)
    (hT : T = { Y with arena := T.arena }) (hlay : T.arena.Layout) (hnl : ∀ r, ¬ T.LiveRef r)
    (hrefs : T.refsL = Y.refsL) : SearchInv Φ T := by
  have hw : T.watches = Y.watches := by rw [hT]
  have hE : ∀ l, T.entries l = Y.entries l := fun l => by unfold entries watchesOf; rw [hw]
  have hB : ∀ a b, T.BinWatched a b ↔ Y.BinWatched a b := fun a b => by unfold BinWatched; rw [hE]
  have hv : T.vars = Y.vars := by rw [hT]
  have hws := hY.inv.ws
  have hS : T = { Y with watches := T.watches, arena := T.arena } := by
    rw [show ({ Y with watches := T.watches, arena := T.arena } : Solver) = { Y with arena := T.arena } by rw [hw]]
    exact hT
  refine searchInv_bin hY hl0 hS hlay hnl hrefs (fun l => by unfold watchesOf; rw [hw]; exact hws.words l)
    (fun l b r hm => by rw [hE] at hm; rw [hrefs]; exact (hws.refOK l b r hm).1)
    (fun a b hab => ?_) (Nat.le_of_eq (by rw [hw])) (fun a b => by rw [hE, hE]; exact hws.binCnt a b)
    (fun a b hab => hY.inv.db [a, b] (Or.inr ⟨a, b, (hB a b).mp hab, rfl⟩)) (fun a b hab => ?_) (fun a b hab => ?_)
    (fun l hl => by rw [hE]; rw [hv] at hl; exact hws.high l hl)
    (fun a b hab => hY.x.btaut a b ((hB a b).mp hab))
  · obtain ⟨h1, h2, h3, h4⟩ := hws.bin a b ((hB a b).mp hab)
    exact ⟨(hB b a).mpr h1, by unfold ValidLit; rw [hv]; exact h2, by unfold ValidLit; rw [hv]; exact h3, h4⟩
  · have hd := hY.act.db [a, b] (Or.inr ⟨a, b, (hB a b).mp hab, rfl⟩)
    obtain ⟨-, h2, h3, -⟩ := hws.bin a b ((hB a b).mp hab)
    rw [show T.flags = Y.flags by rw [hT], show T.asg = Y.asg by rw [hT]]
    exact ⟨hd a (by simp) h2, hd b (by simp) h3⟩
  · have := hY.invS [a, b] (Or.inr ⟨a, b, (hB a b).mp hab, rfl⟩)
    unfold InvS at this
    rw [show T.propagate = Y.propagate by rw [hT], invSAt_congr (show T.asg = Y.asg by rw [hT])
      (show T.frameTrail = Y.frameTrail by rw [hT])]
    exact this

theorem SCI.nvF_eq {u0 t : Solver} {repr : Array UInt32} {n : Nat} {P L : List Ref} {units : Array Lit}
    {gl : Array Ref} (hI : SCI Φ u0 repr n P L t units gl) (v : Nat) : nvF t.flags t.asg v = nvF u0.flags u0.asg v := by
  have ha : t.asg = u0.asg := by have := congrArg Solver.asg hI.frame; exact this
  unfold nvF; rw [hI.actF, ha]

/-- The facts on the live clauses of the end of the loop. -/
theorem sci_live {u0 t : Solver} {repr : Array UInt32} {n : Nat} {units : Array Lit} {gl : Array Ref}
    (hB : BSt Φ u0) (hRB : RepB Φ u0 n repr) (hn : n = 2 * u0.vars.toNat)
    (hI : SCI Φ u0 repr n u0.refsL [] t units gl) {r : Ref} (hr : t.LiveRef r) :
    3 ≤ (t.arena.size r).toNat ∧ (t.clauseL r).Nodup ∧ (∀ x ∈ t.clauseL r, x.toNat < n) ∧
    Implied Φ (t.clauseL r) ∧ (∀ x ∈ t.clauseL r, nvF u0.flags u0.asg (IDX x).toNat = false) ∧ u0.LiveRef r ∧
    (r ∉ gl.toList → ∀ y ∈ t.clauseL r, ¬ u0.IsTrue y ∧ ¬ u0.IsFalse y ∧ rpA repr y = y) := by
  have hrr : r ∈ u0.refsL := by unfold LiveRef refsL at hr; rw [hI.chain] at hr; exact hr.1
  have hg0 : u0.arena.garbage r = false := by
    cases e : u0.arena.garbage r
    · rfl
    · have := hI.gar r hrr e; rw [hr.2] at this; simp at this
  have hl0 : u0.LiveRef r := ⟨hrr, hg0⟩
  obtain ⟨l1, l2, l3⟩ := hB.live r hl0
  have hlt0 : ∀ x ∈ u0.clauseL r, x.toNat < n := fun x hx => by rw [hn]; exact validLit_lt (l3 x hx)
  rcases hI.fate r hrr hg0 with ⟨hg, -⟩ | ⟨-, -, -, hcl, hgl, -⟩ | ⟨-, -, -, hy, hnd, -, h3, hcov⟩
  · rw [hr.2] at hg; simp at hg
  · have hsz : t.arena.size r = u0.arena.size r := by
      have := congrArg List.length hcl; rw [clauseL_eq_litsL, clauseL_eq_litsL, length_litsL, length_litsL] at this
      exact UInt32.toNat_inj.mp this
    rw [hcl, hsz]
    exact ⟨l1, l2, hlt0, hB.db r hl0, hB.act r hl0, hl0, fun h => absurd hgl h⟩
  · refine ⟨h3, hnd, fun x hx => (hy x hx).2.2.2.2, implied_rewrite (hB.db r hl0) (fun x hx => ?_), fun y hyy => ?_,
      hl0, fun _ y hyy => ⟨(hy y hyy).2.1, (hy y hyy).2.2.1, (hy y hyy).2.2.2.1⟩⟩
    · rcases hcov x hx with h1 | h1 | h1
      · exact Or.inl (false_implied (Y := sh u0) hB.shd hB.level h1)
      · exact Or.inl (implied_not_equiv (false_implied (Y := sh u0) hB.shd hB.level h1) (hRB.equiv x (hlt0 x hx)))
      · exact Or.inr ⟨_, h1, hRB.equiv x (hlt0 x hx)⟩
    · obtain ⟨⟨x, hx, rfl⟩, -⟩ := hy y hyy
      by_cases e : rpA repr x = x
      · rw [e]; exact hB.act r hl0 x hx
      · exact hRB.nv x (hlt0 x hx) e

/-- The end of the loop: binary watches only. -/
theorem sci_bst {u0 t : Solver} {repr : Array UInt32} {n : Nat} {units : Array Lit} {gl : Array Ref}
    (hB : BSt Φ u0) (hRB : RepB Φ u0 n repr) (hn : n = 2 * u0.vars.toNat)
    (hI : SCI Φ u0 repr n u0.refsL [] t units gl) : BSt Φ t := by
  have hY0 := hB.shd
  have e := frame_of_stF hI.frame
  have ha : t.asg = u0.asg := by have := congrArg Solver.asg hI.frame; exact this
  have hv : t.vars = u0.vars := by have := congrArg Solver.vars hI.frame; exact this
  have hlv : t.level = u0.level := by have := congrArg Solver.level hI.frame; exact this
  have hpp : t.propagate = u0.propagate := by have := congrArg Solver.propagate hI.frame; exact this
  have hft : t.frameTrail = u0.frameTrail := by have := congrArg Solver.frameTrail hI.frame; exact this
  have hrefs : t.refsL = u0.refsL := by unfold refsL; exact hI.chain
  have hn31 : n < 2 ^ 31 := by have := hY0.inv.ws.varsBound; rw [hn]; simp only [sh] at this; omega
  -- the shadow
  have hY1 : SearchInv Φ { sh u0 with flags := t.flags, stats := t.stats } :=
    (sfr_of_stripX (t := { sh u0 with flags := t.flags, stats := t.stats }) (s := sh u0) rfl rfl rfl hI.actF hI.fxS).searchInv hY0
  have hY : SearchInv Φ { sh u0 with flags := t.flags, stats := t.stats, marks := t.marks } :=
    SearchInv.withMarks hY1 t.marks hI.marks0 (by rw [hI.marksSz]; rfl)
  have hS : sh t = { ({ sh u0 with flags := t.flags, stats := t.stats, marks := t.marks } : Solver) with
      watches := (sh t).watches, arena := (sh t).arena } := by
    conv => lhs; rw [e]
    rfl
  have hlt : ∀ x : Lit, x.toNat < n → (sh t).ValidLit x := fun x hx => by
    unfold ValidLit; rw [IDX_toNat]; show x.toNat / 2 < t.vars.toNat; rw [hv]; omega
  have hshY : SearchInv Φ (sh t) := by
    refine searchInv_bin hY hB.level hS (gAll_spec t.arena hI.lay).2.1 (sh_noLive hI.lay)
      (by rw [sh_refsL hI.lay, hrefs]; exact (sh_refsL hB.lay).symm) hI.words (fun l b r hm => ?_) (fun a b hab => ?_)
      (Nat.le_of_eq hI.wsz.symm) hI.cnt
      (fun a b hab => (hI.bin a b hab).1.2.2.2.1) (fun a b hab => ?_) (fun a b hab => ?_)
      (fun l hl => by
        have hl' : ¬ l.toNat < n := by simp only [sh] at hl; rw [hn, ← hv]; omega
        have : t.entries l = u0.entries l := entries_eq_of (hI.hi _ (by omega))
        show t.entries l = []
        rw [this]; exact hY0.inv.ws.high l (by simp only [sh]; rw [hn] at hl'; omega))
      (fun a b hab => (hI.bin a b hab).1.2.2.2.2.2.2.2.2)
    · rw [sh_refsL hI.lay, hrefs]
      by_cases hl : l.toNat < n
      · obtain ⟨o, ho⟩ := AllBin.entries hI.allBin hl _ hm; cases ho
      · have hm' : WEntry.large b r ∈ u0.entries l := by
          have : t.entries l = u0.entries l := entries_eq_of (hI.hi _ (by omega))
          have hm2 : WEntry.large b r ∈ t.entries l := hm
          rw [this] at hm2; exact hm2
        exact (hB.large l b r hm').1
    · obtain ⟨⟨k1, k2, k3, -⟩, k5⟩ := hI.bin a b hab
      exact ⟨k5, hlt a k1, hlt b k2, k3⟩
    · obtain ⟨⟨-, -, -, -, k5, k6, -⟩, -⟩ := hI.bin a b hab
      show nvF t.flags t.asg _ = false ∧ nvF t.flags t.asg _ = false
      rw [hI.nvF_eq, hI.nvF_eq]; exact ⟨k5, k6⟩
    · obtain ⟨⟨-, -, -, -, -, -, k7, -⟩, -⟩ := hI.bin a b hab
      have hL : ({ sh u0 with flags := t.flags, stats := t.stats, marks := t.marks } : Solver).LevelOK := hY.inv.levelOK
      have := invSAt_bin0 hL hB.level (a := a) (b := b) (fun hf => k7 hf) u0.propagate
      rw [show (sh t).propagate = u0.propagate from hpp]
      rw [invSAt_congr (t := sh t) (s := { sh u0 with flags := t.flags, stats := t.stats, marks := t.marks })
        (show t.asg = u0.asg from ha) hft]
      exact this
  have hxl : ∀ r, t.LiveRef r → u0.LiveRef r ∧ t.arena.redundant r = u0.arena.redundant r ∧ NoTaut (t.clauseL r) ∧
      t.arena.reason r = u0.arena.reason r := by
    intro r hr
    have hl0 := (sci_live hB hRB hn hI hr).2.2.2.2.2.1
    rcases hI.fate r hl0.1 hl0.2 with ⟨hg, -⟩ | ⟨-, h2, h2', hcl, -⟩ | ⟨-, h2, h2', -, -, hnt, -⟩
    · rw [hr.2] at hg; simp at hg
    · exact ⟨hl0, h2, by rw [hcl]; exact hB.xl.2.2.1 r hl0, h2'⟩
    · exact ⟨hl0, h2, hnt, h2'⟩
  refine ⟨hshY, hI.lay, by rw [hlv]; exact hB.level, by rw [hpp, hB.prop]; unfold trailL; rw [ha], by rw [hv, ← hn]; exact hI.allBin,
    fun l b r hm => ?_, fun r hr => ?_, fun r hr => (sci_live hB hRB hn hI hr).2.2.2.1, fun r hr x hx => ?_,
    hB.xl.of (by have := congrArg LKey hI.frame; exact this) (fun r hr => ⟨(hxl r hr).1, (hxl r hr).2.1⟩) (fun r hr => (hxl r hr).2.2.1)
      (fun r hr => (hxl r hr).2.2.2)⟩
  · rw [hrefs]
    by_cases hl : l.toNat < n
    · obtain ⟨o, ho⟩ := AllBin.entries hI.allBin hl _ hm; cases ho
    · rw [entries_eq_of (hI.hi _ (by omega))] at hm
      obtain ⟨g1, g2⟩ := hB.large l b r hm
      exact ⟨g1, hI.gar r g1 g2⟩
  · obtain ⟨k1, k2, k3, -⟩ := sci_live hB hRB hn hI hr
    exact ⟨k1, k2, fun x hx => by unfold ValidLit; rw [IDX_toNat, hv]; have := k3 x hx; omega⟩
  · rw [hI.nvF_eq]; exact (sci_live hB hRB hn hI hr).2.2.2.2.1 x hx

theorem parse_allBin_eq : ∀ (L : List UInt32), (∀ w ∈ L, watchIsBinary w = true) →
    parseWatches L = L.map (fun w => WEntry.bin (watchLit w)) := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons w L ih =>
    intro hb
    rw [parseWatches_bin (hb w (by simp)), ih (fun x hx => hb x (by simp [hx]))]; rfl

theorem allBinP_of {t : Solver} {n : Nat} {P : Lit → Prop} (hab : AllBin t n) (hn31 : n < 2 ^ 31)
    (hP : ∀ a b, t.BinWatched a b → P b) : AllBinP t n P := by
  intro i hi w hw
  obtain ⟨h1, -⟩ := hab i hi w hw
  refine ⟨h1, hP (UInt32.ofNat i) (watchLit w) ?_⟩
  have hi' : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  show WEntry.bin (watchLit w) ∈ parseWatches (t.watches[(UInt32.ofNat i).toNat]!).data.toList
  rw [hi', parse_allBin_eq _ (fun x hx => (hab i hi x hx).1)]
  exact List.mem_map.mpr ⟨w, hw, rfl⟩

end Defs

end Solver
end LeanKissat
