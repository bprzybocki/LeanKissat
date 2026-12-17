import LeanKissat.Proofs.ElimExt
import LeanKissat.Proofs.VivifyRound
import LeanKissat.Search.Eliminate

/-!
# The dense mode of variable elimination

In dense mode (`watching = false`) the watch lists hold binary watches and one-word occurrences of
the connected irredundant large clauses. The invariant `DI` of dense mode states:
* the search invariants of the shadow `dsh t` (only the binary watches, every large clause
  garbage): assignments, binary clauses, import maps, extension stack, activity;
* the facts on the large clauses (well formed, implied, active), on the occurrences, and the
  propagation facts needed when the clauses are watched again: every live irredundant clause has a
  true literal, two non-false literals or a false literal still to propagate (`DGood`), and the
  two first literals of a redundant clause are not false before elimination unless the clause is
  satisfied (`RGood`). These give the root part of the watch invariant when the clauses are watched
  again (`resume_sparse_mode` propagates the trail only);
* the coverage of the binary view `bv t` (only the binary watches).
-/

namespace LeanKissat
namespace Solver

/-! ### Views -/

/-- The binary watches of a watch list. -/
def binOnly (ws : WVec) : WVec := ⟨ws.data.filter watchIsBinary⟩

/-- The binary view of a dense state: the watch lists without the occurrences. -/
def bv (t : Solver) : Solver := { t with watches := t.watches.map binOnly }

/-- The cleared marks of the same size. -/
def zm (m : ByteArray) : ByteArray := ⟨Array.replicate m.size 0⟩

theorem zm_get (m : ByteArray) (j : Nat) : (zm m).get! j = 0 := by
  show (Array.replicate m.size (0 : UInt8))[j]! = 0
  by_cases h : j < m.size
  · rw [getElem!_pos _ j (by simpa using h)]; simp
  · rw [getElem!_neg _ j (by simpa using h)]; rfl

theorem zm_size (m : ByteArray) : (zm m).size = m.size := by
  unfold zm ByteArray.size; simp

/-- The shadow of a dense state: only the binary watches, every large clause garbage, cleared marks
  (the marks are used locally by gate extraction, resolution and subsumption). -/
def dsh (t : Solver) : Solver :=
  { t with arena := gAll t.arena, watches := t.watches.map binOnly, watching := true, marks := zm t.marks }

/-- The binary clause `(a ∨ b)` is in the dense watch list of `a`. -/
def DBin (t : Solver) (a b : Lit) : Prop :=
  ∃ w ∈ (t.watchesOf a).data.toList, watchIsBinary w = true ∧ watchLit w = b

/-- `x` is false before the elimination (its negation is not on the trail). -/
def FF (t : Solver) (x : Lit) : Prop := t.IsFalse x ∧ NOT x ∉ t.trailL

/-- A live irredundant clause has a true literal, two non-false literals, or a false literal whose
  negation is on the trail at position `P` or later. -/
def DGood (t : Solver) (P : Nat) (r : Ref) : Prop :=
  (∃ x ∈ t.clauseL r, t.IsTrue x) ∨
  (∃ x ∈ t.clauseL r, ∃ y ∈ t.clauseL r, x ≠ y ∧ ¬ t.IsFalse x ∧ ¬ t.IsFalse y) ∨
  ∃ x ∈ t.clauseL r, ∃ p, P ≤ p ∧ t.trailL[p]? = some (NOT x)

/-- `DGood` of a list of literals. -/
def DGoodL (t : Solver) (P : Nat) (c : List Lit) : Prop :=
  (∃ x ∈ c, t.IsTrue x) ∨ (∃ x ∈ c, ∃ y ∈ c, x ≠ y ∧ ¬ t.IsFalse x ∧ ¬ t.IsFalse y) ∨
  ∃ x ∈ c, ∃ p, P ≤ p ∧ t.trailL[p]? = some (NOT x)

/-- The first two literals of a redundant clause are not false before the elimination unless the
  clause is satisfied. -/
def RGood (t : Solver) (r : Ref) : Prop :=
  (∃ x ∈ t.clauseL r, t.IsTrue x) ∨ (¬ FF t (t.arena.lit r 0) ∧ ¬ FF t (t.arena.lit r 1))

theorem exists_two_of_nodup {α : Type} {l : List α} (hnd : l.Nodup) (h : 2 ≤ l.length) :
    ∃ x ∈ l, ∃ y ∈ l, x ≠ y := by
  match l, hnd, h with
  | a :: b :: rest, hnd, _ =>
    exact ⟨a, by simp, b, by simp, by intro e; subst e; simp at hnd⟩

/-- `DGood` only depends on the clause, the values and the trail. -/
theorem DGood.transfer {t u : Solver} {P : Nat} {r r' : Ref} (hc : u.clauseL r' = t.clauseL r)
    (eT : ∀ y, u.IsTrue y ↔ t.IsTrue y) (eF : ∀ y, u.IsFalse y ↔ t.IsFalse y) (eTr : u.trailL = t.trailL)
    (h : DGood t P r) : DGood u P r' := by
  rcases h with ⟨y, hy, hyt⟩ | ⟨y, hy, z, hz, hyz, hny, hnz⟩ | ⟨y, hy, p, hp, hpe⟩
  · exact Or.inl ⟨y, by rw [hc]; exact hy, (eT y).mpr hyt⟩
  · exact Or.inr (Or.inl ⟨y, by rw [hc]; exact hy, z, by rw [hc]; exact hz, hyz,
      fun e => hny ((eF y).mp e), fun e => hnz ((eF z).mp e)⟩)
  · exact Or.inr (Or.inr ⟨y, by rw [hc]; exact hy, p, hp, by rw [eTr]; exact hpe⟩)

/-- A list of at least two distinct non-false literals is `DGoodL`. -/
theorem dgoodL_of_nf {t : Solver} {P : Nat} {c : List Lit} (hnd : c.Nodup) (h2 : 2 ≤ c.length)
    (hnf : ∀ x ∈ c, ¬ t.IsFalse x) : DGoodL t P c := by
  obtain ⟨y, hy, z, hz, hyz⟩ := exists_two_of_nodup hnd h2
  exact Or.inr (Or.inl ⟨y, hy, z, hz, hyz, hnf y hy, hnf z hz⟩)

theorem binOnly_data (ws : WVec) : (binOnly ws).data.toList = ws.data.toList.filter watchIsBinary := by
  unfold binOnly; simp

theorem parse_filter : ∀ (L : List UInt32),
    parseWatches (L.filter watchIsBinary) = (L.filter watchIsBinary).map (fun w => .bin (watchLit w)) := by
  intro L
  induction L with
  | nil => rfl
  | cons w L ih =>
    by_cases hw : watchIsBinary w = true
    · rw [List.filter_cons_of_pos hw, parseWatches_bin hw, ih]; rfl
    · rw [List.filter_cons_of_neg hw]; exact ih

theorem wordsOK_filter : ∀ (L : List UInt32), WordsOK (L.filter watchIsBinary) := by
  intro L
  induction L with
  | nil => trivial
  | cons w L ih =>
    by_cases hw : watchIsBinary w = true
    · rw [List.filter_cons_of_pos hw]; unfold WordsOK; rw [ite_eq_left hw]; exact ih
    · rw [List.filter_cons_of_neg hw]; exact ih

theorem watches_map_get (W : Array WVec) (f : WVec → WVec) (i : Nat) (hf : f WVec.empty = WVec.empty) :
    (W.map f)[i]! = f W[i]! := by
  by_cases h : i < W.size
  · rw [getElem!_pos (W.map f) i (by simp; exact h), getElem!_pos W i h]; simp
  · rw [getElem!_neg (W.map f) i (by simp; omega), getElem!_neg W i (by omega)]
    exact hf.symm

theorem binOnly_empty : binOnly WVec.empty = WVec.empty := rfl

theorem bv_watchesOf (t : Solver) (l : Lit) : (bv t).watchesOf l = binOnly (t.watchesOf l) := by
  unfold watchesOf bv; exact watches_map_get _ _ _ binOnly_empty

theorem dsh_watchesOf (t : Solver) (l : Lit) : (dsh t).watchesOf l = binOnly (t.watchesOf l) := by
  unfold watchesOf dsh; exact watches_map_get _ _ _ binOnly_empty

theorem bv_entries (t : Solver) (l : Lit) :
    (bv t).entries l = ((t.watchesOf l).data.toList.filter watchIsBinary).map (fun w => .bin (watchLit w)) := by
  unfold entries; rw [bv_watchesOf, binOnly_data, parse_filter]

theorem dsh_entries (t : Solver) (l : Lit) :
    (dsh t).entries l = ((t.watchesOf l).data.toList.filter watchIsBinary).map (fun w => .bin (watchLit w)) := by
  unfold entries; rw [dsh_watchesOf, binOnly_data, parse_filter]

theorem bin_iff_DBin (L : List UInt32) (b : Lit) :
    WEntry.bin b ∈ (L.filter watchIsBinary).map (fun w => WEntry.bin (watchLit w)) ↔
      ∃ w ∈ L, watchIsBinary w = true ∧ watchLit w = b := by
  simp only [List.mem_map, List.mem_filter, WEntry.bin.injEq]
  constructor
  · rintro ⟨w, ⟨hw, hb⟩, he⟩; exact ⟨w, hw, hb, he⟩
  · rintro ⟨w, hw, hb, he⟩; exact ⟨w, ⟨hw, hb⟩, he⟩

theorem bv_bin (t : Solver) (a b : Lit) : (bv t).BinWatched a b ↔ DBin t a b := by
  unfold BinWatched DBin; rw [bv_entries]; exact bin_iff_DBin _ b

theorem dsh_bin (t : Solver) (a b : Lit) : (dsh t).BinWatched a b ↔ DBin t a b := by
  unfold BinWatched DBin; rw [dsh_entries]; exact bin_iff_DBin _ b

theorem binOnly_of_all (ws : WVec) (h : ∀ w ∈ ws.data.toList, watchIsBinary w = true) : binOnly ws = ws := by
  unfold binOnly
  have : ws.data.filter watchIsBinary = ws.data := by
    apply Array.filter_eq_self.mpr
    intro w hw; exact h w (by simpa using hw)
  rw [this]

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-! ### The invariant -/

/-! ### Coverage predicates -/

/-- `v` has fewer models than `u` (on the irredundant clauses and root-level units), with the same
  import maps and extension stack. -/
def TRel (u v : Solver) : Prop :=
  (∀ τ, TauOK v τ → TauOK u τ) ∧ v.importLit = u.importLit ∧ v.importBits = u.importBits ∧ v.extend = u.extend

theorem TRel.refl (u : Solver) : TRel u u := ⟨fun _ h => h, rfl, rfl, rfl⟩

theorem TRel.trans {a b c : Solver} (h1 : TRel a b) (h2 : TRel b c) : TRel a c :=
  ⟨fun τ h => h1.1 τ (h2.1 τ h), h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem TRel.of_tau {s t : Solver} (hτ : ∀ τ, TauOK t τ → TauOK s τ) (hl : t.importLit = s.importLit)
    (hb : t.importBits = s.importBits) (he : t.extend = s.extend) : TRel s t := ⟨hτ, hl, hb, he⟩

theorem TRel.covRel {u v : Solver} (h : TRel u v) : CovRel u v := CovRel.of_tau h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The coverage predicate `S` holds for a state with at least the models of `v`. -/
def CovP (S : Solver → Prop) (v : Solver) : Prop := ∃ u, S u ∧ TRel u v

theorem CovP.trans {S : Solver → Prop} {u v : Solver} (h : CovP S u) (h2 : TRel u v) : CovP S v := by
  obtain ⟨w, hw, h1⟩ := h; exact ⟨w, hw, h1.trans h2⟩

theorem CovP.of {S : Solver → Prop} {v : Solver} (h : S v) : CovP S v := ⟨v, h, TRel.refl v⟩

theorem CovP.covRel {E v : Solver} (h : CovP (CovRel E) v) : CovRel E v := by
  obtain ⟨u, hu, h1⟩ := h; exact hu.trans h1.covRel

theorem CovP.tRel {W v : Solver} (h : CovP (TRel W) v) : TRel W v := by
  obtain ⟨u, hu, h1⟩ := h; exact hu.trans h1

/-- `p` if `strict`, and `True` otherwise. -/
abbrev IfStrict : Bool → Prop → Prop
  | true, p => p
  | false, _ => True

theorem IfStrict.imp {b : Bool} {p q : Prop} (h : IfStrict b p) (f : p → q) : IfStrict b q := by
  cases b
  · trivial
  · exact f h

/-- The invariant of dense mode during elimination, with the coverage predicate `S`. `P0` is the trail
  position from which the units still have to be propagated over the connected clauses, and
  `conn` states that every live irredundant large clause is connected.

  `strict` (the default, used by elimination, fast elimination and factorization) states that the
  clause of every large watch of `l` that is not garbage contains `l`. Without `strict` the watch
  lists may also hold stale large watches whose clause no longer contains `l`: those that
  `substitute_connected_clauses` (sweep.c) leaves in dense mode when it substitutes `l` in a clause
  that keeps more than two literals. -/
structure DI (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P0 : Nat) (conn : Bool) (t : Solver)
    (strict : Bool := true) : Prop where
  shd : SearchInv Φ (dsh t)
  lay : t.arena.Layout
  level : t.level = 0
  incons : t.inconsistent = false
  dense : t.watching = false
  p0 : P0 ≤ t.propagate
  pconn : conn = true → P0 = t.propagate
  occ : ∀ (l : Lit), l.toNat < 2 * t.vars.toNat → ∀ w ∈ (t.watchesOf l).data.toList, watchIsBinary w = false →
    watchRef w ∈ t.refsL ∧ t.arena.redundant (watchRef w) = false ∧
    IfStrict strict (t.arena.garbage (watchRef w) = false → l ∈ t.clauseL (watchRef w))
  hiw : ∀ (l : Lit), 2 * t.vars.toNat ≤ l.toNat → (t.watchesOf l).data.toList = []
  live : ∀ r, t.LiveRef r → 3 ≤ (t.arena.size r).toNat ∧ (t.clauseL r).Nodup ∧ ∀ x ∈ t.clauseL r, t.ValidLit x
  db : ∀ r, t.LiveRef r → Implied Φ (t.clauseL r)
  act : ∀ r, t.LiveRef r → t.arena.redundant r = false → ∀ x ∈ t.clauseL r, nvF t.flags t.asg (IDX x).toNat = false
  ract : ∀ r, t.LiveRef r → ∀ x ∈ t.clauseL r,
    nvF t.flags t.asg (IDX x).toNat = false ∨ elimF t.flags (IDX x).toNat = true
  conn : conn = true → ∀ r, t.LiveRef r → t.arena.redundant r = false → ∀ x ∈ t.clauseL r,
    largeWatch r ∈ (t.watchesOf x).data.toList
  good : ∀ r, t.LiveRef r → t.arena.redundant r = false → DGood t P0 r
  red : ∀ r, t.LiveRef r → t.arena.redundant r = true → RGood t r
  cov : CovP S (bv t)
  li : LIOK t
  fr : FRLe t
  taut : ∀ r, t.LiveRef r → NoTaut (t.clauseL r)
  btaut : ∀ a b, DBin t a b → b ≠ NOT a
  rclr : RClr t

/-! ### Entering dense mode -/

theorem allBin_of_parse : ∀ (L : List UInt32), WordsOK L → (∀ e ∈ parseWatches L, ∃ o, e = .bin o) →
    ∀ w ∈ L, watchIsBinary w = true := by
  intro L
  induction L using parseWatches.induct with
  | case1 => intro _ _ w hw; simp at hw
  | case2 w rest hb ih =>
    intro hw hp x hx
    unfold WordsOK at hw; rw [ite_eq_left hb] at hw
    rw [parseWatches_bin hb] at hp
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact ih hw (fun e he => hp e (List.mem_cons_of_mem _ he)) x hx
  | case3 w hb t rest ih =>
    intro hw hp x hx
    exfalso
    have : WEntry.large (watchLit w) (watchRef t) ∈ parseWatches (w :: t :: rest) := by
      rw [parseWatches.eq_def]; simp [hb]
    obtain ⟨o, e⟩ := hp _ this; cases e
  | case4 w hb =>
    intro hw _ x hx
    unfold WordsOK at hw; simp [hb] at hw

section Entry
variable {Φ : (Nat → Bool) → Prop}

theorem parse_eq_map_of_allBin {L : List UInt32} (h : ∀ w ∈ L, watchIsBinary w = true) :
    parseWatches L = L.map (fun w => .bin (watchLit w)) := by
  have hf : L.filter watchIsBinary = L := List.filter_eq_self.mpr (fun w hw => h w hw)
  have := parse_filter L; rw [hf] at this; exact this

/-- The entries of the dense watch lists of a state whose lists are all binary agree with the
  binary view. -/
theorem dsh_entries_of_allBin {t : Solver} (h : ∀ (l : Lit), ∀ w ∈ (t.watchesOf l).data.toList, watchIsBinary w = true)
    (l : Lit) : (dsh t).entries l = t.entries l := by
  rw [dsh_entries]
  unfold entries
  rw [List.filter_eq_self.mpr (fun w hw => h l w hw), parse_eq_map_of_allBin (h l)]

theorem litsL_eq_cons2 {a : Arena} {r : Ref} (h : 2 ≤ (a.size r).toNat) :
    a.litsL r = a.lit r 0 :: a.lit r 1 :: (a.litsL r).drop 2 := by
  have hl : 2 ≤ (a.litsL r).length := by rw [Arena.length_litsL]; exact h
  match hL : a.litsL r, hl with
  | x :: y :: rest, _ =>
    obtain ⟨e0, e1⟩ := litsL_cons2 hL
    rw [e0, e1]; rfl

/-- The binary view of a state whose watch lists are all binary agrees with the state. -/
theorem bv_entries_of_allBin {t : Solver} (h : ∀ (l : Lit), ∀ w ∈ (t.watchesOf l).data.toList, watchIsBinary w = true)
    (l : Lit) : (bv t).entries l = t.entries l := by
  rw [bv_entries]
  unfold entries
  rw [List.filter_eq_self.mpr (fun w hw => h l w hw), parse_eq_map_of_allBin (h l)]

/-- Entering dense mode (`kissat_enter_dense_mode (solver, 0)`) at the root with an empty trail. -/
theorem di_entry {E : Solver} (hS : SearchInv Φ E) (hl : E.level = 0) (hp : E.propagate = E.trailL.length)
    (hu : E.asg.unflushed = 0) (hc : E.inconsistent = false) (hX : XInv E) :
    DI Φ (CovRel E) 0 false { E.flushLargeWatches with watching := false } ∧
    E.flushLargeWatches.outOfResources = E.outOfResources ∧ E.flushLargeWatches.refsL = E.refsL := by
  have hP : PGood Φ E E := ⟨fun h => absurd h (by rw [hc]; simp), fun _ => ⟨hS, Cont.refl Φ E, hl, hp, hu⟩⟩
  obtain ⟨hN, hrefs, hoor⟩ := flush_nw hP hc
  obtain ⟨F0, F1, F2, F3, F4, F5⟩ := flushLargeWatches_spec hS.inv hS.marks
  have ht := trail_empty_root hS.inv hu hl
  have hW := hS.inv.ws
  refine ⟨?_, hoor, hrefs⟩
  generalize hu' : E.flushLargeWatches = u at hN hrefs hoor F0 F1 F2 F3 F4 F5
  -- every watch of `u` is binary
  have hallB : ∀ (l : Lit), ∀ w ∈ (u.watchesOf l).data.toList, watchIsBinary w = true := by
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
  have hvu : u.vars = E.vars := by rw [F0]
  have hua : u.arena = E.arena := by rw [F0]
  have hTE : ∀ l, (dsh { u with watching := false }).entries l = u.entries l := fun l =>
    dsh_entries_of_allBin (t := { u with watching := false }) hallB l
  have hTB : ∀ a b, (dsh { u with watching := false }).BinWatched a b ↔ u.BinWatched a b := by
    intro a b; unfold BinWatched; rw [hTE]
  have hbtu : ∀ a b, u.BinWatched a b → b ≠ NOT a := by
    intro a b hab'
    apply hX.btaut a b
    unfold BinWatched entries watchesOf at hab' ⊢
    rcases Nat.lt_or_ge a.toNat (2 * E.vars.toNat) with hl' | hl'
    · obtain ⟨g1, -⟩ := F2 a.toNat hl'
      rw [g1] at hab'
      obtain ⟨y, hy, e⟩ := List.mem_map.mp hab'
      have ey : y = b := by cases e; rfl
      rw [ey] at hy
      rcases (mem_dd _ [] b).mp hy with h' | h'
      · simp at h'
      · exact h'
    · rw [F3 a.toNat hl'] at hab'; exact hab'
  -- the shadow
  have hY0 : SearchInv Φ ({ E with flags := u.flags, stats := u.stats } : Solver) :=
    (sfr_of_stripX (t := { E with flags := u.flags, stats := u.stats }) (s := E) rfl rfl rfl F4 F5).searchInv hS
  have hY : SearchInv Φ ({ E with flags := u.flags, stats := u.stats, marks := zm E.marks } : Solver) :=
    hY0.withMarks (zm E.marks) (zm_get _) (by rw [zm_size])
  have hshape : dsh { u with watching := false } = { ({ E with flags := u.flags, stats := u.stats, marks := zm E.marks } : Solver) with
      watches := (dsh { u with watching := false }).watches, arena := (dsh { u with watching := false }).arena } := by
    have hw : E.watching = true := hS.watching
    unfold dsh
    conv => lhs; rw [F0]
    simp only [hw, hua]
  have hlayE := hS.inv.layout
  have hlv0 : ∀ x, u.IsTrue x → u.lvl x = 0 := fun x hx => by
    have := hN.levelOK.trueLe x hx; rw [hN.level] at this; simpa using this
  have hshd : SearchInv Φ (dsh { u with watching := false }) := by
    refine searchInv_bin hY hl hshape ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun a b hab => hbtu a b ((hTB a b).mp hab))
    · show (gAll u.arena).Layout
      rw [hua]; exact (gAll_spec _ hlayE).2.1
    · intro r hr
      exact sh_noLive (s := { u with watching := false }) (by show u.arena.Layout; rw [hua]; exact hlayE) r hr
    · show (gAll u.arena).chain 0 (gAll u.arena).sizeWards = E.arena.chain 0 E.arena.sizeWards
      rw [hua]; exact (gAll_spec _ hlayE).2.2.1
    · intro l; rw [dsh_watchesOf, binOnly_data]; exact wordsOK_filter _
    · intro l b r hm
      rw [dsh_entries] at hm
      obtain ⟨w, -, e⟩ := List.mem_map.mp hm; cases e
    · intro a b hab
      obtain ⟨k1, k2, k3, k4⟩ := hN.bin a b ((hTB a b).mp hab)
      exact ⟨(hTB b a).mpr k1, k2, k3, k4⟩
    · show E.watches.size ≤ (u.watches.map binOnly).size
      exact Nat.le_of_eq (by rw [Array.size_map, F1])
    · intro a b; rw [hTE, hTE]; exact hN.binCnt a b
    · intro a b hab; exact hN.db [a, b] (Or.inr ⟨a, b, (hTB a b).mp hab, rfl⟩)
    · intro a b hab
      have hab' := (hTB a b).mp hab
      obtain ⟨-, k2, k3, -⟩ := hN.bin a b hab'
      have hd := hN.act.db [a, b] (Or.inr ⟨a, b, hab', rfl⟩)
      exact ⟨hd a (by simp) k2, hd b (by simp) k3⟩
    · intro a b hab
      have hab' := (hTB a b).mp hab
      have hroot := hN.binRoot a b hab'
      have hc' := hN.core
      refine ⟨fun a' b' rest he k f => ?_, fun _ _ _ _ he => by simp at he⟩
      simp only [List.cons.injEq] at he
      obtain ⟨e1, e2, -⟩ := he
      rw [← e2] at f
      have ha := hroot f.1
      refine ⟨a, by simp, ha, ?_⟩
      show u.lvl a ≤ k
      rw [hlv0 a ha]; exact Nat.zero_le _
    · intro l hl'
      rw [hTE]; exact hN.high l hl'
  -- the large clauses
  have hp0 : E.propagate = 0 := by rw [hp, ht]; rfl
  have hVE : ∀ l, (bv { u with watching := false }).entries l = u.entries l := fun l =>
    bv_entries_of_allBin (t := { u with watching := false }) hallB l
  refine ⟨hshd, by show u.arena.Layout; rw [hua]; exact hlayE, hN.level, hN.incons, rfl, Nat.zero_le _,
    fun h => absurd h (by simp), fun l _ w hw hb => ?_, fun l hl' => ?_, hN.live, fun r hr => hN.db _ (Or.inl ⟨r, hr, rfl⟩),
    fun r hr _ x hx => hN.act.db _ (Or.inl ⟨r, hr, rfl⟩) x hx ((hN.live r hr).2.2 x hx),
    fun r hr x hx => Or.inl (hN.act.db _ (Or.inl ⟨r, hr, rfl⟩) x hx ((hN.live r hr).2.2 x hx)),
    fun h => absurd h (by simp), fun r hr _ => ?_, fun r hr hred => ?_, ?_,
    hX.li.congr (t := { u with watching := false }) hua (by show u.lastIrredundant = E.lastIrredundant; rw [F0]),
    FRLe.congr (t := { u with watching := false }) hua (by show u.firstReducible = E.firstReducible; rw [F0]) hX.fr.le,
    fun r hr => ?_, fun a b hab => ?_, hX.rclr.congr (t := { u with watching := false }) hua⟩
  · rw [hallB l w hw] at hb; simp at hb
  · -- the lists beyond the literals are empty
    have hh := hN.high l hl'
    show (u.watchesOf l).data.toList = []
    unfold entries at hh
    rw [parse_eq_map_of_allBin (hallB l)] at hh
    exact List.map_eq_nil_iff.mp hh
  · rcases hN.nonFalse r hr with ⟨x, hx, hxt⟩ | ⟨x, hx, y, hy, hxy, hnx, hny⟩
    · exact Or.inl ⟨x, hx, hxt⟩
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, hnx, hny⟩)
  · -- the first two literals of a redundant clause
    have hE : E.InDB (E.clauseL r) := Or.inl ⟨r, by
      have : u.LiveRef r := hr
      unfold LiveRef refsL at this ⊢; rw [hua] at this; exact this, rfl⟩
    have hinv := hS.invS _ hE
    unfold InvS at hinv; rw [hp0] at hinv
    have h3 := (hN.live r hr).1
    have hcl3 : E.clauseL r = E.arena.lit r 0 :: E.arena.lit r 1 :: E.arena.lit r 2 :: (E.clauseL r).drop 3 := by
      have hlen : 3 ≤ (E.arena.litsL r).length := by rw [Arena.length_litsL, ← hua]; exact h3
      rw [clauseL_eq_litsL]
      rcases hv : E.arena.litsL r with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rs⟩⟩⟩
      · rw [hv] at hlen; simp at hlen
      · rw [hv] at hlen; simp at hlen
      · rw [hv] at hlen; simp at hlen
      · have g0 := Arena.getElem_litsL E.arena r 0 (by rw [hv]; simp)
        have g1 := Arena.getElem_litsL E.arena r 1 (by rw [hv]; simp)
        have g2 := Arena.getElem_litsL E.arena r 2 (by rw [hv]; simp)
        simp only [hv, List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2
        rw [← g0, ← g1, ← g2]; simp
    have hlvE : ∀ x, E.IsFalse x → E.lvl x = 0 := fun x hx => by
      have hT : E.IsTrue (NOT x) := (hS.inv.core.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hx)
      have := hS.inv.levelOK.trueLe _ hT; rw [hl] at this
      unfold lvl at this ⊢; rw [IDX_NOT] at this; simpa using this
    have ea : ({ u with watching := false } : Solver).arena = E.arena := hua
    have eas : ({ u with watching := false } : Solver).asg = E.asg := by show u.asg = E.asg; rw [F0]
    -- a watch false before the elimination gives a true literal (root part of the watch invariant)
    have hroot : ∀ w, (w = E.arena.lit r 0 ∨ w = E.arena.lit r 1) →
        FF { u with watching := false } w →
        ∃ x ∈ ({ u with watching := false } : Solver).clauseL r, ({ u with watching := false } : Solver).IsTrue x := by
      intro w hw ⟨f0, n0⟩
      have hf0 : E.IsFalse w := by unfold IsFalse at f0 ⊢; rw [eas] at f0; exact f0
      have hn0 : NOT w ∉ E.trailL := by rw [ht]; simp
      obtain ⟨x, hx, hxt, -⟩ := hinv.rootWatch hcl3 hw ⟨hf0, Or.inr ⟨hn0, hlvE _ hf0, rfl⟩⟩ (hlvE _ hf0)
      refine ⟨x, ?_, ?_⟩
      · show x ∈ (List.range (u.arena.size r).toNat).map (u.arena.lit r); rw [hua]; exact hx
      · unfold IsTrue at hxt ⊢; rw [eas]; exact hxt
    by_cases hff0 : FF { u with watching := false } (({ u with watching := false } : Solver).arena.lit r 0)
    · exact Or.inl (hroot _ (Or.inl (by rw [ea])) hff0)
    by_cases hff1 : FF { u with watching := false } (({ u with watching := false } : Solver).arena.lit r 1)
    · exact Or.inl (hroot _ (Or.inr (by rw [ea])) hff1)
    exact Or.inr ⟨hff0, hff1⟩
  · -- the coverage
    have hc1 : CovRel u (bv { u with watching := false }) := by
      refine CovRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => hτ.irr d ?_, fun x hx => hτ.roots x hx⟩) rfl rfl rfl
      rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
      · exact Or.inl ⟨r, hr, hred, rfl⟩
      · exact Or.inr ⟨a, b, by unfold BinWatched; rw [hVE]; exact hab, rfl⟩
    exact CovP.of (hN.cont.cov.trans hc1)
  · -- no tautological large clause
    have : E.LiveRef r := by
      have h' : u.LiveRef r := hr
      unfold LiveRef refsL at h' ⊢; rw [hua] at h'; exact h'
    have h2 := hX.taut r this
    show NoTaut ((List.range (u.arena.size r).toNat).map (u.arena.lit r))
    rw [hua]; exact h2
  · -- no tautological binary clause
    exact hbtu a b ((hTB a b).mp ((dsh_bin _ a b).mpr hab))

end Entry

end Solver
end LeanKissat
