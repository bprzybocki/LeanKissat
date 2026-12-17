import LeanKissat.Proofs.RedSweepLits

/-!
# `reduce`: the clause loop of the sparse sweep (`sparse_sweep_garbage_clauses`)

All statements are relative to the state `w` at the start of the sweep; `A = w.arena`,
`Q` is the old chain from `start`.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- Literals of the clause at `o` that are not false at the root level. -/
def filt (w : Solver) (o : Ref) : List Lit := (w.clauseL o).filter (fun x => !w.rootF x)

/-- The clause at `o` is satisfied at the root level. -/
def SatW (w : Solver) (o : Ref) : Prop := ∃ x ∈ w.clauseL o, w.rootT x = true

/-- Facts about the state at the start of the sweep. -/
structure SwPre (w : Solver) (start : Ref) (Q : List Ref) : Prop where
  lay : w.arena.Layout
  lq : LayoutTo w.arena start w.arena.sizeWards Q
  live : ∀ r ∈ Q, w.arena.garbage r = false → (∀ x ∈ w.clauseL r, w.ValidLit x) ∧ (w.clauseL r).Nodup
  reasons : w.ReasonOK
  rb : ∀ l, w.IsTrue l → 0 < w.lvl l → w.binOf l = false → w.reasonOf l ≠ DECISION_REASON →
    start ≤ w.reasonOf l → w.arena.reason (w.reasonOf l) = true
  core : w.Core
  words : ∀ l, WordsOK (w.watchesOf l).data.toList
  watchesSize : 2 * w.vars.toNat ≤ w.watches.size
  varsBound : w.vars.toNat < 2 ^ 30
  rsize : w.vars.toNat ≤ w.asg.aReason.size ∧ w.vars.toNat ≤ w.asg.aBits.size
  pre : ∃ P, LayoutTo w.arena 0 start.toNat P ∧ w.refsL = P ++ Q
  /-- the trail is flushed: no literal on it is fixed -/
  upos : ∀ l ∈ w.trailL, 0 < w.lvl l
  /-- a live clause is satisfied at the root level or keeps both watches (C asserts `2 < new_size`
    for the swept clauses that stay large) -/
  two : ∀ r ∈ Q, w.arena.garbage r = false → SatW w r ∨ 2 ≤ (filt w r).length
  /-- a marked live clause is the (large) reason of a true literal (`kissat_mark_reason_clauses`
    is the only writer of reason bits, and they are clear before it) -/
  rbr : ∀ r ∈ Q, w.arena.garbage r = false → w.arena.reason r = true →
    ∃ l, w.IsTrue l ∧ 0 < w.lvl l ∧ w.binOf l = false ∧ w.reasonOf l = r

/-- Status of the reason of a true literal `l` during the sweep. -/
def RS (w : Solver) (start : Ref) (s : Solver) (rest N : List Ref) (l : Lit) : Prop :=
  if w.binOf l = false ∧ w.reasonOf l ≠ DECISION_REASON ∧ start ≤ w.reasonOf l then
    (w.reasonOf l ∈ rest ∧ s.reasonOf l = w.reasonOf l ∧ s.binOf l = false) ∨
    (s.binOf l = false ∧ ∃ n ∈ N, s.reasonOf l = n ∧ s.arena.litsL n = filt w (w.reasonOf l)) ∨
    (s.binOf l = true ∧ s.BinWatched l (s.reasonOf l) ∧ s.reasonOf l ∈ filt w (w.reasonOf l) ∧
      s.reasonOf l ≠ l ∧ w.lvl (s.reasonOf l) = w.lvl l)
  else s.reasonOf l = w.reasonOf l ∧ s.binOf l = w.binOf l

/-- `RS` for a sweep that writes the literals mapped by `m` (compaction). -/
def RSm (w : Solver) (start : Ref) (m : Lit → Lit) (s : Solver) (rest N : List Ref) (l : Lit) : Prop :=
  if w.binOf l = false ∧ w.reasonOf l ≠ DECISION_REASON ∧ start ≤ w.reasonOf l then
    (w.reasonOf l ∈ rest ∧ s.reasonOf l = w.reasonOf l ∧ s.binOf l = false) ∨
    (s.binOf l = false ∧ ∃ n ∈ N, s.reasonOf l = n ∧ s.arena.litsL n = (filt w (w.reasonOf l)).map m) ∨
    (s.binOf l = true ∧ s.BinWatched (m l) (m (s.reasonOf l)) ∧ s.reasonOf l ∈ filt w (w.reasonOf l) ∧
      s.reasonOf l ≠ l ∧ w.lvl (s.reasonOf l) = w.lvl l)
  else s.reasonOf l = w.reasonOf l ∧ s.binOf l = w.binOf l

/-- The literal map of the non-compacting sweep is the identity. -/
theorem map_noCompact (L : List Lit) : L.map mapLiteralNoCompact = L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih]; rfl

theorem RSm_id {w : Solver} {start : Ref} {s : Solver} {rest N : List Ref} {l : Lit} :
    RSm w start mapLiteralNoCompact s rest N l ↔ RS w start s rest N l := by
  unfold RSm RS; simp only [map_noCompact]; rfl

/-- The solver without the fields changed by the sweep loop. -/
def stripS (s : Solver) : Solver :=
  { s with arena := default, asg := default, watches := #[], stats := default }

/-- The invariant of the clause loop of the sweep. -/
structure SwI (w : Solver) (start : Ref) (Q : List Ref) (m : Lit → Lit) (s : Solver) (st : SweepState) (src : Ref)
    (rest D N : List Ref) : Prop where
  qsplit : Q = D ++ rest
  lrest : LayoutTo w.arena src w.arena.sizeWards rest
  wsize : s.arena.words.size = w.arena.words.size
  untouched : EqOn s.arena w.arena (4 * src.toNat) w.arena.words.size
  pre : EqOn s.arena w.arena 0 (4 * start.toNat)
  dst1 : start.toNat ≤ st.dst.toNat
  dst2 : st.dst.toNat ≤ src.toNat
  lnew : LayoutTo s.arena start st.dst.toNat N
  newCl : ∀ n ∈ N, ∃ o ∈ D, w.arena.garbage o = false ∧ s.arena.litsL n = (filt w o).map m ∧
    s.arena.redundant n = w.arena.redundant o ∧ s.arena.garbage n = false ∧ s.arena.searched n = 2 ∧
    3 ≤ (s.arena.size n).toNat
  oldCl : ∀ o ∈ D, w.arena.garbage o = false → SatW w o ∨
    (∃ a b, filt w o = [a, b] ∧ s.BinWatched (m a) (m b) ∧ s.BinWatched (m b) (m a)) ∨
    (∃ n ∈ N, s.arena.litsL n = (filt w o).map m ∧ s.arena.redundant n = w.arena.redundant o)
  words : ∀ l, WordsOK (s.watchesOf l).data.toList
  ent : ∀ l, ∃ E : List Lit, s.entries l = w.entries l ++ E.map WEntry.bin
  binNew : ∀ a b, s.BinWatched a b → w.BinWatched a b ∨
    (s.BinWatched b a ∧ ∃ o ∈ D, w.arena.garbage o = false ∧ ((filt w o).map m = [a, b] ∨ (filt w o).map m = [b, a]))
  wsz : s.watches.size = w.watches.size
  asg : s.asg = { w.asg with aReason := s.asg.aReason, aBits := s.asg.aBits }
  rsz : s.asg.aReason.size = w.asg.aReason.size ∧ s.asg.aBits.size = w.asg.aBits.size
  bits : ∀ i b, AnaBit b → s.abit i b = w.abit i b
  reasons : ∀ l, w.IsTrue l → 0 < w.lvl l → RSm w start m s rest N l
  frame : stripS s = stripS w
  shr : ∀ n ∈ N, s.arena.shrunken n = false
  rb : ∀ n ∈ N, s.arena.reason n = false
  fr : ∀ r, st.firstRedundant = some r → r ∈ N
  /-- the binary watches added so far are symmetric -/
  bsym : ∀ a b, (s.entries a).count (.bin b) + (w.entries b).count (.bin a) = (s.entries b).count (.bin a) + (w.entries a).count (.bin b)
  /-- the reasons in the clauses not swept yet have not moved -/
  pend : ∀ l, w.IsTrue l → 0 < w.lvl l → w.binOf l = false → w.reasonOf l ∈ rest →
    s.reasonOf l = w.reasonOf l ∧ s.binOf l = false

theorem dropLast_fr (st : SweepState) (src first : Ref) :
    (st.dropLast src first).firstRedundant = st.firstRedundant := by
  unfold SweepState.dropLast; split <;> rfl

/-! ### The arena bounds through the sweep -/

/-- `last_irredundant` and `first_reducible` of the sweep state: the kept irredundant clauses are at or
  before `last_irredundant` (also the live irredundant clauses before `start`), the kept redundant ones
  at or after `first_reducible` (a kept clause). -/
structure SwK (w : Solver) (start : Ref) (s : Solver) (st : SweepState) (N : List Ref) : Prop where
  lia : ∀ y, st.lastIrredundant = some y → ∀ x, w.LiveRef x → w.arena.redundant x = false → x < start → x ≤ y
  lib : ∀ n ∈ N, s.arena.redundant n = false → ∃ y, st.lastIrredundant = some y ∧ n ≤ y ∧ y.toNat < st.dst.toNat
  frc : ∀ f, st.firstReducible = some f → f ∈ N
  frd : ∀ n ∈ N, s.arena.redundant n = true → ∃ f, st.firstReducible = some f ∧ f ≤ n
  frq : st.firstReducible = st.firstRedundant
  frr : ∀ f, st.firstReducible = some f → s.arena.redundant f = true

theorem sweepLarge_eqS (s : Solver) (dst src : Ref) (newSize : Nat) (L : SweepLits) (st : SweepState) :
    ∃ S : Solver, s.sweepLarge dst src newSize L st = (S, { (if S.arena.redundant dst then
      { st with firstReducible := if st.firstReducible.isNone then some dst else st.firstReducible,
                firstRedundant := if st.firstRedundant.isNone then some dst else st.firstRedundant }
      else { st with lastIrredundant := some dst }) with dst := S.arena.nextClause dst }) :=
  ⟨(s.sweepLarge dst src newSize L st).1, by unfold sweepLarge; rfl⟩

theorem red_lo {s s' : Solver} {start : Ref} {e : Nat} {N : List Ref} (hN : LayoutTo s.arena start e N)
    (hlo : EqOn s'.arena s.arena 0 (4 * e)) : ∀ n ∈ N, s'.arena.redundant n = s.arena.redundant n := by
  intro n hn
  have hb := (hN.mem_bounds n hn).2.1
  have hw := wardsOfClause_pos (s.arena.ext n)
  have := (header_eq_of_eqOn (hlo.mono (Nat.zero_le _) (by omega) : EqOn s'.arena s.arena (4 * n.toNat) (4 * n.toNat + 3))).1
  unfold redundant; exact flag_eq_of_word0 this _

theorem SwK.drop {w : Solver} {start : Ref} {s s' : Solver} {st : SweepState} {N : List Ref} {src : Ref}
    (hK : SwK w start s st N) (hN : LayoutTo s.arena start st.dst.toNat N) (hd2 : st.dst.toNat ≤ src.toNat)
    (hlo : EqOn s'.arena s.arena 0 (4 * st.dst.toNat)) : SwK w start s' (st.dropLast src start) N := by
  have hr := red_lo hN hlo
  have hdst : (st.dropLast src start).dst = st.dst := by unfold SweepState.dropLast; split <;> rfl
  have hfr : (st.dropLast src start).firstReducible = st.firstReducible := by
    unfold SweepState.dropLast; split <;> rfl
  refine ⟨fun y hy x hx hxr hxs => ?_, fun n hn hnr => ?_, fun f hf => hK.frc f (by rw [← hfr]; exact hf),
    fun n hn hnr => by rw [hfr]; exact hK.frd n hn (by rw [← hr n hn]; exact hnr),
    by rw [hfr, dropLast_fr]; exact hK.frq,
    fun f hf => by rw [hr f (hK.frc f (by rw [← hfr]; exact hf))]; exact hK.frr f (by rw [← hfr]; exact hf)⟩
  · unfold SweepState.dropLast at hy
    by_cases h1 : (st.lastIrredundant == some src) = true
    · rw [ite_eq_left h1] at hy
      by_cases h0 : (start == 0) = true
      · rw [ite_eq_left h0] at hy; simp at hy
      · rw [ite_eq_right h0] at hy; simp only [Option.some.injEq] at hy; rw [← hy]; exact UInt32.le_of_lt hxs
    · rw [ite_eq_right h1] at hy; exact hK.lia y hy x hx hxr hxs
  · obtain ⟨y, hy, h1, h2⟩ := hK.lib n hn (by rw [← hr n hn]; exact hnr)
    have hys : y ≠ src := fun e => by subst e; omega
    have hne : (st.lastIrredundant == some src) = false := by rw [hy]; simp [hys]
    refine ⟨y, ?_, h1, by rw [hdst]; exact h2⟩
    unfold SweepState.dropLast; rw [hne]; simp [hy]

theorem SwK.large {w : Solver} {start : Ref} {s S : Solver} {st : SweepState} {N : List Ref}
    (hK : SwK w start s st N) (hN : LayoutTo s.arena start st.dst.toNat N) (hd1 : start.toNat ≤ st.dst.toNat)
    (hlo : EqOn S.arena s.arena 0 (4 * st.dst.toNat))
    (hlt : st.dst.toNat < (S.arena.nextClause st.dst).toNat) :
    SwK w start S { (if S.arena.redundant st.dst then
      { st with firstReducible := if st.firstReducible.isNone then some st.dst else st.firstReducible,
                firstRedundant := if st.firstRedundant.isNone then some st.dst else st.firstRedundant }
      else { st with lastIrredundant := some st.dst }) with dst := S.arena.nextClause st.dst } (N ++ [st.dst]) := by
  have hr := red_lo hN hlo
  have hNlt : ∀ n ∈ N, n.toNat < st.dst.toNat := fun n hn => by
    have := (hN.mem_bounds n hn).2.1; have := wardsOfClause_pos (s.arena.ext n); omega
  cases hb : S.arena.redundant st.dst
  · -- an irredundant clause: it becomes the last irredundant one
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨fun y hy x _ _ hxs => ?_, fun n hn hnr => ⟨st.dst, rfl, ?_, hlt⟩, fun f hf => ?_, fun n hn hnr => ?_,
      hK.frq, fun f hf => by rw [hr f (hK.frc f hf)]; exact hK.frr f hf⟩
    · simp only [Option.some.injEq] at hy; rw [← hy]
      exact UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt (Nat.lt_of_lt_of_le (UInt32.lt_iff_toNat_lt.mp hxs) hd1))
    · rcases List.mem_append.mp hn with hn | hn
      · exact UInt32.le_of_lt (UInt32.lt_iff_toNat_lt.mpr (hNlt n hn))
      · simp at hn; rw [hn]; exact UInt32.le_refl _
    · exact List.mem_append_left _ (hK.frc f hf)
    · rcases List.mem_append.mp hn with hn | hn
      · exact hK.frd n hn (by rw [← hr n hn]; exact hnr)
      · simp at hn; rw [hn, hb] at hnr; simp at hnr
  · -- a redundant clause: it may become the first reducible one
    simp only [ite_true]
    refine ⟨fun y hy x hx hxr hxs => hK.lia y hy x hx hxr hxs, fun n hn hnr => ?_, fun f hf => ?_, fun n hn hnr => ?_,
      by show (if st.firstReducible.isNone then some st.dst else st.firstReducible) =
        (if st.firstRedundant.isNone then some st.dst else st.firstRedundant); rw [hK.frq], fun f hf => ?_⟩
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨y, hy, h1, h2⟩ := hK.lib n hn (by rw [← hr n hn]; exact hnr)
        exact ⟨y, hy, h1, by show y.toNat < (S.arena.nextClause st.dst).toNat; omega⟩
      · simp at hn; rw [hn, hb] at hnr; simp at hnr
    · cases hf0 : st.firstReducible with
      | none => rw [hf0] at hf; simp at hf; rw [← hf]; simp
      | some f0 => rw [hf0] at hf; simp at hf; rw [← hf]; exact List.mem_append_left _ (hK.frc f0 hf0)
    · cases hf0 : st.firstReducible with
      | none =>
        refine ⟨st.dst, by simp, ?_⟩
        rcases List.mem_append.mp hn with hn | hn
        · obtain ⟨f, hf, -⟩ := hK.frd n hn (by rw [← hr n hn]; exact hnr); rw [hf0] at hf; simp at hf
        · simp at hn; rw [hn]; exact UInt32.le_refl _
      | some f0 =>
        refine ⟨f0, by simp, ?_⟩
        rcases List.mem_append.mp hn with hn | hn
        · obtain ⟨f, hf, h1⟩ := hK.frd n hn (by rw [← hr n hn]; exact hnr)
          rw [hf0] at hf; simp at hf; rw [hf]; exact h1
        · simp at hn; rw [hn]
          exact UInt32.le_of_lt (UInt32.lt_iff_toNat_lt.mpr (hNlt f0 (hK.frc f0 hf0)))
    · show S.arena.redundant f = true
      cases hf0 : st.firstReducible with
      | none =>
        have hf' : (if st.firstReducible.isNone then some st.dst else st.firstReducible) = some f := hf
        rw [hf0] at hf'; simp at hf'; rw [← hf']; exact hb
      | some f0 =>
        have hf' : (if st.firstReducible.isNone then some st.dst else st.firstReducible) = some f := hf
        rw [hf0] at hf'; simp at hf'; rw [← hf', hr f0 (hK.frc f0 hf0)]; exact hK.frr f0 hf0

/-! ### Basic facts -/

theorem lt_of_bound {w : Solver} (h : w.arena.Layout) {x : Ref} {e : Nat} (he : e ≤ w.arena.sizeWards)
    (hx : x.toNat < e) : x.toNat < 2 ^ 31 := by
  have := h.bound; omega

/-- Two true literals with the same large reason are equal. -/
theorem reason_unique {w : Solver} (hc : w.Core) (hr : w.ReasonOK) {l l' : Lit}
    (ht : w.IsTrue l) (hl : 0 < w.lvl l) (ht' : w.IsTrue l') (hl' : 0 < w.lvl l')
    (hb : w.binOf l = false) (hb' : w.binOf l' = false) (hd : w.reasonOf l ≠ DECISION_REASON)
    (he : w.reasonOf l' = w.reasonOf l) : l' = l := by
  rcases hr l ht hl with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨_, _, _, h4, _⟩
  · exact absurd h hd
  · rw [hb] at h1; simp at h1
  · rcases hr l' ht' hl' with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨_, _, h3, _⟩
    · rw [he] at h; exact absurd h hd
    · rw [hb'] at h1; simp at h1
    · rw [he] at h3
      apply Classical.byContradiction; intro hne
      exact (hc.valCons l').2 ⟨ht', (h4 l' (List.mem_of_mem_take h3) hne).1⟩

/-- The reason clause of `l` is not satisfied at the root level. -/
theorem reason_not_sat {w : Solver} (hc : w.Core) (hr : w.ReasonOK) {l : Lit}
    (ht : w.IsTrue l) (hl : 0 < w.lvl l) (hb : w.binOf l = false) (hd : w.reasonOf l ≠ DECISION_REASON) :
    ¬ SatW w (w.reasonOf l) := by
  rintro ⟨x, hx, hxt⟩
  rcases hr l ht hl with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨_, _, _, h4, _⟩
  · exact hd h
  · rw [hb] at h1; simp at h1
  · unfold rootT at hxt
    simp only [Bool.and_eq_true, beq_iff_eq] at hxt
    have hxT : w.IsTrue x := (isTrue_iff_vTrue w x).mpr hxt.1
    by_cases e : x = l
    · subst e; unfold lvl at hl; unfold level' at hxt; rw [hxt.2] at hl; simp at hl
    · exact (hc.valCons x).2 ⟨hxT, (h4 x hx e).1⟩

theorem reason_live {w : Solver} (hr : w.ReasonOK) {l : Lit}
    (ht : w.IsTrue l) (hl : 0 < w.lvl l) (hb : w.binOf l = false) (hd : w.reasonOf l ≠ DECISION_REASON) :
    w.LiveRef (w.reasonOf l) := by
  rcases hr l ht hl with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨_, h2, _, _⟩
  · exact absurd h hd
  · rw [hb] at h1; simp at h1
  · exact h2

theorem SwI.head {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s : Solver} {st : SweepState} {src : Ref}
    {rest D N : List Ref} (h : SwI w start Q m s st src (src :: rest) D N) :
    src.toNat < w.arena.sizeWards ∧ w.arena.TermOK src ∧
    (w.arena.nextClause src).toNat = src.toNat + wardsOfClause (w.arena.ext src) ∧
    LayoutTo w.arena (w.arena.nextClause src) w.arena.sizeWards rest ∧
    s.arena.word0 src = w.arena.word0 src ∧ s.arena.size src = w.arena.size src ∧
    s.arena.nextClause src = w.arena.nextClause src ∧ s.arena.ext src = w.arena.ext src := by
  obtain ⟨_, hlt, hsh, hnext, hrest⟩ := h.lrest
  have hle := LayoutTo.le hrest
  have hw4 : 4 * src.toNat + 4 * wardsOfClause (w.arena.ext src) ≤ w.arena.words.size := by
    have := wardsOfClause_pos (w.arena.ext src)
    unfold sizeWards at *; omega
  have hm4 : 4 * src.toNat + 3 ≤ w.arena.words.size := by
    have := wardsOfClause_pos (w.arena.ext src); omega
  obtain ⟨e0, _, e2⟩ := header_eq_of_eqOn (h.untouched.mono (Nat.le_refl _) hm4)
  obtain ⟨e3, _⟩ := ext_of_eqOn (h.untouched.symm.mono (Nat.le_refl _) hw4) hsh
  exact ⟨hlt, hsh, hnext, hrest, e0, e2, nextClause_congr e3, e3⟩

theorem RSm.drop {w : Solver} {start : Ref} {m : Lit → Lit} {s : Solver} {src : Ref} {rest N : List Ref} {l : Lit}
    (h : RSm w start m s (src :: rest) N l)
    (hne : w.binOf l = false ∧ w.reasonOf l ≠ DECISION_REASON ∧ start ≤ w.reasonOf l → w.reasonOf l ≠ src) :
    RSm w start m s rest N l := by
  unfold RSm at *
  split
  · rename_i hc
    rw [ite_eq_left hc] at h
    rcases h with ⟨h1, h2, h3⟩ | h | h
    · rcases List.mem_cons.mp h1 with e | h1
      · exact absurd e (hne hc)
      · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rename_i hc
    rw [ite_eq_right hc] at h; exact h

theorem sweep_garbage {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s : Solver} {st : SweepState} {src : Ref}
    {rest D N : List Ref} (hp : SwPre w start Q) (hI : SwI w start Q m s st src (src :: rest) D N)
    (hg : s.arena.garbage src = true) :
    SwI w start Q m s (st.dropLast src start) (w.arena.nextClause src) rest (D ++ [src]) N := by
  obtain ⟨hlt, hsh, hnext, hrest, e0, e2, en⟩ := hI.head
  have hgA : w.arena.garbage src = true := by unfold garbage at *; rw [← flag_eq_of_word0 e0]; exact hg
  have hdst : (st.dropLast src start).dst = st.dst := by unfold SweepState.dropLast; split <;> rfl
  refine ⟨by rw [hI.qsplit]; simp, hrest, hI.wsize, hI.untouched.mono (by omega) (Nat.le_refl _), hI.pre,
    by rw [hdst]; exact hI.dst1, by rw [hdst]; have := hI.dst2; omega, by rw [hdst]; exact hI.lnew, ?_, ?_,
    hI.words, hI.ent, ?_, hI.wsz, hI.asg, hI.rsz, hI.bits, ?_, hI.frame, hI.shr, hI.rb,
    fun r h => hI.fr r (by rw [← dropLast_fr st src start]; exact h), hI.bsym,
    fun l ht hl hb hm => hI.pend l ht hl hb (List.mem_cons_of_mem _ hm)⟩
  · intro n hn
    obtain ⟨o, ho, h⟩ := hI.newCl n hn
    exact ⟨o, List.mem_append_left _ ho, h⟩
  · intro o ho hgo
    rcases List.mem_append.mp ho with ho | ho
    · exact hI.oldCl o ho hgo
    · simp at ho; subst ho; rw [hgA] at hgo; simp at hgo
  · intro a b hab
    rcases hI.binNew a b hab with h | ⟨hba, o, ho, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hba, o, List.mem_append_left _ ho, h⟩
  · intro l ht hl
    apply (hI.reasons l ht hl).drop
    intro hc e
    have := (reason_live hp.reasons ht hl hc.1 hc.2.1).2
    rw [e, hgA] at this; simp at this

theorem rootF_congr {s w : Solver} (h : s.asg = { w.asg with aReason := s.asg.aReason, aBits := s.asg.aBits })
    (x : Lit) : s.rootF x = w.rootF x ∧ s.rootT x = w.rootT x ∧ s.value x = w.value x := by
  have hv : s.asg.values = w.asg.values := by rw [h]
  have hl : s.asg.aLevel = w.asg.aLevel := by rw [h]
  unfold rootF rootT value level'
  rw [hv, hl]; exact ⟨rfl, rfl, rfl⟩

theorem validLit_ne_invalid {w : Solver} (hv : w.vars.toNat < 2 ^ 30) {x : Lit} (h : w.ValidLit x) :
    x ≠ INVALID_LIT := by
  intro e; subst e
  unfold ValidLit at h; rw [IDX_toNat] at h
  simp [INVALID_LIT] at h; omega

theorem clauseL_eq_range' (w : Solver) (r : Ref) :
    (List.range' 0 ((w.arena.size r).toNat - 0)).map (fun k => w.arena.lit r k) = w.clauseL r := by
  unfold clauseL; rw [Nat.sub_zero, List.range_eq_range']

/-- The literals of the swept clauses are mapped by `m` to valid literals. -/
def MapOK (w : Solver) (Q : List Ref) (m : Lit → Lit) : Prop :=
  ∀ r ∈ Q, w.arena.garbage r = false → ∀ x ∈ w.clauseL r, (m x).toNat < w.watches.size ∧ (m x).toNat < 2 ^ 31

/-- The literal phase of sweeping a non-garbage clause. -/
theorem sweep_lits_phase {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s : Solver} {st : SweepState} {src : Ref}
    {rest D N : List Ref} (hp : SwPre w start Q) (hm : MapOK w Q m) (hI : SwI w start Q m s st src (src :: rest) D N)
    (hg : w.arena.garbage src = false) :
    let r := sweepLits s m (litPos src 0) (s.arena.size src).toNat
      { words := (s.arena.copyWord0 st.dst src).words, qpos := litPos st.dst 0 } 0
    r.2.words.size = w.arena.words.size ∧
    litPos st.dst 0 ≤ r.2.qpos ∧ r.2.qpos ≤ litPos src 0 + (w.arena.size src).toNat ∧
    litPos src 0 + (w.arena.size src).toNat ≤ 4 * (w.arena.nextClause src).toNat ∧
    (∀ j, j ≠ 4 * st.dst.toNat → (j < litPos st.dst 0 ∨ r.2.qpos ≤ j) → r.2.words.get! j = s.arena.words.get! j) ∧
    r.2.words.get! (4 * st.dst.toNat) = w.arena.word0 src ∧
    (r.1 = false → SatW w src) ∧
    (r.1 = true → (∀ x ∈ w.clauseL src, w.rootT x = false) ∧ r.2.qpos = litPos st.dst 0 + (filt w src).length ∧
      (∀ k, k < (filt w src).length → r.2.words.get! (litPos st.dst 0 + k) = ((filt w src).map m).getD k 0) ∧
      LitAcc w m (filt w src) r.2) := by
  intro r
  obtain ⟨hlt, hsh, hnext, hrest, e0, e2, en⟩ := hI.head
  have hsz := hI.wsize
  have hm4 := hp.lay.mult4
  have hwp := wardsOfClause_pos (w.arena.ext src)
  have hwf := fits_ext w.arena src
  have hle := LayoutTo.le hrest
  have hd2 := hI.dst2
  have hsrc : src ∈ Q := by rw [hI.qsplit]; simp
  obtain ⟨hval, _⟩ := hp.live src hsrc hg
  have hcopy : (s.arena.copyWord0 st.dst src).words = s.arena.words.set! (4 * st.dst.toNat) (w.arena.word0 src) := by
    unfold copyWord0 setWord0 base; rw [e0]
  have hqs : 4 * st.dst.toNat < s.arena.words.size := by omega
  -- the literal function
  let f : Nat → Lit := fun k => w.arena.lit src k
  have hf : ∀ k < (s.arena.size src).toNat, m (f k) ≠ INVALID_LIT := by
    intro k hk
    rw [e2] at hk
    have := (hm src hsrc hg (f k) (by unfold clauseL; exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)).2
    intro e; rw [e] at this; simp [INVALID_LIT] at this
  have hw : ∀ k, 0 ≤ k → k < (s.arena.size src).toNat →
      (({ words := (s.arena.copyWord0 st.dst src).words, qpos := litPos st.dst 0 } : SweepLits)).words.get!
        (litPos src 0 + k) = f k := by
    intro k _ hk
    rw [e2] at hk
    show (s.arena.copyWord0 st.dst src).words.get! (litPos src 0 + k) = w.arena.lit src k
    rw [hcopy, U32Vec.get!_set!_ne _ _ _ _ (by unfold litPos base; omega)]
    exact hI.untouched _ (by unfold litPos base; omega) (by unfold litPos base; omega)
  have hacc : LitAcc s m [] ({ words := (s.arena.copyWord0 st.dst src).words, qpos := litPos st.dst 0 } : SweepLits) :=
    LitAcc.init _ _ _ rfl rfl rfl rfl rfl
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := sweepLits_spec s m (litPos src 0) (s.arena.size src).toNat f hf _ 0 [] hw
    (by dsimp only; unfold litPos base; omega) (Nat.zero_le _)
    (by dsimp only; rw [hcopy, U32Vec.size_set!, hsz, e2]; unfold litPos base; omega) hacc
  dsimp only at a1 a2 a3 a4 a6
  have hcl : (List.range' 0 ((s.arena.size src).toNat - 0)).map f = w.clauseL src := by
    rw [e2]; exact clauseL_eq_range' w src
  have hrF : ∀ x, s.rootF x = w.rootF x := fun x => (rootF_congr hI.asg x).1
  have hrT : ∀ x, s.rootT x = w.rootT x := fun x => (rootF_congr hI.asg x).2.1
  have hfl : ((List.range' 0 ((s.arena.size src).toNat - 0)).map f).filter (fun x => !s.rootF x) = filt w src := by
    rw [hcl]; unfold filt; congr 1; funext x; rw [hrF]
  rw [hfl] at a6; rw [hcl] at a5 a6
  refine ⟨by rw [a1, hcopy, U32Vec.size_set!, hsz], a2, by rw [← e2]; exact a3, by
      unfold litPos base; omega, fun j hj1 hj2 => ?_, ?_, fun e => ?_, fun e => ?_⟩
  · rw [a4 j hj2, hcopy, U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hj1)]
  · rw [a4 _ (Or.inl (by unfold litPos base; omega)), hcopy, U32Vec.get!_set!_self _ _ _ hqs]
  · obtain ⟨x, hx, hxt⟩ := a5 e; exact ⟨x, hx, by rw [← hrT]; exact hxt⟩
  · obtain ⟨b1, b2, b3, b4⟩ := a6 e
    refine ⟨fun x hx => by rw [← hrT]; exact b1 x hx, b2, b3, ?_⟩
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := b4
    have hv : ∀ x, s.value x = w.value x := fun x => (rootF_congr hI.asg x).2.2
    have hvf : s.value = w.value := funext hv
    refine ⟨by simpa using c0, by simpa using c1, by simpa using c2, fun h => ?_, fun h => ?_, ?_⟩
    · obtain ⟨m1, m2⟩ := c3 h; exact ⟨by simpa using m1, by rw [← hv]; exact m2⟩
    · obtain ⟨m1, m2⟩ := c4 h; exact ⟨by simpa using m1, by rw [← hv]; exact m2⟩
    · unfold LitCnt at c5 ⊢; rw [← hvf]; simpa using c5

/-- The new clauses are read from `[4 start, 4 dst)`. -/
theorem newPart_congr {a b : Arena} {start : Ref} {dst : Nat} {N : List Ref} (hN : LayoutTo a start dst N)
    (he : EqOn b a (4 * start.toNat) (4 * dst)) :
    LayoutTo b start dst N ∧ ∀ n ∈ N, b.word0 n = a.word0 n ∧ b.searched n = a.searched n ∧
      b.size n = a.size n ∧ b.litsL n = a.litsL n := by
  refine ⟨hN.congr he.symm, fun n hn => ?_⟩
  obtain ⟨h1, h2, _⟩ := hN.mem_bounds n hn
  have := wardsOfClause_mono (size_le_ext a n)
  have := clause_eq_of_eqOn (a := a) (b := b) (x := n) (he.symm.mono (by omega) (by omega))
  exact ⟨this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.symm⟩

/-- Invariant transfer when only arena words in `[4 dst, 4 next)` changed and nothing else
  relevant: the sweep of a satisfied clause. -/
theorem sweep_sat_inv {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s s2 : Solver} {st : SweepState} {src : Ref}
    {rest D N : List Ref} (hp : SwPre w start Q) (hI : SwI w start Q m s st src (src :: rest) D N)
    (hg : w.arena.garbage src = false) (hsat : SatW w src)
    (ha : s2.arena.words.size = s.arena.words.size)
    (hlo : EqOn s2.arena s.arena 0 (4 * st.dst.toNat))
    (hhi : EqOn s2.arena s.arena (4 * (w.arena.nextClause src).toNat) s.arena.words.size)
    (hasg : s2.asg = s.asg) (hwat : s2.watches = s.watches) (hfr : stripS s2 = stripS s) :
    SwI w start Q m s2 (st.dropLast src start) (w.arena.nextClause src) rest (D ++ [src]) N := by
  obtain ⟨hlt, hsh, hnext, hrest, e0, e2, en⟩ := hI.head
  have hdst : (st.dropLast src start).dst = st.dst := by unfold SweepState.dropLast; split <;> rfl
  have hd1 := hI.dst1
  have hd2 := hI.dst2
  have hwp := wardsOfClause_pos (w.arena.ext src)
  obtain ⟨n1, n2⟩ := newPart_congr hI.lnew (hlo.mono (Nat.zero_le _) (Nat.le_refl _))
  have eE : ∀ l, s2.entries l = s.entries l := by intro l; simp [entries, watchesOf, hwat]
  have eB : ∀ a b, s2.BinWatched a b ↔ s.BinWatched a b := by intro a b; simp [BinWatched, eE]
  have eR : ∀ l, s2.reasonOf l = s.reasonOf l := by intro l; simp [reasonOf, reasonIdx, hasg]
  have eBo : ∀ l, s2.binOf l = s.binOf l := by intro l; simp [binOf, isBinaryReason, abit, abits, hasg]
  have hlit : ∀ n ∈ N, s2.arena.litsL n = s.arena.litsL n := fun n hn => (n2 n hn).2.2.2
  refine ⟨by rw [hI.qsplit]; simp, hrest, by rw [ha, hI.wsize], ?_, ?_, by rw [hdst]; exact hd1,
    by rw [hdst]; omega, by rw [hdst]; exact n1, ?_, ?_, ?_, ?_, ?_, by rw [hwat]; exact hI.wsz,
    by rw [hasg]; exact hI.asg, by rw [hasg]; exact hI.rsz, ?_, ?_, by rw [hfr]; exact hI.frame,
    fun n hn => by unfold shrunken; rw [flag_eq_of_word0 (n2 n hn).1]; exact hI.shr n hn,
    fun n hn => by unfold reason; rw [flag_eq_of_word0 (n2 n hn).1]; exact hI.rb n hn,
    fun r h => hI.fr r (by rw [← dropLast_fr st src start]; exact h), fun a b => by rw [eE, eE]; exact hI.bsym a b,
    fun l ht hl hb hm => by rw [eR, eBo]; exact hI.pend l ht hl hb (List.mem_cons_of_mem _ hm)⟩
  · intro j h1 h2
    rw [hhi j h1 (by rw [hI.wsize]; exact h2)]
    exact hI.untouched j (by omega) h2
  · intro j h1 h2
    rw [hlo j h1 (by omega)]; exact hI.pre j h1 h2
  · intro n hn
    obtain ⟨o, ho, h1, h2, h3, h4, h5, h6⟩ := hI.newCl n hn
    obtain ⟨m0, m1, m2, m3⟩ := n2 n hn
    refine ⟨o, List.mem_append_left _ ho, h1, by rw [m3, h2], ?_, ?_, by rw [m1, h5], by rw [m2]; exact h6⟩
    · unfold redundant; rw [flag_eq_of_word0 m0]; exact h3
    · unfold garbage; rw [flag_eq_of_word0 m0]; exact h4
  · intro o ho hgo
    rcases List.mem_append.mp ho with ho | ho
    · rcases hI.oldCl o ho hgo with h | ⟨a, b, h1, h2, h3⟩ | ⟨n, hn, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨a, b, h1, (eB _ _).mpr h2, (eB _ _).mpr h3⟩)
      · refine Or.inr (Or.inr ⟨n, hn, by rw [hlit n hn, h1], ?_⟩)
        unfold redundant; rw [flag_eq_of_word0 (n2 n hn).1]; exact h2
    · simp at ho; subst ho; exact Or.inl hsat
  · intro l; unfold watchesOf; rw [hwat]; exact hI.words l
  · intro l; rw [eE]; exact hI.ent l
  · intro a b hab
    rcases hI.binNew a b ((eB a b).mp hab) with h | ⟨hba, o, ho, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨(eB b a).mpr hba, o, List.mem_append_left _ ho, h⟩
  · intro i b hb; unfold abit abits; rw [hasg]; exact hI.bits i b hb
  · intro l ht hl
    have hR := (hI.reasons l ht hl).drop (fun hc e => by
      have := reason_not_sat hp.core hp.reasons ht hl hc.1 hc.2.1; rw [e] at this; exact this hsat)
    unfold RSm at hR ⊢
    split
    · rename_i hc
      rw [ite_eq_left hc] at hR
      rw [eR, eBo]
      rcases hR with h | ⟨h1, n, hn, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, n, hn, h2, by rw [hlit n hn, h3]⟩)
      · exact Or.inr (Or.inr ⟨h1, (eB _ _).mpr h2, h3, h4⟩)
    · rename_i hc
      rw [ite_eq_right hc] at hR
      rw [eR, eBo]; exact hR

theorem src_ne_decision {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s : Solver} {st : SweepState} {src : Ref}
    {rest D N : List Ref} (hp : SwPre w start Q) (hI : SwI w start Q m s st src (src :: rest) D N) :
    src ≠ DECISION_REASON := by
  obtain ⟨hlt, _⟩ := hI.head
  have := hp.lay.bound
  intro e; rw [e] at hlt; simp [DECISION_REASON] at hlt; omega

/-- A true literal whose current (large) reason is the clause being swept had it as old reason. -/
theorem forced_reason {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s : Solver} {st : SweepState} {src : Ref}
    {rest D N : List Ref} (hp : SwPre w start Q) (hI : SwI w start Q m s st src (src :: rest) D N) {f : Lit}
    (ht : w.IsTrue f) (hl : 0 < w.lvl f) (hr : s.reasonOf f = src) (hb : s.binOf f = false) :
    w.reasonOf f = src ∧ w.binOf f = false ∧ start ≤ src := by
  have hdec := src_ne_decision hp hI
  have hss : start ≤ src := by
    have := hI.dst1; have := hI.dst2
    rw [UInt32.le_iff_toNat_le]; omega
  have hR := hI.reasons f ht hl
  unfold RSm at hR
  split at hR
  · rename_i hc
    rcases hR with ⟨h1, h2, h3⟩ | ⟨h1, n, hn, h2, h3⟩ | ⟨h1, _⟩
    · rw [hr] at h2; exact ⟨h2.symm, hc.1, hss⟩
    · exfalso
      rw [hr] at h2; subst h2
      have := (hI.lnew.mem_bounds _ hn).2.1
      have := wardsOfClause_pos (s.arena.ext src)
      have := hI.dst2; omega
    · rw [hb] at h1; simp at h1
  · rename_i hc
    exfalso; apply hc
    rw [← hR.1, ← hR.2, hr, hb]
    exact ⟨rfl, hdec, hss⟩

theorem idx_ne_of_true {w : Solver} (hc : w.Core) {l f : Lit} (hl : w.IsTrue l) (hf : w.IsTrue f) (hne : l ≠ f) :
    IDX l ≠ IDX f := by
  intro e
  rcases (IDX_eq_iff l f).mp e with h | h
  · exact hne h
  · subst h
    exact (hc.valCons (NOT f)).2 ⟨hl, (hc.valCons f).1.mp hf⟩

theorem watchBinary_entries (s : Solver) (x y : Lit) (hx : x.toNat < s.watches.size) (hy : y.toNat < s.watches.size)
    (hx31 : x.toNat < 2 ^ 31) (hy31 : y.toNat < 2 ^ 31) (hW : ∀ l, WordsOK (s.watchesOf l).data.toList) :
    (∀ l, WordsOK ((s.watchBinary x y).watchesOf l).data.toList) ∧
    (∀ l, (s.watchBinary x y).entries l =
      s.entries l ++ (if l = x then [WEntry.bin y] else []) ++ (if l = y then [WEntry.bin x] else [])) ∧
    (s.watchBinary x y).watches.size = s.watches.size := by
  have h1 := (watchOther_adds s x y hx).entries hW (show WEntry.WF (.bin y) from hy31)
  have hsz1 : (s.watchOther x y).watches.size = s.watches.size := modifyWatches_size _ _ _
  have hW1 : ∀ l, WordsOK ((s.watchOther x y).watchesOf l).data.toList := fun l => (h1 l).2
  have h2 := (watchOther_adds (s.watchOther x y) y x (by rw [hsz1]; exact hy)).entries hW1
    (show WEntry.WF (.bin x) from hx31)
  refine ⟨fun l => (h2 l).2, fun l => ?_, by
    show ((s.watchOther x y).watchOther y x).watches.size = _
    rw [show ((s.watchOther x y).watchOther y x).watches.size = (s.watchOther x y).watches.size from
      modifyWatches_size _ _ _, hsz1]⟩
  unfold watchBinary
  rw [(h2 l).1, (h1 l).1]
  by_cases ex : l = x <;> by_cases ey : l = y
  · rw [ite_eq_left ey, ite_eq_left ex, ite_eq_left ex, ite_eq_left ey]; try simp
  · rw [ite_eq_right ey, ite_eq_left ex, ite_eq_left ex, ite_eq_right ey]; try simp
  · rw [ite_eq_left ey, ite_eq_right ex, ite_eq_right ex, ite_eq_left ey]; try simp
  · rw [ite_eq_right ey, ite_eq_right ex, ite_eq_right ex, ite_eq_right ey]; try simp

theorem abit_or_binary (v : UInt8) (b : UInt8) (hb : AnaBit b) :
    ((v ||| ABits.binary) &&& b != 0) = (v &&& b != 0) := by
  have key : ((v ||| ABits.binary) &&& b = 0) ↔ (v &&& b = 0) := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [ABits.analyzed, ABits.binary, ABits.poisoned, ABits.removable, ABits.shrinkable] <;>
      constructor <;> intro h <;> bv_k
  cases h1 : ((v ||| ABits.binary) &&& b != 0) <;> cases h2 : (v &&& b != 0) <;> simp_all

/-- No true literal has the clause at `src` as large reason. -/
def NoReason (w : Solver) (start src : Ref) : Prop :=
  ∀ l, w.IsTrue l → 0 < w.lvl l → w.binOf l = false → w.reasonOf l ≠ DECISION_REASON → start ≤ w.reasonOf l →
    w.reasonOf l ≠ src

/-- The assignment update of a reason moved to `y` (`binary = true`: binary reason, else large). -/
def moveAsg (s : Solver) (f : Lit) (y : UInt32) (binary : Bool) : Asg :=
  if binary then
    { s.asg with aBits := s.asg.aBits.set! (IDX f).toNat (s.abits (IDX f) ||| ABits.binary),
                 aReason := s.asg.aReason.set! (IDX f).toNat y }
  else { s.asg with aReason := s.asg.aReason.set! (IDX f).toNat y }

theorem moveAsg_reads {s t : Solver} {f : Lit} {y : UInt32} {binary : Bool} (h : t.asg = moveAsg s f y binary)
    (hf : (IDX f).toNat < s.asg.aReason.size) (hfb : (IDX f).toNat < s.asg.aBits.size) (l : Lit) :
    t.reasonOf l = (if IDX l = IDX f then y else s.reasonOf l) ∧
    t.binOf l = (if IDX l = IDX f then (binary || s.binOf l) else s.binOf l) ∧
    (∀ b, AnaBit b → t.abit (IDX l) b = s.abit (IDX l) b) ∧
    t.asg.aReason.size = s.asg.aReason.size ∧ t.asg.aBits.size = s.asg.aBits.size := by
  have hR : t.asg.aReason = s.asg.aReason.set! (IDX f).toNat y := by rw [h]; unfold moveAsg; split <;> rfl
  have hB : t.asg.aBits = if binary then s.asg.aBits.set! (IDX f).toNat (s.abits (IDX f) ||| ABits.binary)
      else s.asg.aBits := by rw [h]; unfold moveAsg; split <;> rfl
  have hbit : ∀ b, t.abit (IDX l) b = if IDX l = IDX f ∧ binary = true then
      ((s.abits (IDX f) ||| ABits.binary) &&& b != 0) else s.abit (IDX l) b := by
    intro b
    unfold abit abits; rw [hB]
    cases binary
    · simp
    · simp only [ite_true, and_true]
      rw [ByteArray.get!_set!]
      by_cases e : IDX l = IDX f
      · rw [ite_eq_left ⟨by rw [e], hfb⟩, ite_eq_left e]; rfl
      · rw [ite_eq_right (fun h => e (UInt32.toNat_inj.mp h.1.symm)), ite_eq_right e]
  refine ⟨?_, ?_, fun b hb => ?_, by rw [hR]; simp, by rw [hB]; split <;> simp⟩
  · unfold reasonOf reasonIdx; rw [hR, U32Vec.get!_set!]
    by_cases e : IDX l = IDX f
    · rw [ite_eq_left e, ite_eq_left ⟨by rw [e], by rw [e]; exact hf⟩]
    · rw [ite_eq_right e, ite_eq_right (fun h => e (UInt32.toNat_inj.mp h.1.symm))]
  · unfold binOf isBinaryReason; rw [hbit]
    by_cases e : IDX l = IDX f
    · rw [ite_eq_left e]
      cases binary
      · simp [e]
      · simp only [true_and, e, ite_true, Bool.true_or]
        have : (s.abits (IDX f) ||| ABits.binary) &&& ABits.binary = 2 := by unfold ABits.binary; bv_k
        rw [this]; decide
    · rw [ite_eq_right e, ite_eq_right (fun h => e h.1)]
  · rw [hbit]
    split
    · rename_i hc
      rw [abit_or_binary _ b hb]; unfold abit abits; rw [hc.1]
    · rfl

theorem RSm.mono {w : Solver} {start : Ref} {m : Lit → Lit} {s s' : Solver} {rest N N' : List Ref} {l : Lit}
    (h : RSm w start m s rest N l) (he : s'.reasonOf l = s.reasonOf l ∧ s'.binOf l = s.binOf l)
    (hN : ∀ n ∈ N, n ∈ N' ∧ s'.arena.litsL n = s.arena.litsL n)
    (hB : ∀ a b, s.BinWatched a b → s'.BinWatched a b) : RSm w start m s' rest N' l := by
  unfold RSm at *
  rw [he.1, he.2]
  split
  · rename_i hc
    rw [ite_eq_left hc] at h
    rcases h with h | ⟨h1, n, hn, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, n, (hN n hn).1, h2, by rw [(hN n hn).2, h3]⟩)
    · exact Or.inr (Or.inr ⟨h1, hB _ _ h2, h3, h4⟩)
  · rename_i hc
    rw [ite_eq_right hc] at h; exact h

/-- The new reason of the literal `f` forced by the clause at `src`. -/
def NewR (w : Solver) (m : Lit → Lit) (src : Ref) (s : Solver) (N : List Ref) (f : Lit) : Prop :=
  (s.binOf f = false ∧ ∃ n ∈ N, s.reasonOf f = n ∧ s.arena.litsL n = (filt w src).map m) ∨
  (s.binOf f = true ∧ s.BinWatched (m f) (m (s.reasonOf f)) ∧ s.reasonOf f ∈ filt w src ∧ s.reasonOf f ≠ f ∧
    w.lvl (s.reasonOf f) = w.lvl f)

theorem rs_after {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s s' : Solver} {st : SweepState} {src : Ref}
    {rest D N N' : List Ref} (hp : SwPre w start Q) (hI : SwI w start Q m s st src (src :: rest) D N)
    (hN : ∀ n ∈ N, n ∈ N' ∧ s'.arena.litsL n = s.arena.litsL n)
    (hB : ∀ a b, s.BinWatched a b → s'.BinWatched a b)
    (hupd : ((∀ l, s'.reasonOf l = s.reasonOf l ∧ s'.binOf l = s.binOf l) ∧ NoReason w start src) ∨
      ∃ f, w.IsTrue f ∧ 0 < w.lvl f ∧ s.reasonOf f = src ∧ s.binOf f = false ∧
        (∀ l, w.IsTrue l → l ≠ f → s'.reasonOf l = s.reasonOf l ∧ s'.binOf l = s.binOf l) ∧
        NewR w m src s' N' f) :
    ∀ l, w.IsTrue l → 0 < w.lvl l → RSm w start m s' rest N' l := by
  intro l ht hl
  have hR := hI.reasons l ht hl
  rcases hupd with ⟨he, hno⟩ | ⟨f, hft, hfl, hfr, hfb, he, hnew⟩
  · exact (hR.drop (fun hc => hno l ht hl hc.1 hc.2.1 hc.2.2)).mono (he l) hN hB
  · by_cases e : l = f
    · subst e
      obtain ⟨k1, k2, k3⟩ := forced_reason hp hI ht hl hfr hfb
      unfold RSm
      rw [ite_eq_left ⟨k2, by rw [k1]; exact src_ne_decision hp hI, by rw [k1]; exact k3⟩, k1]
      exact Or.inr hnew
    · apply (hR.drop _).mono (he l ht e) hN hB
      intro hc e2
      obtain ⟨k1, k2, _⟩ := forced_reason hp hI hft hfl hfr hfb
      exact e (reason_unique hp.core hp.reasons hft hfl ht hl k2 hc.1 (by rw [k1]; exact src_ne_decision hp hI)
        (by rw [e2, k1]))

/-- The clause being swept is not among the later ones. -/
theorem src_not_mem_rest {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s : Solver} {st : SweepState}
    {src : Ref} {rest D N : List Ref} (hI : SwI w start Q m s st src (src :: rest) D N) : src ∉ rest := by
  obtain ⟨_, _, hnext, hrest, _⟩ := hI.head
  have := wardsOfClause_pos (w.arena.ext src)
  intro h; have := (hrest.mem_bounds src h).1; omega

theorem pend_after {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s s' : Solver} {st : SweepState} {src : Ref}
    {rest D N N' : List Ref} (_hp : SwPre w start Q) (hI : SwI w start Q m s st src (src :: rest) D N)
    (hupd : ((∀ l, s'.reasonOf l = s.reasonOf l ∧ s'.binOf l = s.binOf l) ∧ NoReason w start src) ∨
      ∃ f, w.IsTrue f ∧ 0 < w.lvl f ∧ s.reasonOf f = src ∧ s.binOf f = false ∧
        (∀ l, w.IsTrue l → l ≠ f → s'.reasonOf l = s.reasonOf l ∧ s'.binOf l = s.binOf l) ∧
        NewR w m src s' N' f) :
    ∀ l, w.IsTrue l → 0 < w.lvl l → w.binOf l = false → w.reasonOf l ∈ rest →
      s'.reasonOf l = w.reasonOf l ∧ s'.binOf l = false := by
  intro l ht hl hb hm
  have hne : w.reasonOf l ≠ src := fun e => src_not_mem_rest hI (e ▸ hm)
  obtain ⟨h1, h2⟩ := hI.pend l ht hl hb (List.mem_cons_of_mem _ hm)
  rcases hupd with ⟨he, _⟩ | ⟨f, _, _, hfr, _, he, _⟩
  · rw [(he l).1, (he l).2]; exact ⟨h1, h2⟩
  · by_cases e : l = f
    · subst e; exact absurd (h1.symm.trans hfr) hne
    · rw [(he l ht e).1, (he l ht e).2]; exact ⟨h1, h2⟩

theorem validLit_bounds {w : Solver} (hp2 : 2 * w.vars.toNat ≤ w.watches.size) (hv : w.vars.toNat < 2 ^ 30)
    {x : Lit} (h : w.ValidLit x) : x.toNat < w.watches.size ∧ x.toNat < 2 ^ 31 := by
  unfold ValidLit at h; rw [IDX_toNat] at h; omega

/-- Invariant transfer for a clause that became binary. -/
theorem mapOK_noCompact {w : Solver} {start : Ref} {Q : List Ref} (hp : SwPre w start Q) :
    MapOK w Q mapLiteralNoCompact :=
  fun r hr hg x hx => validLit_bounds hp.watchesSize hp.varsBound ((hp.live r hr hg).1 x hx)

theorem sweep_bin_inv {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s s' : Solver} {st : SweepState} {src : Ref}
    {rest D N : List Ref} (hp : SwPre w start Q) (hI : SwI w start Q m s st src (src :: rest) D N)
    (hg : w.arena.garbage src = false) {x0 y0 : Lit} (hK : filt w src = [x0, y0])
    (hxv : (m x0).toNat < w.watches.size ∧ (m x0).toNat < 2 ^ 31)
    (hyv : (m y0).toNat < w.watches.size ∧ (m y0).toNat < 2 ^ 31)
    (ha : s'.arena.words.size = s.arena.words.size)
    (hlo : EqOn s'.arena s.arena 0 (4 * st.dst.toNat))
    (hhi : EqOn s'.arena s.arena (4 * (w.arena.nextClause src).toNat) s.arena.words.size)
    (hwat : s'.watches = (s.watchBinary (m x0) (m y0)).watches)
    (hasg : s'.asg = { w.asg with aReason := s'.asg.aReason, aBits := s'.asg.aBits })
    (hrsz : s'.asg.aReason.size = s.asg.aReason.size ∧ s'.asg.aBits.size = s.asg.aBits.size)
    (hbits : ∀ i b, AnaBit b → s'.abit i b = s.abit i b)
    (hupd : ((∀ l, s'.reasonOf l = s.reasonOf l ∧ s'.binOf l = s.binOf l) ∧ NoReason w start src) ∨
      ∃ f, w.IsTrue f ∧ 0 < w.lvl f ∧ s.reasonOf f = src ∧ s.binOf f = false ∧
        (∀ l, w.IsTrue l → l ≠ f → s'.reasonOf l = s.reasonOf l ∧ s'.binOf l = s.binOf l) ∧
        NewR w m src s' N f)
    (hfr : stripS s' = stripS s) :
    SwI w start Q m s' (st.dropLast src start) (w.arena.nextClause src) rest (D ++ [src]) N := by
  obtain ⟨hlt, hsh, hnext, hrest, e0, e2, en⟩ := hI.head
  have hdst : (st.dropLast src start).dst = st.dst := by unfold SweepState.dropLast; split <;> rfl
  have hd1 := hI.dst1
  have hd2 := hI.dst2
  have hwp := wardsOfClause_pos (w.arena.ext src)
  obtain ⟨n1, n2⟩ := newPart_congr hI.lnew (hlo.mono (Nat.zero_le _) (Nat.le_refl _))
  have hlit : ∀ n ∈ N, s'.arena.litsL n = s.arena.litsL n := fun n hn => (n2 n hn).2.2.2
  have hwsz := hI.wsz
  have hKm : (filt w src).map m = [m x0, m y0] := by rw [hK]; rfl
  generalize hxe : m x0 = x at hxv hwat hKm
  generalize hye : m y0 = y at hyv hwat hKm
  obtain ⟨bx1, bx2⟩ := hxv
  obtain ⟨by1, by2⟩ := hyv
  obtain ⟨wb1, wb2, wb3⟩ := watchBinary_entries s x y (by omega) (by omega) bx2 by2 hI.words
  have eE : ∀ l, s'.entries l = s.entries l ++ (if l = x then [WEntry.bin y] else []) ++
      (if l = y then [WEntry.bin x] else []) := by
    intro l; rw [← wb2 l]; simp [entries, watchesOf, hwat]
  have hB : ∀ a b, s.BinWatched a b → s'.BinWatched a b := by
    intro a b h; unfold BinWatched at *; rw [eE]; simp [h]
  have hBx : s'.BinWatched x y := by unfold BinWatched; rw [eE]; simp
  have hBy : s'.BinWatched y x := by unfold BinWatched; rw [eE]; simp
  refine ⟨by rw [hI.qsplit]; simp, hrest, by rw [ha, hI.wsize], ?_, ?_, by rw [hdst]; exact hd1,
    by rw [hdst]; omega, by rw [hdst]; exact n1, ?_, ?_, ?_, ?_, ?_, by rw [hwat, wb3, hwsz],
    hasg, by rw [hrsz.1, hrsz.2]; exact hI.rsz, fun i b hb => by rw [hbits i b hb]; exact hI.bits i b hb,
    rs_after hp hI (fun n hn => ⟨hn, hlit n hn⟩) hB hupd, by rw [hfr]; exact hI.frame,
    fun n hn => by unfold shrunken; rw [flag_eq_of_word0 (n2 n hn).1]; exact hI.shr n hn,
    fun n hn => by unfold reason; rw [flag_eq_of_word0 (n2 n hn).1]; exact hI.rb n hn,
    fun r h => hI.fr r (by rw [← dropLast_fr st src start]; exact h), fun a b => ?_, pend_after hp hI hupd⟩
  rotate_right
  · rw [eE, eE]
    simp only [List.count_append, count_bin_ite]
    have h1 := hI.bsym a b
    have h2 := bin_inc_sym a b x y
    generalize (if a = x ∧ b = y then 1 else 0) = A1 at h2 ⊢
    generalize (if a = y ∧ b = x then 1 else 0) = A2 at h2 ⊢
    generalize (if b = x ∧ a = y then 1 else 0) = A3 at h2 ⊢
    generalize (if b = y ∧ a = x then 1 else 0) = A4 at h2 ⊢
    omega
  · intro j h1 h2
    rw [hhi j h1 (by rw [hI.wsize]; exact h2)]
    exact hI.untouched j (by omega) h2
  · intro j h1 h2
    rw [hlo j h1 (by omega)]; exact hI.pre j h1 h2
  · intro n hn
    obtain ⟨o, ho, h1, h2, h3, h4, h5, h6⟩ := hI.newCl n hn
    obtain ⟨m0, m1, m2, m3⟩ := n2 n hn
    refine ⟨o, List.mem_append_left _ ho, h1, by rw [m3, h2], ?_, ?_, by rw [m1, h5], by rw [m2]; exact h6⟩
    · unfold redundant; rw [flag_eq_of_word0 m0]; exact h3
    · unfold garbage; rw [flag_eq_of_word0 m0]; exact h4
  · intro o ho hgo
    rcases List.mem_append.mp ho with ho | ho
    · rcases hI.oldCl o ho hgo with h | ⟨a, b, h1, h2, h3⟩ | ⟨n, hn, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨a, b, h1, hB _ _ h2, hB _ _ h3⟩)
      · refine Or.inr (Or.inr ⟨n, hn, by rw [hlit n hn, h1], ?_⟩)
        unfold redundant; rw [flag_eq_of_word0 (n2 n hn).1]; exact h2
    · simp at ho; subst ho; exact Or.inr (Or.inl ⟨x0, y0, hK, by rw [hxe, hye]; exact hBx, by rw [hxe, hye]; exact hBy⟩)
  · intro l; unfold watchesOf; rw [hwat]; exact wb1 l
  · intro l
    obtain ⟨E, hE⟩ := hI.ent l
    refine ⟨E ++ (if l = x then [y] else []) ++ (if l = y then [x] else []), ?_⟩
    rw [eE, hE]
    have h1 : List.map WEntry.bin (if l = x then [y] else []) = (if l = x then [WEntry.bin y] else []) := by
      split <;> rfl
    have h2 : List.map WEntry.bin (if l = y then [x] else []) = (if l = y then [WEntry.bin x] else []) := by
      split <;> rfl
    simp only [List.map_append, List.append_assoc, h1, h2]
  · intro a b hab
    unfold BinWatched at hab; rw [eE] at hab
    simp only [List.mem_append] at hab
    rcases hab with (hab | hab) | hab
    · rcases hI.binNew a b hab with h | ⟨hba, o, ho, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨hB b a hba, o, List.mem_append_left _ ho, h⟩
    · split at hab
      · rename_i e; simp at hab; subst hab; subst e
        exact Or.inr ⟨hBy, src, by simp, hg, Or.inl hKm⟩
      · simp at hab
    · split at hab
      · rename_i e; simp at hab; subst hab; subst e
        exact Or.inr ⟨hBx, src, by simp, hg, Or.inr hKm⟩
      · simp at hab


theorem litsL_of_lits {a : Arena} {x : Ref} {K : List Lit} (hs : (a.size x).toNat = K.length)
    (hl : ∀ k, k < K.length → a.lit x k = K.getD k 0) : a.litsL x = K := by
  unfold litsL
  apply List.ext_getElem
  · simp [hs]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [hl i (by simpa using h2)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Invariant transfer for a clause that stays large (moved to `dst`). -/
theorem sweep_large_inv {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s s' : Solver} {st st' : SweepState} {src : Ref}
    {rest D N : List Ref} (hp : SwPre w start Q) (hI : SwI w start Q m s st src (src :: rest) D N)
    (hg : w.arena.garbage src = false) (hK3 : 3 ≤ (filt w src).length)
    (ha : s'.arena.words.size = s.arena.words.size)
    (hlo : EqOn s'.arena s.arena 0 (4 * st.dst.toNat))
    (hhi : EqOn s'.arena s.arena (4 * (w.arena.nextClause src).toNat) s.arena.words.size)
    (hred : s'.arena.redundant st.dst = w.arena.redundant src) (hgar : s'.arena.garbage st.dst = false)
    (hshr : s'.arena.shrunken st.dst = false) (hsize : (s'.arena.size st.dst).toNat = (filt w src).length)
    (hsea : s'.arena.searched st.dst = 2)
    (hlits : ∀ k, k < (filt w src).length → s'.arena.lit st.dst k = ((filt w src).map m).getD k 0)
    (hst : st'.dst = s'.arena.nextClause st.dst)
    (hwat : s'.watches = s.watches)
    (hasg : s'.asg = { w.asg with aReason := s'.asg.aReason, aBits := s'.asg.aBits })
    (hrsz : s'.asg.aReason.size = s.asg.aReason.size ∧ s'.asg.aBits.size = s.asg.aBits.size)
    (hbits : ∀ i b, AnaBit b → s'.abit i b = s.abit i b)
    (hupd : ((∀ l, s'.reasonOf l = s.reasonOf l ∧ s'.binOf l = s.binOf l) ∧ NoReason w start src) ∨
      ∃ f, w.IsTrue f ∧ 0 < w.lvl f ∧ s.reasonOf f = src ∧ s.binOf f = false ∧
        (∀ l, w.IsTrue l → l ≠ f → s'.reasonOf l = s.reasonOf l ∧ s'.binOf l = s.binOf l) ∧
        NewR w m src s' (N ++ [st.dst]) f)
    (hfr : stripS s' = stripS s) (hrb : s'.arena.reason st.dst = false)
    (hfrd : ∀ r, st'.firstRedundant = some r → st.firstRedundant = some r ∨ r = st.dst) :
    SwI w start Q m s' st' (w.arena.nextClause src) rest (D ++ [src]) (N ++ [st.dst]) := by
  obtain ⟨hlt, hsh, hnext, hrest, e0, e2, en⟩ := hI.head
  have hd1 := hI.dst1
  have hd2 := hI.dst2
  have hwp := wardsOfClause_pos (w.arena.ext src)
  have hKle : (filt w src).length ≤ (w.arena.size src).toNat := by
    unfold filt clauseL; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hwm := wardsOfClause_mono hKle
  have hwm2 := wardsOfClause_mono (size_le_ext w.arena src)
  have hwK := wardsOfClause_pos (filt w src).length
  have hbound := hp.lay.bound
  have hle := LayoutTo.le hrest
  obtain ⟨n1, n2⟩ := newPart_congr hI.lnew (hlo.mono (Nat.zero_le _) (Nat.le_refl _))
  have hlit : ∀ n ∈ N, s'.arena.litsL n = s.arena.litsL n := fun n hn => (n2 n hn).2.2.2
  have hnd : (s'.arena.nextClause st.dst).toNat = st.dst.toNat + wardsOfClause (filt w src).length := by
    unfold nextClause
    have hw32 : wardsOfClause (filt w src).length < 2 ^ 32 := by omega
    rw [actualWards_of_not_shrunken _ _ hshr, hsize, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hw32]
    exact Nat.mod_eq_of_lt (by omega)
  have hdst' : st'.dst.toNat = st.dst.toNat + wardsOfClause (filt w src).length := by rw [hst, hnd]
  have hlay1 : LayoutTo s'.arena st.dst st'.dst.toNat [st.dst] :=
    ⟨rfl, by omega, termOK_of_not_shrunken _ _ hshr, by rw [hnd, ext_of_not_shrunken _ _ hshr, hsize], by rw [← hst]; rfl⟩
  have hlitsD : s'.arena.litsL st.dst = (filt w src).map m :=
    litsL_of_lits (by rw [hsize, List.length_map]) (fun k hk => hlits k (by simpa using hk))
  have eE : ∀ l, s'.entries l = s.entries l := by intro l; simp [entries, watchesOf, hwat]
  have eB : ∀ a b, s'.BinWatched a b ↔ s.BinWatched a b := by intro a b; simp [BinWatched, eE]
  refine ⟨by rw [hI.qsplit]; simp, hrest, by rw [ha, hI.wsize], ?_, ?_, by omega, by rw [hdst']; omega,
    n1.append hlay1, ?_, ?_, ?_, ?_, ?_, by rw [hwat]; exact hI.wsz,
    hasg, by rw [hrsz.1, hrsz.2]; exact hI.rsz, fun i b hb => by rw [hbits i b hb]; exact hI.bits i b hb,
    rs_after hp hI (fun n hn => ⟨List.mem_append_left _ hn, hlit n hn⟩) (fun a b h => (eB a b).mpr h) hupd,
    by rw [hfr]; exact hI.frame, fun n hn => by
      rcases List.mem_append.mp hn with hn | hn
      · unfold shrunken; rw [flag_eq_of_word0 (n2 n hn).1]; exact hI.shr n hn
      · simp at hn; subst hn; exact hshr, fun n hn => by
      rcases List.mem_append.mp hn with hn | hn
      · unfold reason; rw [flag_eq_of_word0 (n2 n hn).1]; exact hI.rb n hn
      · simp at hn; subst hn; exact hrb, fun r h => by
      rcases hfrd r h with h | h
      · exact List.mem_append_left _ (hI.fr r h)
      · subst h; simp, fun a b => by rw [eE, eE]; exact hI.bsym a b, pend_after hp hI hupd⟩
  · intro j h1 h2
    rw [hhi j h1 (by rw [hI.wsize]; exact h2)]
    exact hI.untouched j (by omega) h2
  · intro j h1 h2
    rw [hlo j h1 (by omega)]; exact hI.pre j h1 h2
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨o, ho, h1, h2, h3, h4, h5, h6⟩ := hI.newCl n hn
      obtain ⟨m0, m1, m2, m3⟩ := n2 n hn
      refine ⟨o, List.mem_append_left _ ho, h1, by rw [m3, h2], ?_, ?_, by rw [m1, h5], by rw [m2]; exact h6⟩
      · unfold redundant; rw [flag_eq_of_word0 m0]; exact h3
      · unfold garbage; rw [flag_eq_of_word0 m0]; exact h4
    · simp at hn; subst hn
      exact ⟨src, by simp, hg, hlitsD, hred, hgar, hsea, by rw [hsize]; exact hK3⟩
  · intro o ho hgo
    rcases List.mem_append.mp ho with ho | ho
    · rcases hI.oldCl o ho hgo with h | ⟨a, b, h1, h2, h3⟩ | ⟨n, hn, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨a, b, h1, (eB _ _).mpr h2, (eB _ _).mpr h3⟩)
      · refine Or.inr (Or.inr ⟨n, List.mem_append_left _ hn, by rw [hlit n hn, h1], ?_⟩)
        unfold redundant; rw [flag_eq_of_word0 (n2 n hn).1]; exact h2
    · simp at ho; subst ho; exact Or.inr (Or.inr ⟨st.dst, by simp, hlitsD, hred⟩)
  · intro l; unfold watchesOf; rw [hwat]; exact hI.words l
  · intro l; rw [eE]; exact hI.ent l
  · intro a b hab
    rcases hI.binNew a b ((eB a b).mp hab) with h | ⟨hba, o, ho, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨(eB b a).mpr hba, o, List.mem_append_left _ ho, h⟩

/-! ### The code of the clause step -/

theorem stripS_watchBinary (t : Solver) (a b : Lit) : stripS (t.watchBinary a b) = stripS t := rfl
theorem watchBinary_fields (t : Solver) (a b : Lit) : (t.watchBinary a b).arena = t.arena ∧
    (t.watchBinary a b).asg = t.asg ∧ (t.watchBinary a b).vars = t.vars ∧
    (t.watchBinary a b).outOfResources = t.outOfResources := ⟨rfl, rfl, rfl, rfl⟩
theorem watchBinary_watches {t u : Solver} (h : t.watches = u.watches) (a b : Lit) :
    (t.watchBinary a b).watches = (u.watchBinary a b).watches := by
  simp only [watchBinary, watchOther, modifyWatches, h]

/-- `sweepBinary` does not read `L.words`. -/
theorem sweepBinary_words (s : Solver) (dst src : Ref) (L : SweepLits) (w : U32Vec) :
    s.sweepBinary dst src { L with words := w } = s.sweepBinary dst src L := by
  unfold sweepBinary; rfl

/-- `sweepLarge` does not read `L.words`. -/
theorem sweepLarge_words (s : Solver) (dst src : Ref) (newSize : Nat) (L : SweepLits) (st : SweepState)
    (w : U32Vec) : s.sweepLarge dst src newSize { L with words := w } st = s.sweepLarge dst src newSize L st := by
  unfold sweepLarge; rfl

theorem sweepBinary_shape (s : Solver) (dst src : Ref) (L : SweepLits) :
    ∃ sc : Solver, stripS sc = stripS s ∧ sc.arena = s.arena ∧ sc.asg = s.asg ∧ sc.vars = s.vars ∧
      sc.watches = (s.watchBinary L.mfirst L.msecond).watches ∧ sc.outOfResources = s.outOfResources ∧
      ((s.arena.reason dst = false ∧ s.sweepBinary dst src L = sc) ∨
       (s.arena.reason dst = true ∧
         s.sweepBinary dst src L = { sc with asg := moveAsg sc L.forced L.other true })) := by
  unfold sweepBinary
  obtain ⟨s1, h1, e1⟩ : ∃ s1 : Solver, (stripS s1 = stripS s ∧ s1.arena = s.arena ∧ s1.asg = s.asg ∧
      s1.watches = s.watches ∧ s1.vars = s.vars ∧ s1.outOfResources = s.outOfResources) ∧
      (if (INC! s clauses_binary).arena.redundant dst then DEC! (INC! s clauses_binary) clauses_redundant
        else DEC! (INC! s clauses_binary) clauses_irredundant) = s1 :=
    ⟨_, by split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  dsimp only
  rw [e1]
  obtain ⟨f1, f2, f3, f4⟩ := watchBinary_fields s1 L.mfirst L.msecond
  refine ⟨s1.watchBinary L.mfirst L.msecond, (stripS_watchBinary _ _ _).trans h1.1, f1.trans h1.2.1,
    f2.trans h1.2.2.1, f3.trans h1.2.2.2.2.1, watchBinary_watches h1.2.2.2.1 _ _, f4.trans h1.2.2.2.2.2, ?_⟩
  have hra : (s1.watchBinary L.mfirst L.msecond).arena.reason dst = s.arena.reason dst := by rw [f1, h1.2.1]
  by_cases hr : s.arena.reason dst = true
  · rw [ite_eq_left (hra.trans hr)]
    refine Or.inr ⟨hr, ?_⟩
    unfold moveAsg setABit; simp only [ite_true]
  · rw [ite_eq_right (by rw [hra]; exact hr)]; exact Or.inl ⟨by simpa using hr, rfl⟩

/-- The header writes of `sweepLarge`. -/
def largeArena (a : Arena) (dst : Ref) (newSize : Nat) : Arena :=
  ((a.setSize dst (UInt32.ofNat newSize)).setShrunken dst false).setSearched dst 2

theorem sweepLarge_shape (s : Solver) (dst src : Ref) (newSize : Nat) (L : SweepLits) (st : SweepState) :
    (s.sweepLarge dst src newSize L st).2.dst = (s.sweepLarge dst src newSize L st).1.arena.nextClause dst ∧
      (((largeArena s.arena dst newSize).reason dst = false ∧
        (s.sweepLarge dst src newSize L st).1 = { s with arena := largeArena s.arena dst newSize }) ∨
       ((largeArena s.arena dst newSize).reason dst = true ∧
        (s.sweepLarge dst src newSize L st).1 = { s with arena := (largeArena s.arena dst newSize).setReason dst false, asg := if s.reasonIdx (IDX L.forced) != dst then moveAsg s L.forced dst false else s.asg })) := by
  unfold sweepLarge
  dsimp only
  refine And.intro ?_ ?_
  · split <;> rfl
  · unfold largeArena
    generalize ((s.arena.setSize dst (UInt32.ofNat newSize)).setShrunken dst false).setSearched dst 2 = A1
    by_cases hr : A1.reason dst = true
    · rw [ite_eq_left hr]
      refine Or.inr ⟨hr, ?_⟩
      unfold updateLargeReason moveAsg
      have hri : ({ s with arena := A1 } : Solver).reasonIdx (IDX L.forced) = s.reasonIdx (IDX L.forced) := rfl
      dsimp only
      rw [hri]
      split <;> rfl
    · rw [ite_eq_right hr]
      exact Or.inl ⟨by simpa using hr, rfl⟩

theorem largeArena_reads (a : Arena) (dst : Ref) (ns : Nat) (h : 4 * dst.toNat + 2 < a.words.size) :
    (largeArena a dst ns).words.size = a.words.size ∧
    (∀ j, j ≠ 4 * dst.toNat → j ≠ 4 * dst.toNat + 1 → j ≠ 4 * dst.toNat + 2 →
      (largeArena a dst ns).words.get! j = a.words.get! j) ∧
    (largeArena a dst ns).word0 dst = a.word0 dst &&& ~~~ClauseHeader.shrunkenBit ∧
    (largeArena a dst ns).size dst = UInt32.ofNat ns ∧ (largeArena a dst ns).searched dst = 2 := by
  simp only [largeArena, Arena.setSearched, Arena.setShrunken, Arena.setFlag, Arena.setWord0, Arena.setSize,
    Arena.word0, Arena.size, Arena.searched, Arena.base, Bool.false_eq_true, ite_false]
  refine ⟨by simp, fun j h1 h2 h3 => ?_, ?_, ?_, ?_⟩
  · rw [U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_ne _ _ _ _ (by omega),
      U32Vec.get!_set!_ne _ _ _ _ (by omega)]
  · rw [U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_self _ _ _ (by simp; omega),
      U32Vec.get!_set!_ne _ _ _ _ (by omega)]
  · rw [U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_ne _ _ _ _ (by omega),
      U32Vec.get!_set!_self _ _ _ (by omega)]
  · rw [U32Vec.get!_set!_self _ _ _ (by simp; omega)]

theorem setReason_reads (a : Arena) (dst : Ref) (h : 4 * dst.toNat < a.words.size) :
    (a.setReason dst false).words.size = a.words.size ∧
    (∀ j, j ≠ 4 * dst.toNat → (a.setReason dst false).words.get! j = a.words.get! j) ∧
    (a.setReason dst false).word0 dst = a.word0 dst &&& ~~~ClauseHeader.reasonBit := by
  simp only [Arena.setReason, Arena.setFlag, Arena.setWord0, Arena.word0, Arena.base, Bool.false_eq_true, ite_false]
  refine ⟨by simp, fun j h1 => U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_self _ _ _ h⟩

theorem clear_reason_bit (x : UInt32) :
    ((x &&& ~~~ClauseHeader.reasonBit) &&& ClauseHeader.reasonBit != 0) = false := by
  simp only [ClauseHeader.reasonBit]
  have : (x &&& ~~~((1 : UInt32) <<< 21)) &&& ((1 : UInt32) <<< 21) = 0 := by bv_k
  rw [this]; rfl

theorem setReason_false_reason (a : Arena) (dst : Ref) (h : 4 * dst.toNat < a.words.size) :
    (a.setReason dst false).reason dst = false := by
  unfold Arena.reason Arena.flag; rw [(setReason_reads a dst h).2.2]; exact clear_reason_bit _

theorem fr_of_upd (st : SweepState) (b : Bool) (dst nd r : Ref)
    (h : ({ (if b then
      { st with firstReducible := if st.firstReducible.isNone then some dst else st.firstReducible,
                firstRedundant := if st.firstRedundant.isNone then some dst else st.firstRedundant }
      else { st with lastIrredundant := some dst }) with dst := nd } : SweepState).firstRedundant = some r) :
    st.firstRedundant = some r ∨ r = dst := by
  cases b
  · exact Or.inl h
  · simp only [ite_true] at h
    cases hf : st.firstRedundant with
    | none => rw [hf] at h; simp at h; exact Or.inr h.symm
    | some x => rw [hf] at h; simp at h; exact Or.inl (by rw [h])

theorem sweepLarge_fr (s : Solver) (dst src : Ref) (newSize : Nat) (L : SweepLits) (st : SweepState) :
    ∀ r, (s.sweepLarge dst src newSize L st).2.firstRedundant = some r → st.firstRedundant = some r ∨ r = dst := by
  intro r h
  unfold sweepLarge at h
  exact fr_of_upd _ _ _ _ _ h

theorem flags_clear_shrunken (w : UInt32) :
    ((w &&& ~~~ClauseHeader.shrunkenBit) &&& ClauseHeader.redundantBit != 0) = (w &&& ClauseHeader.redundantBit != 0) ∧
    ((w &&& ~~~ClauseHeader.shrunkenBit) &&& ClauseHeader.garbageBit != 0) = (w &&& ClauseHeader.garbageBit != 0) ∧
    ((w &&& ~~~ClauseHeader.shrunkenBit) &&& ClauseHeader.shrunkenBit != 0) = false ∧
    ((w &&& ~~~ClauseHeader.shrunkenBit) &&& ClauseHeader.reasonBit != 0) = (w &&& ClauseHeader.reasonBit != 0) ∧
    (((w &&& ~~~ClauseHeader.shrunkenBit) &&& ~~~ClauseHeader.reasonBit) &&& ClauseHeader.redundantBit != 0) =
      (w &&& ClauseHeader.redundantBit != 0) ∧
    (((w &&& ~~~ClauseHeader.shrunkenBit) &&& ~~~ClauseHeader.reasonBit) &&& ClauseHeader.garbageBit != 0) =
      (w &&& ClauseHeader.garbageBit != 0) ∧
    (((w &&& ~~~ClauseHeader.shrunkenBit) &&& ~~~ClauseHeader.reasonBit) &&& ClauseHeader.shrunkenBit != 0) = false := by
  simp only [ClauseHeader.shrunkenBit, ClauseHeader.redundantBit, ClauseHeader.garbageBit, ClauseHeader.reasonBit]
  have k : ∀ (x y : UInt32), (x = 0 ↔ y = 0) → (x != 0) = (y != 0) := by
    intro x y h; cases h1 : (x != 0) <;> cases h2 : (y != 0) <;> simp_all
  refine ⟨k _ _ (by constructor <;> intro h <;> bv_k), k _ _ (by constructor <;> intro h <;> bv_k), ?_,
    k _ _ (by constructor <;> intro h <;> bv_k), k _ _ (by constructor <;> intro h <;> bv_k),
    k _ _ (by constructor <;> intro h <;> bv_k), ?_⟩
  · have : (w &&& ~~~((1 : UInt32) <<< 23)) &&& ((1 : UInt32) <<< 23) = 0 := by bv_k
    rw [this]; rfl
  · have : ((w &&& ~~~((1 : UInt32) <<< 23)) &&& ~~~((1 : UInt32) <<< 21)) &&& ((1 : UInt32) <<< 23) = 0 := by
      bv_k
    rw [this]; rfl

theorem asg_frame_trans {t s w : Asg} (h1 : t = { s with aReason := t.aReason, aBits := t.aBits })
    (h2 : s = { w with aReason := s.aReason, aBits := s.aBits }) :
    t = { w with aReason := t.aReason, aBits := t.aBits } := by
  rw [h1] at *; rw [h2]

theorem moveAsg_frame (s : Solver) (f : Lit) (y : UInt32) (b : Bool) :
    moveAsg s f y b = { s.asg with aReason := (moveAsg s f y b).aReason, aBits := (moveAsg s f y b).aBits } := by
  unfold moveAsg; split <;> rfl

theorem moveAsg_abit {s t : Solver} {f : Lit} {y : UInt32} {binary : Bool} (h : t.asg = moveAsg s f y binary)
    (_hfb : (IDX f).toNat < s.asg.aBits.size) (i : UInt32) (b : UInt8) (hb : AnaBit b) : t.abit i b = s.abit i b := by
  unfold abit abits
  rw [h]; unfold moveAsg
  cases binary
  · rfl
  · simp only [ite_true]
    rw [ByteArray.get!_set!]
    split
    · rename_i hc
      rw [abit_or_binary (s.abits (IDX f)) b hb]
      unfold abits; rw [hc.1]
    · rfl

/-- A false literal of a filtered clause is above the root level. -/
theorem lvl_pos_of_filt {w : Solver} {o : Ref} {x : Lit} (hx : x ∈ filt w o) (hf : w.IsFalse x) : 0 < w.lvl x := by
  have h2 := (List.mem_filter.mp hx).2
  unfold rootF at h2
  rw [show vFalse (w.value x) = true from (isFalse_iff_vFalse w x).mp hf] at h2
  simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h2
  unfold lvl; unfold level' at h2
  exact Nat.pos_of_ne_zero (fun e => h2 (UInt32.toNat_inj.mp (by rw [e]; rfl)))

theorem lvl_pos_of_kept {w : Solver} {x : Lit} (hT : w.rootT x = false) (hv : vTrue (w.value x) = true) :
    0 < w.lvl x := by
  unfold rootT at hT; rw [hv] at hT
  simp only [Bool.true_and, beq_eq_false_iff_ne, ne_eq] at hT
  unfold lvl; unfold level' at hT
  apply Nat.pos_of_ne_zero; intro e; apply hT; exact UInt32.toNat_inj.mp (by simpa using e)

theorem isTrue_of_vTrue {w : Solver} {x : Lit} (h : vTrue (w.value x) = true) : w.IsTrue x :=
  (isTrue_iff_vTrue w x).mpr h

theorem isFalse_of_vFalse {w : Solver} {x : Lit} (h : vFalse (w.value x) = true) : w.IsFalse x :=
  (isFalse_iff_vFalse w x).mpr h

theorem filt_sub {w : Solver} {o : Ref} {x : Lit} (h : x ∈ filt w o) : x ∈ w.clauseL o := by
  unfold filt at h; exact (List.mem_filter.mp h).1

/-- Literals above the root level are kept. -/
theorem mem_filt_of_lvl {w : Solver} {o : Ref} {x : Lit} (hx : x ∈ w.clauseL o) (hl : 0 < w.lvl x) :
    x ∈ filt w o := by
  unfold filt
  refine List.mem_filter.mpr ⟨hx, ?_⟩
  have : w.level' x ≠ 0 := fun e => by unfold lvl at hl; unfold level' at e; rw [e] at hl; simp at hl
  unfold rootF; simp [this]

theorem filt_valid {w : Solver} {start : Ref} {Q : List Ref} (hp : SwPre w start Q) {o : Ref} (ho : o ∈ Q)
    (hg : w.arena.garbage o = false) {x : Lit} (h : x ∈ filt w o) : w.ValidLit x :=
  (hp.live o ho hg).1 x (filt_sub h)

theorem filter_eq_single {α : Type} [DecidableEq α] {l : List α} {p : α → Bool} {a : α} (hn : l.Nodup)
    (ha : a ∈ l) (hpa : p a = true) (ho : ∀ x ∈ l, x ≠ a → p x = false) : l.filter p = [a] := by
  have hn' : (l.filter p).Nodup := hn.filter p
  have hall : ∀ x ∈ l.filter p, x = a := by
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    apply Classical.byContradiction; intro e; rw [ho x h1 e] at h2; simp at h2
  have hmem : a ∈ l.filter p := List.mem_filter.mpr ⟨ha, hpa⟩
  generalize l.filter p = F at *
  match F, hn', hall, hmem with
  | [], _, _, hm => simp at hm
  | [b], _, hall, _ => rw [hall b (by simp)]
  | b :: c :: t, hn', hall, _ =>
    have e1 := hall b (by simp)
    have e2 := hall c (by simp)
    exact absurd (by rw [e1, e2]; simp) (List.nodup_cons.mp hn').1

theorem getLastD_mem_of_ne_nil {α : Type} {l : List α} (d : α) (h : l ≠ []) : l.getLastD d ∈ l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  exact List.getLast_mem h

/-- A marked clause (`SwPre.rbr`) is the reason of the literal `forced` found by the literal loop. -/
theorem marked_forced {w : Solver} {start : Ref} {Q : List Ref} (hp : SwPre w start Q) {src : Ref} (hsrc : src ∈ Q)
    (hg : w.arena.garbage src = false) (hr : w.arena.reason src = true) {L : SweepLits}
    (hc : LitCnt w (filt w src) L) :
    w.IsTrue L.forced ∧ 0 < w.lvl L.forced ∧ w.binOf L.forced = false ∧ w.reasonOf L.forced = src ∧
      L.forced ∈ filt w src ∧ ∀ x ∈ w.clauseL src, x ≠ L.forced → w.IsFalse x := by
  obtain ⟨f, hft, hfl, hfb, hfr⟩ := hp.rbr src hsrc hg hr
  have hsd : src ≠ DECISION_REASON := by
    intro e
    have h1 := (hp.lq.mem_bounds src hsrc).2.1
    have h2 := hp.lay.bound
    have h3 := wardsOfClause_pos (w.arena.ext src)
    have h4 : src.toNat = 4294967295 := by rw [e]; rfl
    omega
  rcases hp.reasons f hft hfl with ⟨_, hd⟩ | ⟨hb1, _⟩ | ⟨_, _, hf2, hante, _⟩
  · exact absurd (hfr.symm.trans hd) hsd
  · rw [hfb] at hb1; simp at hb1
  · rw [hfr] at hf2 hante
    have hfc : f ∈ w.clauseL src := List.mem_of_mem_take hf2
    have hfK : f ∈ filt w src := mem_filt_of_lvl hfc hfl
    have hfa : ∀ x ∈ w.clauseL src, x ≠ f → w.IsFalse x := fun x hx hne => (hante x hx hne).1
    have hnd : (filt w src).Nodup := by unfold filt; exact (hp.live src hsrc hg).2.filter _
    have hT : (filt w src).filter (fun y => vTrue (w.value y)) = [f] := by
      refine filter_eq_single hnd hfK ((isTrue_iff_vTrue w f).mp hft) (fun x hx hne => ?_)
      have hxf := (isFalse_iff_vFalse w x).mp (hfa x (filt_sub hx) hne)
      simp only [vFalse, beq_iff_eq] at hxf; unfold value; simp [vTrue, hxf]
    have hLf : L.forced = f := hc.2.1 f hT
    rw [hLf]; exact ⟨hft, hfl, hfb, hfr, hfK, hfa⟩

/-- In a marked clause that became binary, `other` is the kept false literal. -/
theorem marked_other {w : Solver} {start : Ref} {Q : List Ref} (hp : SwPre w start Q) {src : Ref} (hsrc : src ∈ Q)
    (hg : w.arena.garbage src = false) {L : SweepLits} (hc : LitCnt w (filt w src) L) {x : Lit}
    (hx : x ∈ filt w src) (hxf : w.IsFalse x) : L.other ≠ INVALID_LIT := by
  have hne : (filt w src).filter (fun y => vFalse (w.value y)) ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, (isFalse_iff_vFalse w x).mp hxf⟩)
  rw [hc.2.2]
  have hm := List.mem_filter.mp (getLastD_mem_of_ne_nil INVALID_LIT hne)
  exact validLit_ne_invalid hp.varsBound (filt_valid hp hsrc hg hm.1)

theorem stripS_arena (t : Solver) (A : Arena) : stripS { t with arena := A } = stripS t := rfl
theorem stripS_arena_asg (t : Solver) (A : Arena) (a : Asg) : stripS { t with arena := A, asg := a } = stripS t := rfl

theorem swk_of_large {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s S : Solver} {st st' : SweepState}
    {src src' : Ref} {rest rest' D D' N : List Ref} (hKs : SwK w start s st N) (hI : SwI w start Q m s st src rest D N)
    (hI' : SwI w start Q m S st' src' rest' D' (N ++ [st.dst]))
    (hst' : st' = { (if S.arena.redundant st.dst then
      { st with firstReducible := if st.firstReducible.isNone then some st.dst else st.firstReducible,
                firstRedundant := if st.firstRedundant.isNone then some st.dst else st.firstRedundant }
      else { st with lastIrredundant := some st.dst }) with dst := S.arena.nextClause st.dst })
    (hlo : EqOn S.arena s.arena 0 (4 * st.dst.toNat)) : SwK w start S st' (N ++ [st.dst]) := by
  have hb := (hI'.lnew.mem_bounds st.dst (by simp)).2.1
  have hw := wardsOfClause_pos (S.arena.ext st.dst)
  have hlt : st.dst.toNat < (S.arena.nextClause st.dst).toNat := by
    have e : st'.dst = S.arena.nextClause st.dst := by rw [hst']
    rw [← e]; omega
  subst hst'
  exact hKs.large hI.lnew hI.dst1 hlo hlt

/-- One step of the clause loop of the sweep. -/
theorem sweepClause_spec {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} {s : Solver} {st : SweepState} {src : Ref}
    {rest D N : List Ref} (hp : SwPre w start Q) (hm : MapOK w Q m) (hI : SwI w start Q m s st src (src :: rest) D N)
    (hKs : SwK w start s st N) :
    (s.sweepClause m start st src).1.outOfResources = true ∨
    ∃ N', (N' = N ∨ N' = N ++ [st.dst]) ∧
      SwI w start Q m (s.sweepClause m start st src).1 (s.sweepClause m start st src).2 (w.arena.nextClause src)
      rest (D ++ [src]) N' ∧ SwK w start (s.sweepClause m start st src).1 (s.sweepClause m start st src).2 N' := by
  obtain ⟨hlt, hsh, hnext, hrest, e0, e2, en⟩ := hI.head
  unfold sweepClause
  by_cases hg : s.arena.garbage src = true
  · rw [ite_eq_left hg]
    exact Or.inr ⟨N, Or.inl rfl, sweep_garbage hp hI hg, hKs.drop hI.lnew hI.dst2 (fun _ _ _ => rfl)⟩
  rw [ite_eq_right hg]
  dsimp only
  have hgA : w.arena.garbage src = false := by
    unfold garbage at *; rw [← flag_eq_of_word0 e0]; simpa using hg
  have ph := sweep_lits_phase hp hm hI hgA
  rw [sweepLits_arena]
  generalize sweepLits s m (litPos src 0) (s.arena.size src).toNat
    { words := (s.arena.copyWord0 st.dst src).words, qpos := litPos st.dst 0 } 0 = r at ph ⊢
  obtain ⟨sat, L⟩ := r
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := ph
  dsimp only at p1 p2 p3 p4 p5 p6 p7 p8 ⊢
  simp only [sweepBinary_words, sweepLarge_words]
  have hd1 := hI.dst1
  have hd2 := hI.dst2
  have hwsz := hI.wsize
  have hm4 := hp.lay.mult4
  have hle := LayoutTo.le hrest
  have hwp := wardsOfClause_pos (w.arena.ext src)
  -- the arena after the literal phase
  have hlo : EqOn ({ words := L.words } : Arena) s.arena 0 (4 * st.dst.toNat) := by
    intro j _ hj; exact p5 j (by omega) (Or.inl (by unfold litPos base; omega))
  have hhi : EqOn ({ words := L.words } : Arena) s.arena (4 * (w.arena.nextClause src).toNat) s.arena.words.size := by
    intro j hj _; exact p5 j (by omega) (Or.inr (by omega))
  have hsz : L.words.size = s.arena.words.size := by rw [p1, hwsz]
  cases sat with
  | false =>
    have hc : ((!false) = true) = True := by simp
    simp only [hc, ite_true]
    right
    refine ⟨N, Or.inl rfl, sweep_sat_inv hp hI hgA (p7 rfl) ?_ ?_ ?_ ?_ ?_ ?_,
      hKs.drop hI.lnew hI.dst2 (by split <;> exact hlo)⟩
    · split <;> exact hsz
    · split <;> exact hlo
    · split <;> exact hhi
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
  | true =>
    have hc : ((!true) = true) = False := by simp
    simp only [hc, ite_false]
    obtain ⟨q1, q2, q3, q4⟩ := p8 rfl
    have hns : L.qpos - litPos st.dst 0 = (filt w src).length := by rw [q2]; omega
    rw [hns]
    have hsrcQ : src ∈ Q := by rw [hI.qsplit]; simp
    have hrbit : ({ s with arena := { words := L.words } } : Solver).arena.reason st.dst = w.arena.reason src := by
      show Arena.flag ⟨L.words⟩ st.dst _ = _
      unfold Arena.flag Arena.word0 Arena.base; rw [p6]; rfl
    have hnoR : w.arena.reason src = false → NoReason w start src := by
      intro hr l ht hl hb hd hs e
      have := hp.rb l ht hl hb hd hs; rw [e, hr] at this; simp at this
    by_cases h2 : (filt w src).length = 2
    · rw [ite_eq_left (by simp [h2])]
      obtain ⟨x, y, hK⟩ : ∃ x y, filt w src = [x, y] := by
        match hf : filt w src, h2 with
        | [x, y], _ => exact ⟨x, y, rfl⟩
      have hxv := hm src hsrcQ hgA x (filt_sub (by rw [hK]; simp))
      have hyv := hm src hsrcQ hgA y (filt_sub (by rw [hK]; simp))
      obtain ⟨a0, a1, a2, a3, a4, a5⟩ := q4
      rw [hK] at a1 a2 a3 a4
      have hmf : L.mfirst = m x := by rw [a1]; rfl
      have hms : L.msecond = m y := by rw [a2]; rfl
      obtain ⟨sc, c1, c2, c3, c4, c5, c6, c7⟩ := sweepBinary_shape ({ s with arena := { words := L.words } } : Solver) st.dst src L
      rw [hmf, hms] at c5
      have hwat : sc.watches = (s.watchBinary (m x) (m y)).watches := c5.trans (watchBinary_watches rfl (m x) (m y))
      have hfr : stripS sc = stripS s := c1.trans rfl
      have hasc : sc.asg = s.asg := c3
      rcases c7 with ⟨hr, e⟩ | ⟨hr, e⟩
      · rw [e]; right
        refine ⟨N, Or.inl rfl, sweep_bin_inv hp hI hgA hK hxv hyv (by rw [c2]; exact hsz) (by rw [c2]; exact hlo)
          (by rw [c2]; exact hhi) hwat (by rw [hasc]; exact hI.asg) (by rw [hasc]; exact ⟨rfl, rfl⟩)
          (fun i b _ => by unfold abit abits; rw [hasc]) (Or.inl ⟨fun l => ?_, hnoR (by rw [← hrbit]; exact hr)⟩) hfr,
          hKs.drop hI.lnew hI.dst2 (by rw [c2]; exact hlo)⟩
        simp [reasonOf, reasonIdx, binOf, isBinaryReason, abit, abits, hasc]
      · rw [e]; right
        have hscR : ∀ l, sc.reasonOf l = s.reasonOf l ∧ sc.binOf l = s.binOf l := by
          intro l; simp [reasonOf, reasonIdx, binOf, isBinaryReason, abit, abits, hasc]
        -- the marked clause is the reason of `forced` (`SwPre.rbr`), which has not moved yet
        obtain ⟨hft, hfl, hfb0, hfr0, hfK0, hfa⟩ := marked_forced hp hsrcQ hgA (by rw [← hrbit]; exact hr) a5
        have hpd := hI.pend L.forced hft hfl hfb0 (by rw [hfr0]; simp)
        have hgr : sc.reasonIdx (IDX L.forced) = src := by
          show sc.reasonOf L.forced = src; rw [(hscR _).1, hpd.1, hfr0]
        have hfb : sc.isBinaryReason (IDX L.forced) = false := by
          show sc.binOf L.forced = false; rw [(hscR _).2, hpd.2]
        have hfK : L.forced ∈ [x, y] := by rw [← hK]; exact hfK0
        have hxy : x ≠ y := by
          have hnd : (filt w src).Nodup := by unfold filt; exact (hp.live src hsrcQ hgA).2.filter _
          rw [hK] at hnd; intro e; rw [e] at hnd; simp at hnd
        obtain ⟨z, hzK, hzne⟩ : ∃ z ∈ filt w src, z ≠ L.forced := by
          have hfK' := hfK
          rw [hK]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hfK'
          rcases hfK' with h | h
          · exact ⟨y, by simp, by rw [h]; exact Ne.symm hxy⟩
          · exact ⟨x, by simp, by rw [h]; exact hxy⟩
        have hoth : L.other ≠ INVALID_LIT := marked_other hp hsrcQ hgA a5 hzK (hfa z (filt_sub hzK) hzne)
        obtain ⟨hoK, hoF⟩ := a4 hoth
        have hfv' : (IDX L.forced).toNat < w.vars.toNat := filt_valid hp hsrcQ hgA hfK0
        have hbR : (IDX L.forced).toNat < sc.asg.aReason.size := by rw [hasc, hI.rsz.1]; have := hp.rsize.1; omega
        have hbB : (IDX L.forced).toNat < sc.asg.aBits.size := by rw [hasc, hI.rsz.2]; have := hp.rsize.2; omega
        have hmr := moveAsg_reads (s := sc) (t := { sc with asg := moveAsg sc L.forced L.other true })
          (f := L.forced) (y := L.other) (binary := true) rfl hbR hbB
        have hof : w.IsFalse L.other := isFalse_of_vFalse hoF
        have hfo : L.forced ≠ L.other := by
          intro e; rw [e] at hft; exact (hp.core.valCons _).2 ⟨hft, hof⟩
        have hwat' : ({ sc with asg := moveAsg sc L.forced L.other true } : Solver).watches =
          (s.watchBinary (m x) (m y)).watches := hwat
        have hBW : ∀ a b, (a = x ∧ b = y) ∨ (a = y ∧ b = x) →
            ({ sc with asg := moveAsg sc L.forced L.other true } : Solver).BinWatched (m a) (m b) := by
          obtain ⟨bx1, bx2⟩ := hxv
          obtain ⟨by1, by2⟩ := hyv
          obtain ⟨_, wb2, _⟩ := watchBinary_entries s (m x) (m y) (by rw [hI.wsz]; omega) (by rw [hI.wsz]; omega)
            bx2 by2 hI.words
          intro a b hab
          unfold BinWatched entries watchesOf; rw [hwat']
          have := wb2 (m a); unfold entries watchesOf at this; rw [this]
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        refine ⟨N, Or.inl rfl, sweep_bin_inv hp hI hgA hK hxv hyv (by rw [c2]; exact hsz) (by rw [c2]; exact hlo)
          (by rw [c2]; exact hhi) hwat ?_ ?_ ?_ (Or.inr ⟨L.forced, hft, hfl, by rw [← (hscR _).1]; exact hgr,
            by rw [← (hscR _).2]; exact hfb, fun l hl hne => ?_, Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩⟩) hfr,
          hKs.drop hI.lnew hI.dst2 (by rw [c2]; exact hlo)⟩
        · show moveAsg sc L.forced L.other true = _
          exact asg_frame_trans (moveAsg_frame sc L.forced L.other true) (by rw [hasc]; exact hI.asg)
        · rw [(hmr L.forced).2.2.2.1, (hmr L.forced).2.2.2.2, hasc]; exact ⟨rfl, rfl⟩
        · intro i b hb
          rw [moveAsg_abit (s := sc) (t := { sc with asg := moveAsg sc L.forced L.other true })
            (f := L.forced) (y := L.other) (binary := true) rfl hbB i b hb]
          unfold abit abits; rw [hasc]
        · have hidx := idx_ne_of_true hp.core hl hft hne
          rw [(hmr l).1, (hmr l).2.1, ite_eq_right hidx, ite_eq_right hidx]; exact hscR l
        · rw [(hmr _).2.1, ite_eq_left rfl]; rfl
        · rw [(hmr _).1, ite_eq_left rfl]
          apply hBW
          simp at hfK hoK
          rcases hfK with h1 | h1 <;> rcases hoK with h2 | h2
          · exact absurd (h1.trans h2.symm) hfo
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact absurd (h1.trans h2.symm) hfo
        · rw [(hmr _).1, ite_eq_left rfl]; rw [hK]; exact hoK
        · rw [(hmr _).1, ite_eq_left rfl]; exact Ne.symm hfo
        · -- the tight literal of the old reason is kept, so it is `L.other`
          rw [(hmr _).1, ite_eq_left rfl]
          obtain ⟨k1, k2, _⟩ := forced_reason hp hI hft hfl (by rw [← (hscR _).1]; exact hgr)
            (by rw [← (hscR _).2]; exact hfb)
          rcases hp.reasons _ hft hfl with ⟨_, hd⟩ | ⟨hb1, _⟩ | ⟨_, _, _, _, z, hz, hzne, hzl⟩
          · rw [k1] at hd; exact absurd hd (src_ne_decision hp hI)
          · rw [k2] at hb1; simp at hb1
          · rw [k1] at hz
            have hzK : z ∈ [x, y] := by
              rw [← hK]; exact mem_filt_of_lvl hz (by rw [hzl]; exact hfl)
            have hzo : z = L.other := by
              simp at hfK hoK hzK
              rcases hfK with h1 | h1 <;> rcases hoK with h2 | h2 <;> rcases hzK with h3 | h3
              all_goals first
                | exact h3.trans h2.symm
                | exact absurd (h3.trans h1.symm) hzne
                | exact absurd (h1.trans h2.symm) hfo
            rw [← hzo]; exact hzl
    · rw [ite_eq_right (by simp [h2])]
      have hvars : s.vars = w.vars := by have := congrArg Solver.vars hI.frame; exact this
      obtain ⟨a0, a1, a2, a3, a4, a5⟩ := q4
      have hdq : 4 * st.dst.toNat + 2 < L.words.size := by
        have := wardsOfClause_pos (w.arena.ext src); rw [p1]; omega
      have hshape := sweepLarge_shape ({ s with arena := { words := L.words } } : Solver) st.dst src
        (filt w src).length L st
      have hfrL := sweepLarge_fr ({ s with arena := { words := L.words } } : Solver) st.dst src
        (filt w src).length L st
      have hEqS := sweepLarge_eqS ({ s with arena := { words := L.words } } : Solver) st.dst src
        (filt w src).length L st
      generalize (({ s with arena := { words := L.words } } : Solver).sweepLarge st.dst src (filt w src).length L st)
        = R at hshape hfrL hEqS ⊢
      obtain ⟨R1, st'⟩ := R
      obtain ⟨S0, hS0⟩ := hEqS
      simp only [Prod.mk.injEq] at hS0
      obtain ⟨hS0a, hS0b⟩ := hS0
      subst hS0a
      dsimp only at hshape ⊢
      obtain ⟨hst, hcases⟩ := hshape
      -- a clause that is not satisfied keeps both watches
      have h3 : 3 ≤ (filt w src).length := by
        rcases hp.two src hsrcQ hgA with ⟨x, hx, hxt⟩ | h2'
        · have := q1 x hx; rw [this] at hxt; simp at hxt
        · omega
      obtain ⟨l1, l2, l3, l4, l5⟩ := largeArena_reads ⟨L.words⟩ st.dst (filt w src).length hdq
      have hKlt : (filt w src).length < 2 ^ 32 := by
        have : (filt w src).length ≤ (w.arena.size src).toNat := by
          unfold filt clauseL; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
        have := (w.arena.size src).toNat_lt; omega
      have hsz' : ((largeArena ⟨L.words⟩ st.dst (filt w src).length).size st.dst).toNat = (filt w src).length := by
        rw [l4, UInt32.toNat_ofNat_of_lt' hKlt]
      have hw0 : (largeArena ⟨L.words⟩ st.dst (filt w src).length).word0 st.dst =
          w.arena.word0 src &&& ~~~ClauseHeader.shrunkenBit := by
        rw [l3]; show L.words.get! (4 * st.dst.toNat) &&& _ = _; rw [p6]
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := flags_clear_shrunken (w.arena.word0 src)
      have hlitL : ∀ k, k < (filt w src).length →
          (largeArena ⟨L.words⟩ st.dst (filt w src).length).lit st.dst k = ((filt w src).map m).getD k 0 := by
        intro k hk
        unfold Arena.lit Arena.litPos Arena.base
        rw [l2 _ (by omega) (by omega) (by omega)]
        have := q3 k hk; unfold litPos base at this; exact this
      have hLlo : EqOn (largeArena ⟨L.words⟩ st.dst (filt w src).length) s.arena 0 (4 * st.dst.toNat) := by
        intro j h1 h2; rw [l2 j (by omega) (by omega) (by omega)]; exact hlo j h1 h2
      have hLhi : EqOn (largeArena ⟨L.words⟩ st.dst (filt w src).length) s.arena
          (4 * (w.arena.nextClause src).toNat) s.arena.words.size := by
        intro j h1 h2; rw [l2 j (by omega) (by omega) (by omega)]; exact hhi j h1 h2
      have hrr : (largeArena ⟨L.words⟩ st.dst (filt w src).length).reason st.dst = w.arena.reason src := by
        unfold Arena.reason Arena.flag; rw [hw0, f4]
      rcases hcases with ⟨hr, e⟩ | ⟨hr, e⟩
      · -- not a reason
        right
        have ka : R1.arena = largeArena ⟨L.words⟩ st.dst (filt w src).length := by rw [e]
        have kasg : R1.asg = s.asg := by rw [e]
        have kw : R1.watches = s.watches := by rw [e]
        have kfr : stripS R1 = stripS s := by rw [e, stripS_arena, stripS_arena]
        have hI' : SwI w start Q m R1 st' (w.arena.nextClause src) rest (D ++ [src]) (N ++ [st.dst]) := by
          refine sweep_large_inv hp hI hgA h3 (by rw [ka, l1]; exact hsz) (by rw [ka]; exact hLlo)
            (by rw [ka]; exact hLhi) ?_ ?_ ?_ (by rw [ka]; exact hsz') (by rw [ka]; exact l5)
            (by rw [ka]; exact hlitL) hst kw (by rw [kasg]; exact hI.asg) (by rw [kasg]; exact ⟨rfl, rfl⟩)
            (fun _ _ _ => by unfold abit abits; rw [kasg])
            (Or.inl ⟨fun _ => by simp [reasonOf, reasonIdx, binOf, isBinaryReason, abit, abits, kasg],
              hnoR (by rw [← hrr]; exact hr)⟩) kfr (by rw [ka]; simpa using hr) hfrL
          · rw [ka]; unfold Arena.redundant Arena.flag; rw [hw0, f1]
          · rw [ka]; unfold Arena.garbage Arena.flag; rw [hw0, f2]; exact hgA
          · rw [ka]; unfold Arena.shrunken Arena.flag; rw [hw0, f3]
        exact ⟨N ++ [st.dst], Or.inr rfl, hI', swk_of_large hKs hI hI' hS0b (by rw [ka]; exact hLlo)⟩
      · -- a reason clause
        right
        -- the marked clause is the reason of `forced` (`SwPre.rbr`), which has not moved yet
        obtain ⟨hft, hfl, hfb0, hfr0, hfK, -⟩ := marked_forced hp hsrcQ hgA (by rw [← hrr]; exact hr) a5
        have hpd := hI.pend L.forced hft hfl hfb0 (by rw [hfr0]; simp)
        have hgr : ({ s with arena := ⟨L.words⟩ } : Solver).reasonIdx (IDX L.forced) = src := by
          show s.reasonOf L.forced = src; rw [hpd.1, hfr0]
        have hfb : ({ s with arena := ⟨L.words⟩ } : Solver).isBinaryReason (IDX L.forced) = false := hpd.2
        have hfv' : (IDX L.forced).toNat < w.vars.toNat := filt_valid hp hsrcQ hgA hfK
        have hbR : (IDX L.forced).toNat < s.asg.aReason.size := by rw [hI.rsz.1]; have := hp.rsize.1; omega
        have hbB : (IDX L.forced).toNat < s.asg.aBits.size := by rw [hI.rsz.2]; have := hp.rsize.2; omega
        have hd4 : 4 * st.dst.toNat < (largeArena ⟨L.words⟩ st.dst (filt w src).length).words.size := by
          rw [l1]; show 4 * st.dst.toNat < L.words.size; omega
        obtain ⟨r1, r2, r3⟩ := setReason_reads (largeArena ⟨L.words⟩ st.dst (filt w src).length) st.dst hd4
        have hA3 : ∀ j, j ≠ 4 * st.dst.toNat → j ≠ 4 * st.dst.toNat + 1 → j ≠ 4 * st.dst.toNat + 2 →
            ((largeArena ⟨L.words⟩ st.dst (filt w src).length).setReason st.dst false).words.get! j = L.words.get! j := by
          intro j h1 h2 h3; rw [r2 j h1, l2 j h1 h2 h3]
        have hw3 : ((largeArena ⟨L.words⟩ st.dst (filt w src).length).setReason st.dst false).word0 st.dst =
            (w.arena.word0 src &&& ~~~ClauseHeader.shrunkenBit) &&& ~~~ClauseHeader.reasonBit := by rw [r3, hw0]
        have ka : R1.arena = (largeArena ⟨L.words⟩ st.dst (filt w src).length).setReason st.dst false := by rw [e]
        have kw : R1.watches = s.watches := by rw [e]
        have kfr : stripS R1 = stripS s := by rw [e, stripS_arena_asg, stripS_arena]
        have hs1R : ∀ l, ({ s with arena := ⟨L.words⟩ } : Solver).reasonOf l = s.reasonOf l ∧
            ({ s with arena := ⟨L.words⟩ } : Solver).binOf l = s.binOf l := fun _ => ⟨rfl, rfl⟩
        -- the assignment after the update
        have key : R1.asg = { w.asg with aReason := R1.asg.aReason, aBits := R1.asg.aBits } ∧
            R1.asg.aReason.size = s.asg.aReason.size ∧ R1.asg.aBits.size = s.asg.aBits.size ∧
            (∀ i b, AnaBit b → R1.abit i b = s.abit i b) ∧
            R1.reasonOf L.forced = st.dst ∧ R1.binOf L.forced = false ∧
            (∀ l, IDX l ≠ IDX L.forced → R1.reasonOf l = s.reasonOf l ∧ R1.binOf l = s.binOf l) := by
          by_cases hif : (({ s with arena := ⟨L.words⟩ } : Solver).reasonIdx (IDX L.forced) != st.dst) = true
          · rw [ite_eq_left hif] at e
            have hR1 : R1.asg = moveAsg ({ s with arena := ⟨L.words⟩ } : Solver) L.forced st.dst false := by rw [e]
            have hmr := moveAsg_reads (f := L.forced) (y := st.dst) (binary := false) hR1 hbR hbB
            refine ⟨?_, (hmr L.forced).2.2.2.1, (hmr L.forced).2.2.2.2, fun i b hb => ?_, ?_, ?_, fun l hl => ?_⟩
            · rw [hR1]; exact asg_frame_trans (moveAsg_frame _ _ _ _) hI.asg
            · exact moveAsg_abit hR1 hbB i b hb
            · rw [(hmr _).1, ite_eq_left rfl]
            · rw [(hmr _).2.1, ite_eq_left rfl]; exact hfb
            · rw [(hmr l).1, (hmr l).2.1, ite_eq_right hl, ite_eq_right hl]; exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hif] at e
            have hR1 : R1.asg = s.asg := by rw [e]
            have hrd : s.reasonIdx (IDX L.forced) = st.dst := by
              have := hif; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this; exact this
            refine ⟨by rw [hR1]; exact hI.asg, by rw [hR1], by rw [hR1], fun i b _ => by unfold abit abits; rw [hR1],
              ?_, ?_, fun l _ => ?_⟩
            · unfold reasonOf reasonIdx at *; rw [hR1]; exact hrd
            · unfold binOf isBinaryReason abit abits at *; rw [hR1]; exact hfb
            · simp [reasonOf, reasonIdx, binOf, isBinaryReason, abit, abits, hR1]
        obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key
        have hlitL3 : ∀ k, k < (filt w src).length →
            ((largeArena ⟨L.words⟩ st.dst (filt w src).length).setReason st.dst false).lit st.dst k =
              ((filt w src).map m).getD k 0 := by
          intro k hk
          unfold Arena.lit Arena.litPos Arena.base
          rw [hA3 _ (by omega) (by omega) (by omega)]
          have := q3 k hk; unfold litPos base at this; exact this
        have hsz3 : ((((largeArena ⟨L.words⟩ st.dst (filt w src).length).setReason st.dst false).size st.dst).toNat) =
            (filt w src).length := by
          unfold Arena.size Arena.base; rw [r2 _ (by omega)]; exact hsz'
        have hsea3 : ((largeArena ⟨L.words⟩ st.dst (filt w src).length).setReason st.dst false).searched st.dst = 2 := by
          unfold Arena.searched Arena.base; rw [r2 _ (by omega)]; exact l5
        have hlL : R1.arena.litsL st.dst = (filt w src).map m := by
          rw [ka]; exact litsL_of_lits (by rw [hsz3, List.length_map]) (fun k hk => hlitL3 k (by simpa using hk))
        have hlo3 : EqOn R1.arena s.arena 0 (4 * st.dst.toNat) := by
          rw [ka]; intro j h1 h2; rw [hA3 j (by omega) (by omega) (by omega)]; exact hlo j h1 h2
        have hI' : SwI w start Q m R1 st' (w.arena.nextClause src) rest (D ++ [src]) (N ++ [st.dst]) := by
          refine sweep_large_inv hp hI hgA h3 (by rw [ka, r1, l1]; exact hsz) hlo3 ?_ ?_ ?_ ?_
            (by rw [ka]; exact hsz3) (by rw [ka]; exact hsea3) (by rw [ka]; exact hlitL3) hst kw k1 ⟨k2, k3⟩ k4
            (Or.inr ⟨L.forced, hft, hfl, hgr, hfb, fun l hl hne => k7 l (idx_ne_of_true hp.core hl hft hne),
              Or.inl ⟨k6, st.dst, by simp, k5, hlL⟩⟩) kfr
              (by rw [ka]; exact setReason_false_reason _ _ hd4) hfrL
          · rw [ka]; intro j h1 h2; rw [hA3 j (by omega) (by omega) (by omega)]; exact hhi j h1 h2
          · rw [ka]; unfold Arena.redundant Arena.flag; rw [hw3, f5]
          · rw [ka]; unfold Arena.garbage Arena.flag; rw [hw3, f6]; exact hgA
          · rw [ka]; unfold Arena.shrunken Arena.flag; rw [hw3, f7]
        exact ⟨N ++ [st.dst], Or.inr rfl, hI', swk_of_large hKs hI hI' hS0b hlo3⟩

/-! ### The clause loop -/

theorem sweepClause_oor (s : Solver) (m : Lit → Lit) (first : Ref) (st : SweepState) (src : Ref) (h : s.outOfResources = true) :
    (s.sweepClause m first st src).1.outOfResources = true := by
  unfold sweepClause
  split
  · exact h
  dsimp only
  rw [sweepLits_arena]
  generalize sweepLits s m (litPos src 0) (s.arena.size src).toNat
    { words := (s.arena.copyWord0 st.dst src).words, qpos := litPos st.dst 0 } 0 = r
  obtain ⟨sat, L⟩ := r
  simp only [sweepBinary_words, sweepLarge_words]
  cases sat
  · have hc : ((!false) = true) = True := by simp
    simp only [hc, ite_true]; split <;> exact h
  · have hc : ((!true) = true) = False := by simp
    simp only [hc, ite_false]
    split
    · obtain ⟨sc, _, _, _, _, _, c6, c7⟩ := sweepBinary_shape ({ s with arena := { words := L.words } } : Solver)
        st.dst src L
      rcases c7 with ⟨_, e⟩ | ⟨_, e⟩
      · rw [e, c6]; exact h
      · rw [e]; exact c6.trans h
    · rcases (sweepLarge_shape ({ s with arena := { words := L.words } } : Solver) st.dst src
        (L.qpos - litPos st.dst 0) L st).2 with ⟨_, e⟩ | ⟨_, e⟩
      · rw [e]; exact h
      · rw [e]; exact h

/-- A property kept by every swept clause holds after the sweep loop. -/
theorem sweepLoop_gen (P : Solver → Prop) (m : Lit → Lit) (first endRef : Ref)
    (hP : ∀ s st src, P s → P (s.sweepClause m first st src).1) :
    ∀ (s : Solver) (st : SweepState) (src : Ref), P s → P (s.sweepLoop m first endRef st src).1 := by
  intro s st src h
  revert h
  fun_induction s.sweepLoop m first endRef st src
  all_goals intro h
  all_goals first
    | exact h
    | exact hP _ _ _ h
    | (rename_i ih; exact ih (hP _ _ _ h))

theorem sweepLoop_oor (m : Lit → Lit) (first endRef : Ref) (s : Solver) (st : SweepState) (src : Ref)
    (h : s.outOfResources = true) : (s.sweepLoop m first endRef st src).1.outOfResources = true :=
  sweepLoop_gen (fun t => t.outOfResources = true) m first endRef (fun t st src h => sweepClause_oor t m first st src h)
    s st src h

theorem sweepLoop_spec {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} (hp : SwPre w start Q)
    (hm : MapOK w Q m) :
    ∀ (rest : List Ref) (s : Solver) (st : SweepState) (src : Ref) (D N : List Ref),
    SwI w start Q m s st src rest D N → SwK w start s st N →
    (s.sweepLoop m start (UInt32.ofNat w.arena.sizeWards) st src).1.outOfResources = true ∨
    ∃ src' N', SwI w start Q m (s.sweepLoop m start (UInt32.ofNat w.arena.sizeWards) st src).1
      (s.sweepLoop m start (UInt32.ofNat w.arena.sizeWards) st src).2 src' [] Q N' ∧
      SwK w start (s.sweepLoop m start (UInt32.ofNat w.arena.sizeWards) st src).1
        (s.sweepLoop m start (UInt32.ofNat w.arena.sizeWards) st src).2 N' := by
  have hb := hp.lay.bound
  have hE : (UInt32.ofNat w.arena.sizeWards).toNat = w.arena.sizeWards := by
    rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
  intro rest
  induction rest with
  | nil =>
    intro s st src D N hI hK
    have hsrc : src.toNat = w.arena.sizeWards := hI.lrest
    rw [sweepLoop, dite_eq_right_iff.mpr (fun h => absurd h (by rw [UInt32.lt_iff_toNat_lt, hE]; omega))]
    have hq : D = Q := by have := hI.qsplit; simp at this; exact this.symm
    subst hq
    right; exact ⟨src, N, hI, hK⟩
  | cons x rest' ih =>
    intro s st src D N hI hK
    obtain ⟨rfl, hlt, _, hnx, _⟩ := hI.lrest
    obtain ⟨_, _, _, _, _, _, en, _⟩ := hI.head
    have hwp := wardsOfClause_pos (w.arena.ext x)
    rw [sweepLoop, dite_eq_left_iff.mpr (fun h => absurd (by rw [UInt32.lt_iff_toNat_lt, hE]; omega) h)]
    dsimp only
    rw [dite_eq_left_iff.mpr (fun h => absurd (by rw [UInt32.lt_iff_toNat_lt, en, hnx]; omega) h)]
    rw [en]
    rcases sweepClause_spec hp hm hI hK with h | ⟨N', _, h, hk⟩
    · left; exact sweepLoop_oor _ _ _ _ _ _ h
    · exact ih _ _ _ (D ++ [x]) N' h hk

/-! ### The whole sweep -/

/-- The solver without the fields changed by the sweep. -/
def stripT (s : Solver) : Solver := { stripS s with firstReducible := 0, lastIrredundant := 0, lastLearned := #[] }

theorem stripT_of_stripS {s t : Solver} (h : stripS t = stripS s) : stripT t = stripT s := by
  unfold stripT; rw [h]

/-- The state after the sweep. -/
structure SwOut (w : Solver) (start : Ref) (Q : List Ref) (t : Solver) (N : List Ref) : Prop where
  lay : t.arena.Layout
  chain : ∃ P, LayoutTo w.arena 0 start.toNat P ∧ w.refsL = P ++ Q ∧ t.refsL = P ++ N ∧
    LayoutTo t.arena 0 start.toNat P
  pre : EqOn t.arena w.arena 0 (4 * start.toNat)
  lnew : LayoutTo t.arena start t.arena.sizeWards N
  newCl : ∀ n ∈ N, ∃ o ∈ Q, w.arena.garbage o = false ∧ t.arena.litsL n = filt w o ∧
    t.arena.redundant n = w.arena.redundant o ∧ t.arena.garbage n = false ∧ t.arena.searched n = 2 ∧
    3 ≤ (t.arena.size n).toNat
  oldCl : ∀ o ∈ Q, w.arena.garbage o = false → SatW w o ∨
    (∃ a b, filt w o = [a, b] ∧ t.BinWatched a b ∧ t.BinWatched b a) ∨
    (∃ n ∈ N, t.arena.litsL n = filt w o ∧ t.arena.redundant n = w.arena.redundant o)
  words : ∀ l, WordsOK (t.watchesOf l).data.toList
  ent : ∀ l, ∃ E : List Lit, t.entries l = w.entries l ++ E.map WEntry.bin
  binNew : ∀ a b, t.BinWatched a b → w.BinWatched a b ∨
    (t.BinWatched b a ∧ ∃ o ∈ Q, w.arena.garbage o = false ∧ (filt w o = [a, b] ∨ filt w o = [b, a]))
  wsz : t.watches.size = w.watches.size
  asg : t.asg = { w.asg with aReason := t.asg.aReason, aBits := t.asg.aBits }
  rsz : t.asg.aReason.size = w.asg.aReason.size ∧ t.asg.aBits.size = w.asg.aBits.size
  bits : ∀ i b, AnaBit b → t.abit i b = w.abit i b
  reasons : ∀ l, w.IsTrue l → 0 < w.lvl l → RS w start t [] N l
  frame : stripT t = stripT w
  shr : ∀ n ∈ N, t.arena.shrunken n = false
  rb : ∀ n ∈ N, t.arena.reason n = false
  bsym : ∀ a b, (t.entries a).count (.bin b) + (w.entries b).count (.bin a) =
    (t.entries b).count (.bin a) + (w.entries a).count (.bin b)

structure SwOutm (w : Solver) (start : Ref) (Q : List Ref) (m : Lit → Lit) (t : Solver) (N : List Ref) : Prop where
  lay : t.arena.Layout
  chain : ∃ P, LayoutTo w.arena 0 start.toNat P ∧ w.refsL = P ++ Q ∧ t.refsL = P ++ N ∧
    LayoutTo t.arena 0 start.toNat P
  pre : EqOn t.arena w.arena 0 (4 * start.toNat)
  lnew : LayoutTo t.arena start t.arena.sizeWards N
  newCl : ∀ n ∈ N, ∃ o ∈ Q, w.arena.garbage o = false ∧ t.arena.litsL n = (filt w o).map m ∧
    t.arena.redundant n = w.arena.redundant o ∧ t.arena.garbage n = false ∧ t.arena.searched n = 2 ∧
    3 ≤ (t.arena.size n).toNat
  oldCl : ∀ o ∈ Q, w.arena.garbage o = false → SatW w o ∨
    (∃ a b, filt w o = [a, b] ∧ t.BinWatched (m a) (m b) ∧ t.BinWatched (m b) (m a)) ∨
    (∃ n ∈ N, t.arena.litsL n = (filt w o).map m ∧ t.arena.redundant n = w.arena.redundant o)
  words : ∀ l, WordsOK (t.watchesOf l).data.toList
  ent : ∀ l, ∃ E : List Lit, t.entries l = w.entries l ++ E.map WEntry.bin
  binNew : ∀ a b, t.BinWatched a b → w.BinWatched a b ∨
    (t.BinWatched b a ∧ ∃ o ∈ Q, w.arena.garbage o = false ∧ ((filt w o).map m = [a, b] ∨ (filt w o).map m = [b, a]))
  wsz : t.watches.size = w.watches.size
  asg : t.asg = { w.asg with aReason := t.asg.aReason, aBits := t.asg.aBits }
  rsz : t.asg.aReason.size = w.asg.aReason.size ∧ t.asg.aBits.size = w.asg.aBits.size
  bits : ∀ i b, AnaBit b → t.abit i b = w.abit i b
  reasons : ∀ l, w.IsTrue l → 0 < w.lvl l → RSm w start m t [] N l
  frame : stripT t = stripT w
  shr : ∀ n ∈ N, t.arena.shrunken n = false
  rb : ∀ n ∈ N, t.arena.reason n = false
  bsym : ∀ a b, (t.entries a).count (.bin b) + (w.entries b).count (.bin a) =
    (t.entries b).count (.bin a) + (w.entries a).count (.bin b)


theorem SwOutm.toSwOut {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref}
    (h : SwOutm w start Q mapLiteralNoCompact t N) : SwOut w start Q t N := by
  have e : ∀ x, mapLiteralNoCompact x = x := fun _ => rfl
  refine ⟨h.lay, h.chain, h.pre, h.lnew, fun n hn => ?_, fun o ho hg => ?_, h.words, h.ent, fun a b hab => ?_, h.wsz,
    h.asg, h.rsz, h.bits, fun l ht hl => RSm_id.mp (h.reasons l ht hl), h.frame, h.shr, h.rb, h.bsym⟩
  · obtain ⟨o, ho, g, hl, r⟩ := h.newCl n hn; rw [map_noCompact] at hl; exact ⟨o, ho, g, hl, r⟩
  · rcases h.oldCl o ho hg with h1 | ⟨a, b, h1, h2, h3⟩ | ⟨n, hn, h1, h2⟩
    · exact Or.inl h1
    · rw [e, e] at h2 h3; exact Or.inr (Or.inl ⟨a, b, h1, h2, h3⟩)
    · rw [map_noCompact] at h1; exact Or.inr (Or.inr ⟨n, hn, h1, h2⟩)
  · rcases h.binNew a b hab with h1 | ⟨h1, o, ho, g, h2⟩
    · exact Or.inl h1
    · simp only [map_noCompact] at h2; exact Or.inr ⟨h1, o, ho, g, h2⟩

theorem sweep_init {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} (hp : SwPre w start Q) (st : SweepState)
    (hst : st.dst = start) (hfr0 : st.firstRedundant = none) : SwI w start Q m w st start Q [] [] := by
  obtain ⟨P, hP, hR⟩ := hp.pre
  refine ⟨rfl, hp.lq, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, by rw [hst]; exact Nat.le_refl _,
    by rw [hst]; exact Nat.le_refl _, by rw [hst]; rfl,
    fun n hn => by simp at hn, fun o ho => by simp at ho, hp.words, fun l => ⟨[], by simp⟩,
    fun a b h => Or.inl h, rfl, rfl, ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun l ht hl => ?_, rfl, fun n hn => by simp at hn,
    fun n hn => by simp at hn, fun r h => by rw [hfr0] at h; simp at h, fun a b => Nat.add_comm _ _,
    fun l _ _ hb _ => ⟨rfl, hb⟩⟩
  unfold RSm
  split
  · rename_i hc
    left
    refine ⟨?_, rfl, hc.1⟩
    have hlive := (reason_live hp.reasons ht hl hc.1 hc.2.1).1
    unfold refsL at hlive; rw [show w.arena.chain 0 w.arena.sizeWards = w.refsL from rfl, hR] at hlive
    rcases List.mem_append.mp hlive with h | h
    · exfalso
      have := (hP.mem_bounds _ h).2.1
      have := wardsOfClause_pos (w.arena.ext (w.reasonOf l))
      have := hc.2.2; rw [UInt32.le_iff_toNat_le] at this; omega
    · exact h
  · exact ⟨rfl, rfl⟩

theorem sweepFinal_fields (r1 : Solver) (dst : Ref) (fr li : Option Ref) :
    let s3 := ((r1.updateFirstReducibleEnd dst fr).updateLastIrredundantEnd dst li).resetLastLearned
    s3.arena = r1.arena ∧ s3.asg = r1.asg ∧ s3.watches = r1.watches ∧ s3.outOfResources = r1.outOfResources ∧
      stripT s3 = stripT r1 := by
  intro s3
  have h1 : ∀ t : Solver, stripT (t.updateFirstReducibleEnd dst fr) = stripT t ∧
      (t.updateFirstReducibleEnd dst fr).arena = t.arena ∧ (t.updateFirstReducibleEnd dst fr).asg = t.asg ∧
      (t.updateFirstReducibleEnd dst fr).watches = t.watches ∧
      (t.updateFirstReducibleEnd dst fr).outOfResources = t.outOfResources := by
    intro t; unfold updateFirstReducibleEnd; split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h2 : ∀ t : Solver, stripT (t.updateLastIrredundantEnd dst li) = stripT t ∧
      (t.updateLastIrredundantEnd dst li).arena = t.arena ∧ (t.updateLastIrredundantEnd dst li).asg = t.asg ∧
      (t.updateLastIrredundantEnd dst li).watches = t.watches ∧
      (t.updateLastIrredundantEnd dst li).outOfResources = t.outOfResources := by
    intro t; unfold updateLastIrredundantEnd; split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 r1
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2 (r1.updateFirstReducibleEnd dst fr)
  exact ⟨b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, (show stripT s3 = _ from rfl).trans (b1.trans a1)⟩

/-- The arena bounds after the sweep: the kept irredundant clauses (and the live irredundant ones before
  `start`) are at or before `last_irredundant` if valid, the kept redundant ones at or after
  `first_reducible`. -/
structure SwOK (w : Solver) (start : Ref) (t : Solver) (N : List Ref) : Prop where
  liv : ∀ n ∈ N, t.arena.redundant n = false → t.lastIrredundant ≠ INVALID_REF ∧ n ≤ t.lastIrredundant
  lip : t.lastIrredundant ≠ INVALID_REF →
    ∀ x, w.LiveRef x → w.arena.redundant x = false → x < start → x ≤ t.lastIrredundant
  frv : ∀ n ∈ N, t.arena.redundant n = true → t.firstReducible ≠ INVALID_REF ∧ t.firstReducible ≤ n
  frb : t.firstReducible = INVALID_REF ∨ t.firstReducible ∈ N
  lilt : t.lastIrredundant ≠ INVALID_REF → t.lastIrredundant.toNat < t.arena.sizeWards

theorem swk_init {w : Solver} {start : Ref} (hli : LIOK w) :
    SwK w start w { dst := start, lastIrredundant := if start != 0 then
      (if w.lastIrredundant == INVALID_REF then none else some w.lastIrredundant) else none } [] := by
  refine ⟨fun y hy x hx hxr _ => ?_, fun n hn => by simp at hn, fun f hf => by simp at hf, fun n hn => by simp at hn,
    rfl, fun f hf => by simp at hf⟩
  dsimp only at hy
  split at hy
  · split at hy
    · simp at hy
    · rename_i hne
      simp only [Option.some.injEq] at hy; subst hy
      rcases hli x hx hxr with g | ⟨g1, -⟩
      · exact g.2
      · exact absurd (by simpa using g1) hne
  · simp at hy

theorem swk_init0 (w : Solver) :
    SwK w 0 w { dst := 0, lastIrredundant := if (0 : Ref) != 0 then
      (if w.lastIrredundant == INVALID_REF then none else some w.lastIrredundant) else none } [] :=
  ⟨fun y hy => by simp at hy, fun n hn => by simp at hn, fun f hf => by simp at hf, fun n hn => by simp at hn, rfl,
    fun f hf => by simp at hf⟩

/-- `last_irredundant` and `first_reducible` after the sweep (`update_last_irredundant`,
  `update_first_reducible`). -/
def liEnd (dst : Ref) : Option Ref → Ref
  | none => INVALID_REF
  | some r => if dst ≤ r then INVALID_REF else r

def frEnd (dst : Ref) : Option Ref → Ref
  | none => INVALID_REF
  | some r => if r ≥ dst then INVALID_REF else r

theorem sweepFinal_lk (r1 : Solver) (dst : Ref) (fr li : Option Ref) :
    ((r1.updateFirstReducibleEnd dst fr).updateLastIrredundantEnd dst li).resetLastLearned.lastIrredundant =
      liEnd dst li ∧
    ((r1.updateFirstReducibleEnd dst fr).updateLastIrredundantEnd dst li).resetLastLearned.firstReducible =
      frEnd dst fr := by
  constructor
  · cases li with
    | none => rfl
    | some r =>
      show (updateLastIrredundantEnd _ dst (some r)).lastIrredundant = _
      by_cases h : dst ≤ r <;> simp [updateLastIrredundantEnd, liEnd, h]
  · have : ((r1.updateFirstReducibleEnd dst fr).updateLastIrredundantEnd dst li).firstReducible =
        (r1.updateFirstReducibleEnd dst fr).firstReducible := by
      unfold updateLastIrredundantEnd; split
      · rfl
      · split <;> rfl
    show ((r1.updateFirstReducibleEnd dst fr).updateLastIrredundantEnd dst li).firstReducible = _
    rw [this]
    cases fr with
    | none => rfl
    | some r => by_cases h : r ≥ dst <;> simp [updateFirstReducibleEnd, frEnd, h]

theorem sweep_specm {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} (hp : SwPre w start Q)
    (hm : MapOK w Q m) (hli : start = 0 ∨ LIOK w) :
    (w.sparseSweepGarbageClauses start m).2.outOfResources = true ∨
    ∃ N, (SwOutm w start Q m (w.sparseSweepGarbageClauses start m).2 N ∧
      SwOK w start (w.sparseSweepGarbageClauses start m).2 N) ∧
      ((w.sparseSweepGarbageClauses start m).1 = INVALID_REF ∨ ((w.sparseSweepGarbageClauses start m).1 ∈ N ∧
        (w.sparseSweepGarbageClauses start m).1 = (w.sparseSweepGarbageClauses start m).2.firstReducible)) := by
  unfold sparseSweepGarbageClauses
  dsimp only
  have hlen := hp.lq.length_le
  have L := sweepLoop_spec hp hm Q w _ start [] [] (sweep_init hp
    { dst := start, lastIrredundant := if start != 0 then
        (if w.lastIrredundant == INVALID_REF then none else some w.lastIrredundant) else none } rfl rfl)
    (by rcases hli with e | h
        · subst e; exact swk_init0 w
        · exact swk_init h)
  generalize w.sweepLoop m start (UInt32.ofNat w.arena.sizeWards)
    { dst := start, lastIrredundant := if start != 0 then
        (if w.lastIrredundant == INVALID_REF then none else some w.lastIrredundant) else none }
    start = R at L ⊢
  obtain ⟨r1, st⟩ := R
  dsimp only at L ⊢
  obtain ⟨f1, f2, f3, f4, f5⟩ := sweepFinal_fields r1 st.dst st.firstReducible st.lastIrredundant
  obtain ⟨k1, k2⟩ := sweepFinal_lk r1 st.dst st.firstReducible st.lastIrredundant
  generalize ((r1.updateFirstReducibleEnd st.dst st.firstReducible).updateLastIrredundantEnd st.dst
    st.lastIrredundant).resetLastLearned = s3 at f1 f2 f3 f4 f5 k1 k2 ⊢
  rcases L with h | ⟨src', N, hI, hK⟩
  · left; show s3.outOfResources = true; rw [f4]; exact h
  right
  refine ⟨N, ?_, ?_⟩
  rotate_left
  · split
    · next fr li h1 _ =>
      split
      · right
        have hfN := hI.fr fr h1
        have hfl : fr.toNat < st.dst.toNat := by
          have := (hI.lnew.mem_bounds fr hfN).2.1; have := wardsOfClause_pos (r1.arena.ext fr); omega
        refine ⟨hfN, ?_⟩
        show fr = s3.firstReducible
        rw [k2, hK.frq, h1]; simp only [frEnd]
        rw [ite_eq_right (by rw [ge_iff_le, UInt32.le_iff_toNat_le]; omega)]
      · left; rfl
    · left; rfl
  have hsrc : src'.toNat = w.arena.sizeWards := hI.lrest
  have hd1 := hI.dst1
  have hd2 := hI.dst2
  have hm4 := hp.lay.mult4
  have hbd := hp.lay.bound
  have hrs : r1.arena.words.size = 4 * w.arena.sizeWards := by rw [hI.wsize, hm4]
  generalize ht : ({ s3 with arena := { words := s3.arena.words.shrink (4 * st.dst.toNat) } } : Solver) = t
  have tA : t.arena.words = r1.arena.words.shrink (4 * st.dst.toNat) := by rw [← ht, f1]
  have tsz : t.arena.words.size = 4 * st.dst.toNat := by rw [tA, U32Vec.size_shrink]; omega
  have tsw : t.arena.sizeWards = st.dst.toNat := by unfold Arena.sizeWards; rw [tsz]; omega
  have tEq : EqOn t.arena r1.arena 0 (4 * st.dst.toNat) := by
    intro j _ hj; rw [tA, U32Vec.get!_shrink, ite_eq_left hj]
  have tasg : t.asg = r1.asg := by rw [← ht]; exact f2
  have twat : t.watches = r1.watches := by rw [← ht]; exact f3
  have tfr : stripT t = stripT w := by
    rw [← ht, show stripT { s3 with arena := { words := s3.arena.words.shrink (4 * st.dst.toNat) } } = stripT s3
      from rfl, f5]
    exact stripT_of_stripS hI.frame
  obtain ⟨P, hP, hR⟩ := hp.pre
  have hP1 : LayoutTo r1.arena 0 start.toNat P := hP.congr (hI.pre.symm.mono (Nat.le_refl _) (Nat.le_refl _))
  have hPt : LayoutTo t.arena 0 start.toNat P := hP1.congr (tEq.symm.mono (Nat.le_refl _) (by omega))
  obtain ⟨n1, n2⟩ := newPart_congr hI.lnew (tEq.mono (Nat.zero_le _) (Nat.le_refl _))
  have hall : LayoutTo t.arena 0 t.arena.sizeWards (P ++ N) := by rw [tsw]; exact hPt.append n1
  have hch : t.arena.chain 0 t.arena.sizeWards = P ++ N := hall.chain_eq _ (by
    have := hall.length_le; simp at this ⊢; omega)
  have eE : ∀ l, t.entries l = r1.entries l := by intro l; simp [entries, watchesOf, twat]
  have eB : ∀ a b, t.BinWatched a b ↔ r1.BinWatched a b := by intro a b; simp [BinWatched, eE]
  have hlit : ∀ n ∈ N, t.arena.litsL n = r1.arena.litsL n := fun n hn => (n2 n hn).2.2.2
  have hbits' : ∀ i b, AnaBit b → t.abit i b = w.abit i b := by
    intro i b hb; rw [← hI.bits i b hb]; unfold abit abits; rw [tasg]
  -- the arena bounds
  have tli : t.lastIrredundant = liEnd st.dst st.lastIrredundant := by rw [← ht]; exact k1
  have tfr' : t.firstReducible = frEnd st.dst st.firstReducible := by rw [← ht]; exact k2
  have hred : ∀ n ∈ N, t.arena.redundant n = r1.arena.redundant n := fun n hn => by
    unfold redundant; exact flag_eq_of_word0 (n2 n hn).1 _
  have hNlt : ∀ n ∈ N, n.toNat < st.dst.toNat := fun n hn => by
    have := (hI.lnew.mem_bounds n hn).2.1; have := wardsOfClause_pos (r1.arena.ext n); omega
  have hne : ∀ y : Ref, y.toNat < st.dst.toNat → y ≠ INVALID_REF := fun y hy e => by
    have : y.toNat = 4294967295 := by rw [e]; rfl
    omega
  have hOK : SwOK w start t N := by
    refine ⟨fun n hn hnr => ?_, fun hv x hx hxr hxs => ?_, fun n hn hnr => ?_, ?_, ?_⟩
    · obtain ⟨y, hy, h1, h2⟩ := hK.lib n hn (by rw [← hred n hn]; exact hnr)
      have e : t.lastIrredundant = y := by
        rw [tli, hy]; simp only [liEnd]; rw [ite_eq_right (by rw [UInt32.le_iff_toNat_le]; omega)]
      rw [e]; exact ⟨hne y h2, h1⟩
    · rw [tli] at hv ⊢
      cases hy : st.lastIrredundant with
      | none => rw [hy] at hv; exact absurd rfl hv
      | some y =>
        rw [hy] at hv; simp only [liEnd] at hv ⊢
        split
        · rename_i h; rw [ite_eq_left h] at hv; exact absurd rfl hv
        · exact hK.lia y hy x hx hxr hxs
    · obtain ⟨f, hf, h1⟩ := hK.frd n hn (by rw [← hred n hn]; exact hnr)
      have hfl := hNlt f (hK.frc f hf)
      have e : t.firstReducible = f := by
        rw [tfr', hf]; simp only [frEnd]; rw [ite_eq_right (by rw [ge_iff_le, UInt32.le_iff_toNat_le]; omega)]
      rw [e]; exact ⟨hne f hfl, h1⟩
    · rw [tfr']
      cases hf : st.firstReducible with
      | none => exact Or.inl rfl
      | some f =>
        have hfl := hNlt f (hK.frc f hf)
        right; simp only [frEnd]; rw [ite_eq_right (by rw [ge_iff_le, UInt32.le_iff_toNat_le]; omega)]; exact hK.frc f hf
    · intro hv
      rw [tsw, tli] at *
      cases hy : st.lastIrredundant with
      | none => simp only [hy, liEnd] at hv; exact absurd rfl hv
      | some y =>
        simp only [hy, liEnd] at hv ⊢
        split
        · rename_i h; rw [ite_eq_left h] at hv; exact absurd rfl hv
        · rename_i h; rw [UInt32.le_iff_toNat_le] at h; omega
  refine ⟨?_, hOK⟩
  refine ⟨⟨by rw [hch]; exact layoutFrom_iff.mpr hall, by rw [tsz, tsw], by rw [tsw]; omega⟩,
    ⟨P, hP, hR, hch, hPt⟩, fun j h1 h2 => by rw [tEq j h1 (by omega)]; exact hI.pre j h1 h2,
    by rw [tsw]; exact n1, ?_, ?_, fun l => by unfold watchesOf; rw [twat]; exact hI.words l,
    fun l => by rw [eE]; exact hI.ent l, fun a b h => ?_, by rw [twat]; exact hI.wsz,
    by rw [tasg]; exact hI.asg, by rw [tasg]; exact hI.rsz, hbits', fun l ht hl => (hI.reasons l ht hl).mono ⟨by simp [reasonOf, reasonIdx, tasg],
        by simp [binOf, isBinaryReason, abit, abits, tasg]⟩ (fun n hn => ⟨hn, hlit n hn⟩)
        (fun a b h => (eB a b).mpr h), tfr,
    fun n hn => by unfold shrunken; rw [flag_eq_of_word0 (n2 n hn).1]; exact hI.shr n hn,
    fun n hn => by unfold reason; rw [flag_eq_of_word0 (n2 n hn).1]; exact hI.rb n hn,
    fun a b => by rw [eE, eE]; exact hI.bsym a b⟩
  · intro n hn
    obtain ⟨o, ho, h1, h2, h3, h4, h5, h6⟩ := hI.newCl n hn
    obtain ⟨m0, m1, m2, m3⟩ := n2 n hn
    refine ⟨o, ho, h1, by rw [m3, h2], ?_, ?_, by rw [m1, h5], by rw [m2]; exact h6⟩
    · unfold redundant; rw [flag_eq_of_word0 m0]; exact h3
    · unfold garbage; rw [flag_eq_of_word0 m0]; exact h4
  · intro o ho hgo
    rcases hI.oldCl o ho hgo with h | ⟨a, b, h1, h2, h3⟩ | ⟨n, hn, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, b, h1, (eB _ _).mpr h2, (eB _ _).mpr h3⟩)
    · refine Or.inr (Or.inr ⟨n, hn, by rw [hlit n hn, h1], ?_⟩)
      unfold redundant; rw [flag_eq_of_word0 (n2 n hn).1]; exact h2
  · rcases hI.binNew a b ((eB a b).mp h) with h' | ⟨hba, o, ho, h'⟩
    · exact Or.inl h'
    · exact Or.inr ⟨(eB b a).mpr hba, o, ho, h'⟩

theorem sweep_spec {w : Solver} {start : Ref} {Q : List Ref} (hp : SwPre w start Q) (hli : start = 0 ∨ LIOK w) :
    (w.sparseSweepGarbageClauses start mapLiteralNoCompact).2.outOfResources = true ∨
    ∃ N, (SwOut w start Q (w.sparseSweepGarbageClauses start mapLiteralNoCompact).2 N ∧
      SwOK w start (w.sparseSweepGarbageClauses start mapLiteralNoCompact).2 N) ∧
      ((w.sparseSweepGarbageClauses start mapLiteralNoCompact).1 = INVALID_REF ∨
        ((w.sparseSweepGarbageClauses start mapLiteralNoCompact).1 ∈ N ∧
          (w.sparseSweepGarbageClauses start mapLiteralNoCompact).1 =
            (w.sparseSweepGarbageClauses start mapLiteralNoCompact).2.firstReducible)) := by
  rcases sweep_specm hp (mapOK_noCompact hp) hli with h | ⟨N, ⟨h1, hk⟩, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨N, ⟨h1.toSwOut, hk⟩, h2⟩

/-- `first_reducible` after the sweep is invalid or a kept redundant clause. -/
theorem sweep_frr {w : Solver} {start : Ref} {Q : List Ref} {m : Lit → Lit} (hp : SwPre w start Q)
    (hm : MapOK w Q m) (hli : start = 0 ∨ LIOK w) :
    (w.sparseSweepGarbageClauses start m).2.outOfResources = true ∨
    (w.sparseSweepGarbageClauses start m).2.firstReducible = INVALID_REF ∨
    (w.sparseSweepGarbageClauses start m).2.arena.redundant
      (w.sparseSweepGarbageClauses start m).2.firstReducible = true := by
  unfold sparseSweepGarbageClauses
  dsimp only
  have L := sweepLoop_spec hp hm Q w _ start [] [] (sweep_init hp
    { dst := start, lastIrredundant := if start != 0 then
        (if w.lastIrredundant == INVALID_REF then none else some w.lastIrredundant) else none } rfl rfl)
    (by rcases hli with e | h
        · subst e; exact swk_init0 w
        · exact swk_init h)
  generalize w.sweepLoop m start (UInt32.ofNat w.arena.sizeWards)
    { dst := start, lastIrredundant := if start != 0 then
        (if w.lastIrredundant == INVALID_REF then none else some w.lastIrredundant) else none }
    start = R at L ⊢
  obtain ⟨r1, st⟩ := R
  dsimp only at L ⊢
  obtain ⟨f1, -, -, f4, -⟩ := sweepFinal_fields r1 st.dst st.firstReducible st.lastIrredundant
  obtain ⟨-, k2⟩ := sweepFinal_lk r1 st.dst st.firstReducible st.lastIrredundant
  generalize ((r1.updateFirstReducibleEnd st.dst st.firstReducible).updateLastIrredundantEnd st.dst
    st.lastIrredundant).resetLastLearned = s3 at f1 f4 k2 ⊢
  rcases L with h | ⟨src', N, hI, hK⟩
  · left; show s3.outOfResources = true; rw [f4]; exact h
  right
  show s3.firstReducible = INVALID_REF ∨
    Arena.redundant { words := s3.arena.words.shrink (4 * st.dst.toNat) } s3.firstReducible = true
  rw [k2]
  cases hf : st.firstReducible with
  | none => left; rfl
  | some f =>
    have hfN := hK.frc f hf
    have hfl : f.toNat < st.dst.toNat := by
      have := (hI.lnew.mem_bounds f hfN).2.1; have := wardsOfClause_pos (r1.arena.ext f); omega
    right
    simp only [frEnd]
    rw [ite_eq_right (by rw [ge_iff_le, UInt32.le_iff_toNat_le]; omega)]
    have tEq : EqOn ({ words := s3.arena.words.shrink (4 * st.dst.toNat) } : Arena) r1.arena 0
        (4 * st.dst.toNat) := by
      intro j _ hj
      show (s3.arena.words.shrink (4 * st.dst.toNat)).get! j = _
      rw [f1, U32Vec.get!_shrink, ite_eq_left hj]
    obtain ⟨-, n2⟩ := newPart_congr hI.lnew (tEq.mono (Nat.zero_le _) (Nat.le_refl _))
    have hred : Arena.redundant { words := s3.arena.words.shrink (4 * st.dst.toNat) } f = r1.arena.redundant f := by
      unfold redundant; exact flag_eq_of_word0 (n2 f hfN).1 _
    rw [hred]; exact hK.frr f hf

end Solver
end LeanKissat
