import LeanKissat.Proofs.OtfsBinary

/-!
# On-the-fly subsumption

In the first round, a strengthened clause smaller than the conflict subsumes the conflict up to
root-false literals (`first_sub`). The conflict is marked garbage; the strengthened clause
inherits its glue or its irredundancy (`kissat_on_the_fly_subsume`).
-/

namespace LeanKissat
namespace Solver
open Arena

/-- A header write to `r` that keeps the shrunken bit. -/
structure HdrRel (a b : Arena) (r : Ref) : Prop where
  wsize : b.words.size = a.words.size
  chain : b.chain 0 b.sizeWards = a.chain 0 a.sizeWards
  layout : b.Layout
  size : ∀ x ∈ a.chain 0 a.sizeWards, b.size x = a.size x
  lits : ∀ x ∈ a.chain 0 a.sizeWards, b.litsL x = a.litsL x
  searched : ∀ x ∈ a.chain 0 a.sizeWards, b.searched x = a.searched x
  word0 : ∀ x ∈ a.chain 0 a.sizeWards, x ≠ r → b.word0 x = a.word0 x
  w0 : base r < a.words.size → b.word0 r = (b.words.get! (base r))

theorem setWord0_hdr {a : Arena} (h : a.Layout) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards)
    {w : UInt32} (hw : (w &&& ClauseHeader.shrunkenBit != 0) = (a.word0 r &&& ClauseHeader.shrunkenBit != 0)) :
    HdrRel a (a.setWord0 r w) r ∧ (a.setWord0 r w).word0 r = w := by
  have hsz : (a.setWord0 r w).words.size = a.words.size := by simp [setWord0]
  have hb := h.mem_bounds hr
  have hm := h.mult4
  have hbr : base r < a.words.size := by have := wardsOfClause_pos (a.ext r); unfold base; omega
  have hget : ∀ j, (a.setWord0 r w).words.get! j = if base r = j then w else a.words.get! j := by
    intro j; simp only [setWord0, U32Vec.get!_set!]
    by_cases e : base r = j
    · subst e; rw [ite_eq_left ⟨rfl, hbr⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => e h.1), ite_eq_right e]
  have hother : ∀ j, (∀ x ∈ a.chain 0 a.sizeWards, j ≠ base x) → (a.setWord0 r w).words.get! j = a.words.get! j := by
    intro j hj; rw [hget, ite_eq_right (fun e => hj r hr e.symm)]
  have hshr : ∀ x ∈ a.chain 0 a.sizeWards, (a.setWord0 r w).shrunken x = a.shrunken x := by
    intro x hx
    unfold shrunken flag word0
    rw [hget]
    by_cases e : base r = base x
    · have : r = x := by unfold base at e; exact UInt32.toNat_inj.mp (by omega)
      subst this; rw [ite_eq_left rfl]; exact hw
    · rw [ite_eq_right e]
  obtain ⟨hch, hlay⟩ := chain_of_hdr h hsz hother hshr
  have hne : ∀ y ∈ a.chain 0 a.sizeWards, base y ≠ base r + 1 ∧ base y ≠ base r + 2 ∧
      (∀ k, k < (a.size r).toNat → base y ≠ litPos r k) ∧ (y ≠ r → base y ≠ base r) :=
    fun y hy => header_ne h hy hr
  refine ⟨⟨hsz, hch, hlay, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hxr => ?_, fun _ => rfl⟩, ?_⟩
  · unfold Arena.size; rw [hget, ite_eq_right (fun e => (header_ne h hr hx).2.1 e)]
  · unfold litsL
    have : (a.setWord0 r w).size x = a.size x := by unfold Arena.size; rw [hget, ite_eq_right (fun e => (header_ne h hr hx).2.1 e)]
    rw [this]
    apply List.map_congr_left; intro k hk; simp at hk
    unfold Arena.lit; rw [hget, ite_eq_right (fun e => (header_ne h hr hx).2.2.1 k hk e)]
  · unfold Arena.searched; rw [hget, ite_eq_right (fun e => (header_ne h hr hx).1 e)]
  · unfold word0; rw [hget, ite_eq_right (fun e => (header_ne h hr hx).2.2.2 (Ne.symm hxr) e)]
  · unfold word0; rw [hget, ite_eq_left rfl]

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem gr_setRed (w : UInt32) :
    ((w &&& ~~~ClauseHeader.redundantBit) &&& ClauseHeader.shrunkenBit != 0) = (w &&& ClauseHeader.shrunkenBit != 0) ∧
    ((w &&& ~~~ClauseHeader.redundantBit) &&& ClauseHeader.garbageBit != 0) = (w &&& ClauseHeader.garbageBit != 0) ∧
    ((w &&& ~~~ClauseHeader.redundantBit) &&& ClauseHeader.redundantBit != 0) = false := by
  simp only [ClauseHeader.shrunkenBit, ClauseHeader.garbageBit, ClauseHeader.redundantBit]
  have k : ∀ (x y : UInt32), (x = 0 ↔ y = 0) → (x != 0) = (y != 0) := by
    intro x y h; cases h1 : (x != 0) <;> cases h2 : (y != 0) <;> simp_all
  refine ⟨k _ _ (by constructor <;> intro h <;> bv_k), k _ _ (by constructor <;> intro h <;> bv_k), ?_⟩
  have : (w &&& ~~~((1 : UInt32) <<< 22)) &&& ((1 : UInt32) <<< 22) = 0 := by bv_k
  rw [this]; decide

theorem rs_setRed (w : UInt32) :
    ((w &&& ~~~ClauseHeader.redundantBit) &&& ClauseHeader.reasonBit != 0) = (w &&& ClauseHeader.reasonBit != 0) := by
  simp only [ClauseHeader.reasonBit, ClauseHeader.redundantBit]
  have k : ∀ (x y : UInt32), (x = 0 ↔ y = 0) → (x != 0) = (y != 0) := by
    intro x y h; cases h1 : (x != 0) <;> cases h2 : (y != 0) <;> simp_all
  exact k _ _ (by constructor <;> intro h <;> bv_k)

theorem shr_setGlue (w g : UInt32) :
    (((w &&& ~~~MAX_GLUE) ||| (g &&& MAX_GLUE)) &&& ClauseHeader.shrunkenBit != 0) = (w &&& ClauseHeader.shrunkenBit != 0) :=
  shrunken_setGlue w g

/-- `last_irredundant` after `kissat_update_last_irredundant`. -/
def updLI (li r : Ref) (n : Nat) : Ref :=
  if (li != INVALID_REF && r ≤ li) = true then li else if UInt32.ofNat n ≤ r then INVALID_REF else r

theorem updateLastIrredundant_li (u : Solver) (r : Ref) :
    (u.updateLastIrredundant r).lastIrredundant = updLI u.lastIrredundant r u.arena.sizeWards := by
  unfold updateLastIrredundant updLI
  split
  · rfl
  · split <;> rfl

theorem setRedundant_sizeWards (a : Arena) (r : Ref) (b : Bool) : (a.setRedundant r b).sizeWards = a.sizeWards := by
  simp [Arena.setRedundant, Arena.setFlag, Arena.setWord0, Arena.sizeWards, U32Vec.size_set!]

theorem updLI_spec (li r : Ref) (n : Nat) (hn : n ≤ 2 ^ 31) (hr : r.toNat < n) (hli : li ≠ INVALID_REF) :
    updLI li r n ≠ INVALID_REF ∧ r ≤ updLI li r n ∧ li ≤ updLI li r n := by
  unfold updLI
  split
  · rename_i h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    exact ⟨hli, h.2, UInt32.le_refl _⟩
  · rename_i h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at h
    have hlt : li < r := by
      have := h hli; rw [UInt32.not_le] at this; exact this
    have hn' : ¬ UInt32.ofNat n ≤ r := by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by show n < 4294967296; omega)]; omega
    rw [ite_eq_right hn']
    refine ⟨fun e => ?_, UInt32.le_refl _, UInt32.le_of_lt hlt⟩
    have : r.toNat = 4294967295 := by rw [e]; rfl
    omega

theorem OFr.setLi (u : Solver) (x : Ref) : OFr { u with lastIrredundant := x } u := by
  constructor <;> rfl

/-- `last_irredundant` and the redundancy of the subsuming clause after on-the-fly subsumption: unchanged,
  or the subsuming clause is promoted to irredundant (the subsumed clause is irredundant). -/
theorem subsume_li (t : Solver) (c : CRef) (d : Ref) :
    ((t.onTheFlySubsume c d).lastIrredundant = (t.markClauseAsGarbage d).lastIrredundant ∧
      ∀ r, c = .large r → (t.onTheFlySubsume c d).arena.redundant r = (t.markClauseAsGarbage d).arena.redundant r) ∨
    ∃ r, c = .large r ∧ (t.markClauseAsGarbage d).arena.redundant d = false ∧
      (t.markClauseAsGarbage d).arena.redundant r = true ∧
      (t.onTheFlySubsume c d).lastIrredundant =
        updLI (t.markClauseAsGarbage d).lastIrredundant r (t.markClauseAsGarbage d).arena.sizeWards := by
  unfold onTheFlySubsume
  generalize t.markClauseAsGarbage d = t1
  have k : ∀ (x y : UInt32), (x = 0 ↔ y = 0) → (x != 0) = (y != 0) := by
    intro x y h; cases h1 : (x != 0) <;> cases h2 : (y != 0) <;> simp_all
  cases c with
  | binConflict =>
    dsimp only
    split
    · exact Or.inl ⟨rfl, fun r h => by cases h⟩
    · split
      · exact Or.inl ⟨rfl, fun r h => by cases h⟩
      · exact Or.inl ⟨rfl, fun r h => by cases h⟩
  | large r =>
    dsimp only
    split
    · split
      · unfold promoteClause
        split
        · exact Or.inl ⟨rfl, fun r' _ => rfl⟩
        · refine Or.inl ⟨rfl, fun r' h => ?_⟩
          cases h
          show (t1.arena.setGlue r _).redundant r = t1.arena.redundant r
          unfold Arena.setGlue Arena.redundant Arena.flag
          by_cases hb : Arena.base r < t1.arena.words.size
          · rw [Arena.word0_setWord0 _ _ _ hb]
            simp only [MAX_GLUE, ClauseHeader.redundantBit]
            exact k _ _ (by constructor <;> intro h <;> bv_k)
          · unfold Arena.setWord0 Arena.word0
            rw [U32Vec.get!_set!]; rw [ite_eq_right (fun h => hb h.2)]
      · exact Or.inl ⟨rfl, fun r' _ => rfl⟩
    · rename_i hred
      split
      · exact Or.inl ⟨rfl, fun r' _ => rfl⟩
      · split
        · rename_i hc _
          right
          refine ⟨r, rfl, by simpa using hred, by simpa using hc, ?_⟩
          show (({ t1 with arena := t1.arena.setRedundant r false } : Solver).updateLastIrredundant r).lastIrredundant = _
          rw [updateLastIrredundant_li]
          show updLI t1.lastIrredundant r (t1.arena.setRedundant r false).sizeWards = _
          rw [setRedundant_sizeWards]
        · exact Or.inl ⟨rfl, fun r' _ => rfl⟩

/-- The arena effect of on-the-fly subsumption after marking the subsumed clause garbage. -/
theorem onTheFlySubsume_flags (t : Solver) (c : CRef) (d : Ref) :
    (t.onTheFlySubsume c d).flags = (t.markClauseAsGarbage d).flags := by
  unfold onTheFlySubsume
  generalize t.markClauseAsGarbage d = t1
  cases c with
  | binConflict => dsimp only; repeat' split
                   all_goals rfl
  | large r =>
    dsimp only
    repeat' split
    all_goals ((try unfold promoteClause); (try unfold updateLastIrredundant); (repeat' split) <;> rfl)

theorem subsume_frame (t : Solver) (c : CRef) (d : Ref) :
    lfTuple (t.onTheFlySubsume c d) = lfTuple { t.markClauseAsGarbage d with
      lastIrredundant := (t.onTheFlySubsume c d).lastIrredundant } ∧
    (t.onTheFlySubsume c d).watches = (t.markClauseAsGarbage d).watches ∧
    actF (t.onTheFlySubsume c d).flags = actF (t.markClauseAsGarbage d).flags ∧
    ((t.onTheFlySubsume c d).arena = (t.markClauseAsGarbage d).arena ∨
      ∃ r, c = .large r ∧ (∃ w, (t.onTheFlySubsume c d).arena = (t.markClauseAsGarbage d).arena.setWord0 r w ∧
        (w &&& ClauseHeader.shrunkenBit != 0) = ((t.markClauseAsGarbage d).arena.word0 r &&& ClauseHeader.shrunkenBit != 0) ∧
        (w &&& ClauseHeader.garbageBit != 0) = ((t.markClauseAsGarbage d).arena.word0 r &&& ClauseHeader.garbageBit != 0) ∧
        (w &&& ClauseHeader.reasonBit != 0) = ((t.markClauseAsGarbage d).arena.word0 r &&& ClauseHeader.reasonBit != 0) ∧
        ((w &&& ClauseHeader.redundantBit != 0) = ((t.markClauseAsGarbage d).arena.word0 r &&& ClauseHeader.redundantBit != 0) ∨
          ((t.markClauseAsGarbage d).arena.redundant d = false ∧ (w &&& ClauseHeader.redundantBit != 0) = false)))) ∧
    (∀ r, c = .large r → (t.markClauseAsGarbage d).arena.redundant d = false →
      (t.markClauseAsGarbage d).arena.size r > 2 →
      (t.onTheFlySubsume c d).arena = (t.markClauseAsGarbage d).arena ∧
        (t.markClauseAsGarbage d).arena.redundant r = false ∨
      ∃ w, (t.onTheFlySubsume c d).arena = (t.markClauseAsGarbage d).arena.setWord0 r w ∧
        (w &&& ClauseHeader.redundantBit != 0) = false) := by
  unfold onTheFlySubsume
  generalize t.markClauseAsGarbage d = t1
  have k : ∀ (x y : UInt32), (x = 0 ↔ y = 0) → (x != 0) = (y != 0) := by
    intro x y h; cases h1 : (x != 0) <;> cases h2 : (y != 0) <;> simp_all
  cases c with
  | binConflict =>
    dsimp only
    have h5 : ∀ r, CRef.binConflict = CRef.large r → True := fun _ _ => trivial
    split
    · exact ⟨rfl, rfl, rfl, Or.inl rfl, fun r h => by cases h⟩
    · split
      · exact ⟨rfl, rfl, rfl, Or.inl rfl, fun r h => by cases h⟩
      · exact ⟨rfl, rfl, rfl, Or.inl rfl, fun r h => by cases h⟩
  | large r =>
    dsimp only
    split
    · rename_i hred
      have h5 : ∀ r', CRef.large r = CRef.large r' → t1.arena.redundant d = false → False := fun _ _ e => by
        rw [e] at hred; exact absurd hred (by simp)
      split
      · unfold promoteClause
        split
        · exact ⟨rfl, rfl, rfl, Or.inl rfl, fun r' h e => absurd (h5 r' h e) id⟩
        · refine ⟨by unfold lfTuple anaSide; rfl, rfl, rfl, Or.inr ⟨r, rfl, _, rfl, shr_setGlue _ _, ?_, ?_, Or.inl ?_⟩,
            fun r' h e => absurd (h5 r' h e) id⟩
          · simp only [MAX_GLUE, ClauseHeader.garbageBit]
            exact k _ _ (by constructor <;> intro h <;> bv_k)
          · simp only [MAX_GLUE, ClauseHeader.reasonBit]
            exact k _ _ (by constructor <;> intro h <;> bv_k)
          · simp only [MAX_GLUE, ClauseHeader.redundantBit]
            exact k _ _ (by constructor <;> intro h <;> bv_k)
      · exact ⟨rfl, rfl, rfl, Or.inl rfl, fun r' h e => absurd (h5 r' h e) id⟩
    · rename_i hred
      split
      · rename_i hc
        exact ⟨rfl, rfl, rfl, Or.inl rfl, fun r' h _ _ => by cases h; exact Or.inl ⟨rfl, by simpa using hc⟩⟩
      · have hl : ∀ u : Solver, lfTuple (u.updateLastIrredundant r) =
              lfTuple { u with lastIrredundant := (u.updateLastIrredundant r).lastIrredundant } ∧
            (u.updateLastIrredundant r).arena = u.arena ∧
            (u.updateLastIrredundant r).watches = u.watches ∧ (u.updateLastIrredundant r).flags = u.flags := by
          intro u; unfold updateLastIrredundant; split
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · split
            · unfold lfTuple anaSide; exact ⟨rfl, rfl, rfl, rfl⟩
            · unfold lfTuple anaSide; exact ⟨rfl, rfl, rfl, rfl⟩
        split
        · obtain ⟨l1, l2, l3, l4⟩ := hl ({ t1 with arena := t1.arena.setRedundant r false } : Solver)
          generalize ({ t1 with arena := t1.arena.setRedundant r false } : Solver).updateLastIrredundant r = u at l1 l2 l3 l4
          have hu : lfTuple u = lfTuple { t1 with lastIrredundant := u.lastIrredundant } := by
            rw [l1]; unfold lfTuple anaSide; rfl
          refine ⟨?_, ?_, ?_, Or.inr ⟨r, rfl, _, ?_, (gr_setRed _).1, (gr_setRed _).2.1, rs_setRed _,
            Or.inr ⟨by simpa using hred, (gr_setRed _).2.2⟩⟩, fun r' h _ _ => ?_⟩
          · unfold lfTuple anaSide at hu ⊢; exact hu
          · rw [← l3]
          · rw [← l4]
          · show u.arena = _; rw [l2]; rfl
          · cases h; exact Or.inr ⟨_, by show u.arena = _; rw [l2]; rfl, (gr_setRed _).2.2⟩
        · rename_i hsz
          exact ⟨by unfold lfTuple anaSide; rfl, rfl, rfl, Or.inl rfl, fun r' h _ h2 => by cases h; exact absurd h2 hsz⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem crefSize_large (s : Solver) (r : Ref) : s.crefSize (.large r) = (s.arena.size r).toNat := rfl

/-- The invariants after on-the-fly subsumption of the conflict `d` by the new conflict `c`. -/
theorem subsume_next {Φ : (Nat → Bool) → Prop} {s t : Solver} {c : CRef} {L : Nat} {d : Ref}
    (hO : ONext Φ s t c L) (hd : t.LiveRef d) (hdf : ∀ x ∈ t.clauseL d, t.IsFalse x)
    (hcd : ∀ r, c = .large r → r ≠ d)
    (hsub : ∀ x ∈ confL t c, x ∈ t.clauseL d ∨ (t.IsFalse x ∧ t.lvl x = 0)) :
    ONext Φ s (t.onTheFlySubsume c d) c L := by
  have hs := hO.inv
  have hfx : fxS (t.onTheFlySubsume c d).flags = fxS t.flags := by
    rw [onTheFlySubsume_flags]; exact markClauseAsGarbage_fxS t d
  obtain ⟨m1, m2, m3, m4⟩ := markClauseAsGarbage_lf t d
  obtain ⟨u1, u2, u3, u4, u5⟩ := subsume_frame t c d
  have u6 := subsume_li t c d
  generalize ht1 : t.markClauseAsGarbage d = t1 at m1 m2 m3 m4 u1 u2 u3 u4 u5 u6
  generalize ht2 : t.onTheFlySubsume c d = t2 at u1 u2 u3 u4 u5 u6 hfx
  obtain ⟨G1, G2, G3⟩ := setGarbage_gset hs.layout hd.1
  rw [← m2] at G1 G2 G3
  have hl1 : t1.arena.Layout := G1.layout hs.layout
  have hch1 : t1.arena.chain 0 t1.arena.sizeWards = t.arena.chain 0 t.arena.sizeWards := G1.chain hs.layout
  -- the arena of `t2` against `t`
  have hA : t2.arena.chain 0 t2.arena.sizeWards = t.arena.chain 0 t.arena.sizeWards ∧ t2.arena.Layout ∧
      (∀ x ∈ t.refsL, t2.arena.size x = t.arena.size x ∧ t2.arena.litsL x = t.arena.litsL x ∧
        t2.arena.searched x = t.arena.searched x ∧ t2.arena.shrunken x = t.arena.shrunken x) ∧
      (∀ x ∈ t.refsL, x ≠ d → t2.arena.garbage x = t.arena.garbage x) ∧ t2.arena.garbage d = true ∧
      (∀ x ∈ t.refsL, (∀ r, c = .large r → x ≠ r) → t2.arena.redundant x = t.arena.redundant x) ∧
      (∀ r, c = .large r → t2.arena.redundant r = t.arena.redundant r ∨
        (t.arena.redundant d = false ∧ t2.arena.redundant r = false)) ∧
      (∀ x ∈ t.refsL, t2.arena.reason x = t.arena.reason x) := by
    have gs : ∀ x ∈ t.refsL, t1.arena.size x = t.arena.size x ∧ t1.arena.searched x = t.arena.searched x ∧
        t1.arena.litsL x = t.arena.litsL x := fun x hx => G1.size hs.layout hx
    have gf : ∀ x ∈ t.refsL, t1.arena.redundant x = t.arena.redundant x ∧ t1.arena.shrunken x = t.arena.shrunken x :=
      fun x hx => ⟨(G1.flags hx).1, (G1.flags hx).2.1⟩
    have gg : ∀ x ∈ t.refsL, x ≠ d → t1.arena.garbage x = t.arena.garbage x := by
      intro x hx hne; unfold garbage flag; rw [G3 x hx hne]
    rcases u4 with e | ⟨r, rfl, w, ew, hws, hwg, hwrs, hwr⟩
    · rw [e]
      refine ⟨hch1, hl1, fun x hx => ⟨(gs x hx).1, (gs x hx).2.2, (gs x hx).2.1, (gf x hx).2⟩, gg, G2,
        fun x hx _ => (gf x hx).1, fun r hr => Or.inl (gf r ?_).1, fun x hx => G1.reason hx⟩
      have := hO.conflict; rw [hr] at this; exact this.1.1
    · have hr : r ∈ t.refsL := hO.conflict.1.1
      have hr1 : r ∈ t1.arena.chain 0 t1.arena.sizeWards := by rw [hch1]; exact hr
      obtain ⟨H1, H2⟩ := setWord0_hdr hl1 hr1 hws
      rw [← ew] at H1 H2
      have hrd : r ≠ d := hcd r rfl
      refine ⟨H1.chain.trans hch1, H1.layout, fun x hx => ?_, fun x hx hne => ?_, ?_, fun x hx hxr => ?_, fun r' hr' => ?_,
        fun x hx => ?_⟩
      · have hx1 : x ∈ t1.arena.chain 0 t1.arena.sizeWards := by rw [hch1]; exact hx
        refine ⟨(H1.size x hx1).trans (gs x hx).1, (H1.lits x hx1).trans (gs x hx).2.2,
          (H1.searched x hx1).trans (gs x hx).2.1, ?_⟩
        by_cases e : x = r
        · subst e; unfold shrunken flag; rw [H2, hws]; exact (gf x hx).2
        · unfold shrunken flag; rw [H1.word0 x hx1 e]; exact (gf x hx).2
      · have hx1 : x ∈ t1.arena.chain 0 t1.arena.sizeWards := by rw [hch1]; exact hx
        by_cases e : x = r
        · subst e; unfold garbage flag; rw [H2, hwg]; exact gg x hx hne
        · unfold garbage flag; rw [H1.word0 x hx1 e]; exact gg x hx hne
      · have hd1 : d ∈ t1.arena.chain 0 t1.arena.sizeWards := by rw [hch1]; exact hd.1
        unfold garbage flag; rw [H1.word0 d hd1 (Ne.symm hrd)]; exact G2
      · have hx1 : x ∈ t1.arena.chain 0 t1.arena.sizeWards := by rw [hch1]; exact hx
        unfold redundant flag; rw [H1.word0 x hx1 (hxr r rfl)]; exact (gf x hx).1
      · cases hr'
        rcases hwr with e | ⟨e1, e2⟩
        · left; unfold redundant flag; rw [H2, e]; exact (gf r hr).1
        · right; refine ⟨by rw [← (gf d hd.1).1]; exact e1, by unfold redundant flag; rw [H2]; exact e2⟩
      · have hx1 : x ∈ t1.arena.chain 0 t1.arena.sizeWards := by rw [hch1]; exact hx
        rw [← G1.reason hx]
        by_cases e : x = r
        · subst e; unfold Arena.reason Arena.flag; rw [H2, hwrs]
        · unfold Arena.reason Arena.flag; rw [H1.word0 x hx1 e]
  obtain ⟨A1, A2, A3, A4, A5, A6, A7, A8⟩ := hA
  have hF : OFr t2 t := (OFr.of_lf u1).trans ((OFr.setLi t1 _).trans (OFr.of_lf m1))
  have hw : t2.watches = t.watches := u2.trans m3
  have hrefs : t2.refsL = t.refsL := A1
  have hcl : ∀ x ∈ t.refsL, t2.clauseL x = t.clauseL x := fun x hx => (A3 x hx).2.1
  have hlive : ∀ x, t2.LiveRef x ↔ t.LiveRef x ∧ x ≠ d := by
    intro x; unfold LiveRef; rw [hrefs]
    constructor
    · rintro ⟨h1, h2⟩
      have hne : x ≠ d := by intro e; subst e; rw [A5] at h2; exact absurd h2 (by simp)
      exact ⟨⟨h1, by rw [← A4 x h1 hne]; exact h2⟩, hne⟩
    · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨h1, by rw [A4 x h1 hne]; exact h2⟩
  have hent : ∀ l, t2.entries l = t.entries l := by intro l; unfold Solver.entries watchesOf; rw [hw]
  have hbin : ∀ a b, t2.BinWatched a b ↔ t.BinWatched a b := by intro a b; unfold BinWatched; rw [hent]
  have eT : t2.IsTrue = t.IsTrue := by funext l; simp [IsTrue, hF.asg]
  have eF : t2.IsFalse = t.IsFalse := by funext l; simp [IsFalse, hF.asg]
  have eL : t2.lvl = t.lvl := by funext l; simp [lvl, hF.asg]
  have eTr : t2.trailL = t.trailL := by simp [trailL, hF.asg]
  have eRo : t2.reasonOf = t.reasonOf := by funext l; simp [reasonOf, reasonIdx, hF.asg]
  have eB : t2.binOf = t.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, hF.asg]
  have eA : ∀ l x, t2.Ante l x ↔ t.Ante l x := fun l x => ante_congr hF.asg
  have hInDB : ∀ e, t2.InDB e → t.InDB e := by
    intro e he
    rcases (inDB_iff _ _).mp he with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact (inDB_iff _ _).mpr (Or.inl ⟨r, ((hlive r).mp hr).1, hcl r ((hlive r).mp hr).1.1⟩)
    · exact (inDB_iff _ _).mpr (Or.inr ⟨a, b, (hbin a b).mp hab, rfl⟩)
  -- the new conflict is in the database
  have hcDB : t2.InDB (confL t c) := by
    cases c with
    | binConflict =>
      obtain ⟨hb, _, _⟩ := hO.conflict
      exact (inDB_iff _ _).mpr (Or.inr ⟨_, _, (hbin _ _).mpr hb, rfl⟩)
    | large r =>
      exact (inDB_iff _ _).mpr (Or.inl ⟨r, (hlive r).mpr ⟨hO.conflict.1, hcd r rfl⟩,
        by show t.clauseL r = t2.clauseL r; rw [hcl r hO.conflict.1.1]⟩)
  have hRA : ∀ l, t.IsTrue l → t.ReasonAt l → t2.ReasonAt l := by
    intro l htl hr
    unfold ReasonAt at *
    rw [eRo, eB]
    rcases hr with e | ⟨b1, b3, b5⟩ | ⟨b1, b2, b3, b4, b6⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨b1, (eA _ _).mpr b3, by rw [eL]; exact b5.1, by rw [eL]; exact b5.2⟩)
    · have hne : t.reasonOf l ≠ d := by
        intro e; rw [e] at b3; exact (hs.core.valCons l).2 ⟨htl, hdf l (List.mem_of_mem_take b3)⟩
      refine Or.inr (Or.inr ⟨b1, (hlive _).mpr ⟨b2, hne⟩, by rw [hcl _ b2.1]; exact b3, fun x hx hxl => ?_,
        tight_of_lvl (fun x => by rw [eL]) (fun x hx => by rw [hcl _ b2.1]; exact hx) b6⟩)
      rw [hcl _ b2.1] at hx
      exact (eA _ _).mpr (b4 x hx hxl)
  have hWt : t2.WatchStruct := by
    have hW := hs.ws
    refine ⟨fun l => by unfold watchesOf; rw [hw]; exact hW.words l, fun l b r he => ?_, fun r hr => ?_,
      fun a b hab => ?_, by rw [hF.delayed]; exact hW.delayed, by rw [hw, hF.vars]; exact hW.watchesSize,
      by rw [hF.vars]; exact hW.varsBound, fun a b => by rw [hent, hent]; exact hW.binCnt a b,
      fun l hl => by rw [hent]; rw [hF.vars] at hl; exact hW.high l hl⟩
    · rw [hent] at he
      obtain ⟨g1, g2⟩ := hW.refOK l b r he
      refine ⟨by rw [hrefs]; exact g1, fun hg => ?_⟩
      have hne : r ≠ d := by intro e; subst e; rw [A5] at hg; exact absurd hg (by simp)
      have hg' : t.arena.garbage r = false := by rw [← A4 r g1 hne]; exact hg
      obtain ⟨g3, g4⟩ := g2 hg'
      have h3 := (hW.live r ⟨g1, hg'⟩).1
      have e0 : t2.lit0 r = t.lit0 r := lit_eq_of_clauseL (hcl r g1) (by omega)
      have e1 : t2.lit1 r = t.lit1 r := lit_eq_of_clauseL (hcl r g1) (by omega)
      exact ⟨by rw [e0, e1]; exact g3, by rw [hcl r g1]; exact g4⟩
    · obtain ⟨hrs, _⟩ := (hlive r).mp hr
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hW.live r hrs
      obtain ⟨z1, _, z3, _⟩ := A3 r hrs.1
      have e0 : t2.lit0 r = t.lit0 r := lit_eq_of_clauseL (hcl r hrs.1) (by omega)
      have e1 : t2.lit1 r = t.lit1 r := lit_eq_of_clauseL (hcl r hrs.1) (by omega)
      refine ⟨by rw [z1]; exact f1, by rw [hcl r hrs.1]; exact f2, by rw [z3]; exact f3, by rw [z3, z1]; exact f4,
        by rw [e0, hent]; exact f5, by rw [e1, hent]; exact f6, fun x hx => ?_⟩
      rw [hcl r hrs.1] at hx
      have := f7 x hx; unfold ValidLit at *; rw [hF.vars]; exact this
    · obtain ⟨k1, k2, k3, k4⟩ := hW.bin a b ((hbin a b).mp hab)
      exact ⟨(hbin b a).mpr k1, by unfold ValidLit at *; rw [hF.vars]; exact k2,
        by unfold ValidLit at *; rw [hF.vars]; exact k3, k4⟩
  have hinvA : SInvA Φ t2 := by
    refine ⟨core_congr hF.asg hF.vars hs.core, levelOK_congr hF.asg hF.level hF.frameTrail hF.propagate hs.levelOK hF.frameDecision hF.frameUsed hF.levels, hWt,
      A2, fun l htl hll => ?_, rootImplied_transfer hF.asg hs.roots, ?_, fun e he => hs.db e (hInDB e he),
      hs.binImp.congr hF.asg⟩
    · rw [eT] at htl; rw [eL] at hll
      unfold ReasonAtA
      rw [eRo, eB]
      rcases hs.reasons l htl hll with e1 | e1 | ⟨b1, b2, ⟨e, he, hep⟩, b4, b6⟩
      · exact Or.inl e1
      · exact Or.inr (Or.inl ⟨e1.1, (eA _ _).mpr e1.2.1, by rw [eL]; exact e1.2.2.1, by rw [eL]; exact e1.2.2.2⟩)
      · have hcl' := hcl _ b2
        refine Or.inr (Or.inr ⟨b1, by rw [hrefs]; exact b2, ?_, fun x hx hxl => ?_,
          tight_of_lvl (fun x => by rw [eL]) (fun x hx => by rw [hcl']; exact hx) b6⟩)
        · -- a witness that is now garbage is replaced by the new conflict
          by_cases hed : e = t.clauseL d
          · subst hed
            refine ⟨confL t c, hcDB, fun x hx => ?_⟩
            rcases hsub x hx with h1 | h1
            · rcases hep x h1 with h2 | h2 | h2
              · exact Or.inl h2
              · exact Or.inr (Or.inl (by rw [hcl']; exact h2))
              · exact Or.inr (Or.inr (by rw [eF, eL]; exact h2))
            · exact Or.inr (Or.inr (by rw [eF, eL]; exact h1))
          · refine ⟨e, ?_, fun x hx => ?_⟩
            · rcases (inDB_iff _ _).mp he with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
              · have hne : r ≠ d := by intro e'; subst e'; exact hed rfl
                exact (inDB_iff _ _).mpr (Or.inl ⟨r, (hlive r).mpr ⟨hr, hne⟩,
                  by show t.clauseL r = t2.clauseL r; rw [hcl r hr.1]⟩)
              · exact (inDB_iff _ _).mpr (Or.inr ⟨a, b, (hbin a b).mpr hab, rfl⟩)
            · rcases hep x hx with h2 | h2 | h2
              · exact Or.inl h2
              · exact Or.inr (Or.inl (by rw [hcl']; exact h2))
              · exact Or.inr (Or.inr (by rw [eF, eL]; exact h2))
        · rw [hcl'] at hx; exact (eA _ _).mpr (b4 x hx hxl)
    · have := hs.rsizes; unfold ReasonSizes at *; rw [hF.asg, hF.vars, eTr]; exact this
  have hstale : StaleOK t2 := hO.stale.of_reasons eT eL hF.level (fun l htl _ hr => hRA l htl hr)
  have hc01 : t2.conflictLit0 = t.conflictLit0 ∧ t2.conflictLit1 = t.conflictLit1 := by
    have h1 := u1; unfold lfTuple anaSide at h1; simp only [Prod.mk.injEq] at h1
    have h2 := m1; unfold lfTuple anaSide at h2; simp only [Prod.mk.injEq] at h2
    obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, c0, c1, _⟩, _⟩ := h1
    obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, c0', c1', _⟩, _⟩ := h2
    exact ⟨c0.trans c0', c1.trans c1'⟩
  have hcsz : t2.crefSize c = t.crefSize c := by
    cases c with
    | binConflict => rfl
    | large r => show (t2.arena.size r).toNat = (t.arena.size r).toNat; rw [(A3 r hO.conflict.1.1).1]
  have hcref : ∀ k, k < t.crefSize c → t2.crefLit c k = t.crefLit c k := by
    intro k hk; cases c with
    | binConflict =>
      show (if (k == 0) = true then t2.conflictLit0 else t2.conflictLit1) =
        (if (k == 0) = true then t.conflictLit0 else t.conflictLit1)
      rw [hc01.1, hc01.2]
    | large r => exact lit_eq_of_clauseL (hcl r hO.conflict.1.1) hk
  have hstp : StaleC t2 c := by
    obtain ⟨P, hP, hcP⟩ := hO.stp
    refine ⟨P, hP.of_reasons eT eL eTr (fun l htl _ hr => hRA l htl hr), fun k hk hl0 hlL => ?_⟩
    rw [hcsz] at hk
    rw [hcref k hk] at hl0 hlL ⊢
    rw [eL] at hl0 hlL
    rw [hF.level] at hlL
    obtain ⟨q, hq, hqe⟩ := hcP k hk hl0 hlL
    exact ⟨q, hq, by rw [eTr]; exact hqe⟩
  have hconf : ConflictOK t2 t2 c := by
    cases c with
    | binConflict =>
      obtain ⟨hb, h0, h1⟩ := hO.conflict
      refine ⟨by rw [hc01.1, hc01.2]; exact (hbin _ _).mpr hb, by rw [hc01.1, eF]; exact h0, by rw [hc01.2, eF]; exact h1⟩
    | large r =>
      refine ⟨(hlive r).mpr ⟨hO.conflict.1, hcd r rfl⟩, fun x hx => ?_⟩
      rw [hcl r hO.conflict.1.1] at hx; rw [eF]; exact hO.conflict.2 x hx
  have hinvP : ∀ e, t2.InDBx c e → t2.InvSAt (t2.framesL[L - 1]!) e := by
    intro e he
    rw [show t2.framesL = t.framesL by unfold framesL; rw [hF.frameTrail], invSAt_congr hF.asg hF.frameTrail]
    refine hO.invP e ?_
    rcases he with ⟨r, hr, hne, rfl⟩ | ⟨a, b, hab, hne, rfl⟩
    · exact Or.inl ⟨r, ((hlive r).mp hr).1, hne, hcl r ((hlive r).mp hr).1.1⟩
    · exact Or.inr ⟨a, b, (hbin a b).mp hab, by rw [← hc01.1, ← hc01.2]; exact hne, rfl⟩
  have hrf : ∀ x, t.IsFalse x → t.lvl x = 0 → t2.RootTrue (NOT x) := by
    intro x hf h0
    refine ⟨?_, ?_⟩
    · rw [eT]; have := (hs.core.valCons (NOT x)).1; rw [NOT_NOT] at this; exact this.mpr hf
    · rw [eL, hs.core.lvlVar]; exact h0
  have hmono : IrrMono t t2 := by
    refine ⟨fun e he => Or.inr ?_, fun l hl => ⟨by rw [eT]; exact hl.1, by rw [eL]; exact hl.2⟩⟩
    rcases he with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · by_cases e : r = d
      · subst e
        refine ⟨confL t c, ?_, fun x hx => ?_⟩
        · cases c with
          | binConflict =>
            obtain ⟨hb, _, _⟩ := hO.conflict
            exact Or.inr ⟨_, _, (hbin _ _).mpr hb, rfl⟩
          | large r' =>
            have hr' : r' ∈ t.refsL := hO.conflict.1.1
            have hsz3 := (hs.ws.live r' hO.conflict.1).1
            have hred1 : t1.arena.redundant r = false := by rw [(G1.flags hd.1).1]; exact hred
            have hsz1 : t1.arena.size r' > 2 := by
              have := (G1.size hs.layout hr').1; show (2 : UInt32) < t1.arena.size r'
              rw [UInt32.lt_iff_toNat_lt, this]; simp; omega
            have hredr : t2.arena.redundant r' = false := by
              rcases u5 r' rfl hred1 hsz1 with ⟨e1, e2⟩ | ⟨w, e1, e2⟩
              · rw [e1]; exact e2
              · rw [e1]; unfold redundant flag
                have hb' : base r' < t1.arena.words.size := by
                  have := hl1.mem_bounds (show r' ∈ t1.arena.chain 0 t1.arena.sizeWards by rw [hch1]; exact hr')
                  have := hl1.mult4; have := wardsOfClause_pos (t1.arena.ext r'); unfold base; omega
                rw [word0_setWord0 _ _ _ hb']; exact e2
            exact Or.inl ⟨r', (hlive r').mpr ⟨hO.conflict.1, hcd r' rfl⟩, hredr,
              by show t.clauseL r' = t2.clauseL r'; rw [hcl r' hr']⟩
        · rcases hsub x hx with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr (hrf x h1 h2)
      · refine ⟨t2.clauseL r, Or.inl ⟨r, (hlive r).mpr ⟨hr, e⟩, ?_, rfl⟩, fun x hx => Or.inl (by rw [hcl r hr.1] at hx; exact hx)⟩
        by_cases hc : ∃ r', c = .large r' ∧ r = r'
        · obtain ⟨r', hcr, rfl⟩ := hc
          rcases A7 r hcr with h1 | ⟨_, h2⟩
          · rw [h1]; exact hred
          · exact h2
        · rw [A6 r hr.1 (fun r' hcr e' => hc ⟨r', hcr, e'⟩)]; exact hred
    · exact ⟨[a, b], Or.inr ⟨a, b, (hbin a b).mpr hab, rfl⟩, fun x hx => Or.inl hx⟩
  have hxi : XInv s → XInv t2 := by
    intro hx
    have xt := hO.x hx
    have hli1 : LKey t1 = LKey t := lfTuple_li m1
    have hfr2 : t2.firstReducible = t.firstReducible := by
      have h1 := lfTuple_li u1
      have h2 := LKey.fr h1
      rw [← LKey.fr hli1]; exact h2
    have hrx : ∀ x, t2.LiveRef x → t.LiveRef x → (∀ r, c = .large r → x ≠ r) →
        t2.arena.redundant x = t.arena.redundant x := fun x _ hxt hne => A6 x hxt.1 hne
    -- the live redundant clauses of `t2` are live redundant clauses of `t`
    have hRsub : ∀ x, t2.LiveRef x → t2.arena.redundant x = true → t.LiveRef x ∧ t.arena.redundant x = true := by
      intro x hx2 hr2
      obtain ⟨hxt, -⟩ := (hlive x).mp hx2
      refine ⟨hxt, ?_⟩
      by_cases hc : ∃ r, c = .large r ∧ x = r
      · obtain ⟨r, hcr, rfl⟩ := hc
        rcases A7 x hcr with h1 | ⟨_, h2⟩
        · rw [← h1]; exact hr2
        · rw [h2] at hr2; exact absurd hr2 (by simp)
      · rw [← hrx x hx2 hxt (fun r hcr e => hc ⟨r, hcr, e⟩)]; exact hr2
    have hfr : FROK t2 := xt.fr.monoR hfr2 hRsub (fun x hx => by unfold refsL at *; rw [A1]; exact hx)
    refine XInv.of_li xt (fun x hx2 hred2 => ?_) hfr (fun e he => Or.inl (hInDB e he))
      (fun x hx2 => by rw [A8 x ((hlive x).mp hx2).1.1]; exact xt.rclr x ((hlive x).mp hx2).1)
    obtain ⟨hxt, hxd⟩ := (hlive x).mp hx2
    rcases u6 with ⟨hl1, hrr⟩ | ⟨r, hcr, hdr, hrr1, hl2⟩
    · have hrx' : t.arena.redundant x = false := by
        by_cases hc : ∃ r, c = .large r ∧ x = r
        · obtain ⟨r, hcr, rfl⟩ := hc
          rw [← (G1.flags hxt.1).1, ← hrr x hcr]; exact hred2
        · rw [← hrx x hx2 hxt (fun r hcr e => hc ⟨r, hcr, e⟩)]; exact hred2
      rcases xt.li x hxt hrx' with g | ⟨g1, g2⟩
      · left; rw [hl1, LKey.li hli1]; exact g
      · right
        exact ⟨by rw [hl1, LKey.li hli1]; exact g1, fun c' hc' hcr' => g2 c' (hRsub c' hc' hcr').1 (hRsub c' hc' hcr').2⟩
    · left
      have hrc := hO.conflict; rw [hcr] at hrc
      have hr : r ∈ t.arena.chain 0 t.arena.sizeWards := hrc.1.1
      have hrlive : t.LiveRef r := hrc.1
      have hrred : t.arena.redundant r = true := by rw [← (G1.flags hr).1]; exact hrr1
      have hn : t1.arena.sizeWards ≤ 2 ^ 31 := hl1.bound
      have hrn : r.toNat < t1.arena.sizeWards := by
        have h1 := hl1.mem_bounds (show r ∈ t1.arena.chain 0 t1.arena.sizeWards by rw [hch1]; exact hr)
        have h2 := Arena.wardsOfClause_pos (t1.arena.ext r)
        omega
      have hxr : x ≠ r → t.arena.redundant x = false := fun e => by
        rw [← hrx x hx2 hxt (fun r' hcr' e' => by cases hcr.symm.trans hcr'; exact e e')]; exact hred2
      rw [hl2]
      by_cases hli0 : t1.lastIrredundant = INVALID_REF
      · have hn' : ¬ UInt32.ofNat t1.arena.sizeWards ≤ r := by
          rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by show t1.arena.sizeWards < 4294967296; omega)]
          omega
        have e : updLI t1.lastIrredundant r t1.arena.sizeWards = r := by
          unfold updLI; rw [hli0]; simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false]
          rw [ite_eq_right hn']
        rw [e]
        refine ⟨fun e' => ?_, ?_⟩
        · have : r.toNat = 4294967295 := by rw [e']; rfl
          omega
        · by_cases ex : x = r
          · rw [ex]; exact UInt32.le_refl _
          · rcases xt.li x hxt (hxr ex) with g | ⟨-, g2⟩
            · exact absurd (by rw [← LKey.li hli1]; exact hli0) g.1
            · exact UInt32.le_of_lt (g2 r hrlive hrred)
      · obtain ⟨k1, k2, k3⟩ := updLI_spec t1.lastIrredundant r t1.arena.sizeWards hn hrn hli0
        refine ⟨k1, ?_⟩
        by_cases e : x = r
        · rw [e]; exact k2
        · rcases xt.li x hxt (hxr e) with g | ⟨g1, -⟩
          · exact UInt32.le_trans g.2 (by rw [← LKey.li hli1]; exact k3)
          · exact absurd (by rw [LKey.li hli1]; exact g1) hli0
  exact ⟨hinvA, hstale, hstp, hconf, hinvP, hF.trans hO.fr, hrefs.trans hO.refs, hO.mono.trans hmono,
    fun ha => (hO.act ha).of_mem (u3.trans m4) hF.asg hF.vars hF.queue hF.scores hF.stable hfx
      (unitsKey_eq hF.units hF.importLit hF.importBits hF.exportMap hF.extend) (fun e he x hx => Or.inl ⟨e, hInDB e he, hx⟩),
    hxi⟩

end Solver
end LeanKissat
