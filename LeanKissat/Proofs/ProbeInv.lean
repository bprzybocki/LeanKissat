import LeanKissat.Proofs.CompactReduce
import LeanKissat.Search.Probe

/-!
# The invariant during probing

`PGood`: during probing the state is at the root, propagated and flushed (or refuting); every
probing technique keeps it or stops at an unported procedure or a failed check (`PStepOK`).
-/

namespace LeanKissat
namespace Solver

/-! ### Frames -/

/-- Changing the probing mode keeps the search invariants. -/
theorem SearchInv.withProbing {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SearchInv Φ s) (b : Bool) :
    SearchInv Φ { s with probing := b } := by
  have hsame : Same { s with probing := b } s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hsame.sinv hs.inv, fun c hc => hs.invS c hc, fun i b hb => hs.clean i b hb, hs.clauseEmpty,
    hs.incons, hs.watching, hs.imp.congr rfl rfl rfl rfl, hs.marks, hs.ll,
    hs.act.of_dec rfl rfl rfl (fun _ => Iff.rfl) (DecStep.of_eq rfl rfl rfl) rfl rfl,
    hs.x.congr (s := s) rfl rfl rfl, hs.levelsEmpty, hs.shrinkEmpty, hs.anaEmpty, hs.cap⟩

theorem IMono.withProbing (s : Solver) (b : Bool) : IMono s { s with probing := b } :=
  ⟨IrrMono.of_eq rfl rfl rfl, ⟨rfl, rfl, rfl⟩⟩

/-! ### The invariant during probing -/

/-- The state during probing: refuting if inconsistent, otherwise at the root, propagated and
  flushed, with the search invariants and continuing `s0`. -/
def PGood (Φ : (Nat → Bool) → Prop) (s0 t : Solver) : Prop :=
  (t.inconsistent = true → (¬ ∃ β, Φ β) ∧ t.level = 0) ∧
  (t.inconsistent = false → SearchInv Φ t ∧ Cont Φ s0 Φ t ∧ t.level = 0 ∧
    t.propagate = t.trailL.length ∧ t.asg.unflushed = 0)

/-- `PGood` or stopped. -/
def PRes (Φ : (Nat → Bool) → Prop) (s0 t : Solver) : Prop := t.notPorted = true ∨ PGood Φ s0 t

/-- A probing step keeps `PGood` or stops. -/
def PStepOK (Φ : (Nat → Bool) → Prop) (s0 : Solver) (f : Solver → Solver) : Prop :=
  ∀ t, t.notPorted = false → PGood Φ s0 t → PRes Φ s0 (f t)

theorem unlessNP_res {Φ : (Nat → Bool) → Prop} {s0 : Solver} {f : Solver → Solver} (hf : PStepOK Φ s0 f)
    {t : Solver} (h : PRes Φ s0 t) : PRes Φ s0 (unlessNP f t) := by
  unfold unlessNP
  cases hn : t.notPorted
  · rcases h with h | h
    · rw [hn] at h; exact absurd h (by simp)
    · exact hf t hn h
  · exact Or.inl hn

/-- A step that leaves an inconsistent state unchanged, and otherwise keeps the invariants. -/
theorem PStepOK.mk' {Φ : (Nat → Bool) → Prop} {s0 : Solver} {f : Solver → Solver}
    (hi : ∀ t, t.inconsistent = true → f t = t)
    (hc : ∀ t, t.notPorted = false → t.inconsistent = false → SearchInv Φ t → Cont Φ s0 Φ t → t.level = 0 →
      t.propagate = t.trailL.length → t.asg.unflushed = 0 → PRes Φ s0 (f t)) :
    PStepOK Φ s0 f := by
  intro t hn h
  cases hinc : t.inconsistent
  · obtain ⟨a, b, c, d, e⟩ := h.2 hinc
    exact hc t hn hinc a b c d e
  · rw [hi t hinc]; exact Or.inr h

/-- A frame step that keeps the invariants. -/
theorem PStepOK.of_sfr {Φ : (Nat → Bool) → Prop} {s0 : Solver} {f : Solver → Solver}
    (hf : ∀ t, SFr (f t) t ∨ (f t).notPorted = true) : PStepOK Φ s0 f := by
  intro t _ h
  rcases hf t with hs | hn
  · right
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [Flg.inconsistent hs.flg] at e
      obtain ⟨a, b⟩ := h.1 e
      exact ⟨a, by rw [hs.same.level]; exact b⟩
    rw [Flg.inconsistent hs.flg] at e
    obtain ⟨a, b, c, d, g⟩ := h.2 e
    refine ⟨hs.searchInv a, b.trans (hs.imono.cont (hs.searchInv a).inv.core), by rw [hs.same.level]; exact c,
      by rw [hs.same.propagate, d]; simp [trailL, hs.same.asg], by rw [hs.same.asg]; exact g⟩
  · exact Or.inl hn

/-! ### The binary watches of the invariant (`BinOK`) -/

/-- Every word with the binary bit of a parsing watch list is a binary entry. -/
theorem bin_mem_parse : ∀ (n : Nat) (L : List UInt32), L.length < n → WordsOK L → ∀ w ∈ L,
    watchIsBinary w = true → WEntry.bin (watchLit w) ∈ parseWatches L := by
  intro n
  induction n with
  | zero => intro L h; omega
  | succ n ih =>
    intro L hn hL w hw hb
    cases L with
    | nil => simp at hw
    | cons x rest =>
      by_cases hx : watchIsBinary x = true
      · rw [parseWatches.eq_def]; simp only [hx, ite_true]
        rw [WordsOK.eq_def] at hL; simp only [hx, ite_true] at hL
        rcases List.mem_cons.mp hw with e | e
        · subst e; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih rest (by simp at hn; omega) hL w e hb)
      · have hx' : watchIsBinary x = false := by simpa using hx
        rw [WordsOK.eq_def] at hL; simp only [hx', Bool.false_eq_true, ite_false] at hL
        cases rest with
        | nil => exact absurd hL id
        | cons t rest' =>
          obtain ⟨ht, hL'⟩ := hL
          rw [parseWatches.eq_def]; simp only [hx', Bool.false_eq_true, ite_false]
          rcases List.mem_cons.mp hw with e | e
          · subst e; rw [hx'] at hb; exact absurd hb (by decide)
          rcases List.mem_cons.mp e with e | e
          · subst e; rw [ht] at hb; exact absurd hb (by decide)
          · exact List.mem_cons_of_mem _ (ih rest' (by simp at hn; omega) hL' w e hb)

/-- The invariant bounds the literals of the binary watches (the certificate of the probing
  propagations). -/
theorem SearchInv.binOK {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) : BinOK s := by
  have hW := hS.inv.ws
  refine ⟨hS.inv.core.sizes.1, fun l w hw hb => ?_⟩
  have hm := bin_mem_parse _ _ (Nat.lt_succ_self _) (hW.words l) w hw hb
  exact validLit_lt (hW.bin l (watchLit w) hm).2.2.1

end Solver
end LeanKissat
