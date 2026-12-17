import LeanKissat.Proofs.VivifyBase

/-!
# The one-watch property of a clause during vivification

A vivification round watches every large clause at the root level when it starts. A clause that is
not the current candidate keeps the one-watch form of the watch invariant at every propagated state
of the round: a false watch has a true literal of the clause of level at most its own (`OW`). With
a conflict pending on the current level, the property holds for the watches below that level
(`OWB`). The trail is level-sorted (`Ordered`), so this level form and the form relative to the
propagation pointer used by propagation (`OWC`) are interchangeable (`owc_of_owb`, `owb_of_owc`).

The steps: the root level (`VB.ow0`), backtracking (`OWB.backtrack`), assuming a literal
(`OW.assume`), and propagating with the candidate ignored (`assume_prop_ow`). A clause with the
one-watch property is not falsified (`OW.nonFalse`).
-/

namespace LeanKissat
namespace Solver
open Arena

theorem false_of_not_true {u : Solver} (hc : u.Core) {l : Lit} (h : u.IsTrue (NOT l)) : u.IsFalse l := by
  have := (hc.valCons (NOT l)).1.mp h; rw [NOT_NOT] at this; exact this

theorem not_true_of_false {u : Solver} (hc : u.Core) {l : Lit} (h : u.IsFalse l) : u.IsTrue (NOT l) :=
  (hc.valCons (NOT l)).1.mpr (by rw [NOT_NOT]; exact h)

theorem true_not_false {s : Solver} (hc : s.Core) {l : Lit} (ht : s.IsTrue l) : ¬ s.IsFalse l :=
  fun hf => (hc.valCons l).2 ⟨ht, hf⟩

/-- The one-watch property of the clause `r` for the watches of level below `B`: such a false
  watch has a true literal of the clause of level at most its level. -/
def OWB (t : Solver) (r : Ref) (B : Nat) : Prop :=
  ∀ w0 w1 rest, t.clauseL r = w0 :: w1 :: rest → ∀ w, (w = w0 ∨ w = w1) → t.IsFalse w → t.lvl w < B →
    ∃ x ∈ t.clauseL r, t.IsTrue x ∧ t.lvl x ≤ t.lvl w

/-- The one-watch property of the clause `r`: every false watch has a true literal of the clause of
  level at most its level. -/
def OW (t : Solver) (r : Ref) : Prop := ∀ B, t.OWB r B

theorem OWB.mono {t : Solver} {r : Ref} {B B' : Nat} (h : t.OWB r B) (hB : B' ≤ B) : t.OWB r B' :=
  fun w0 w1 rest hc w hw hf hl => h w0 w1 rest hc w hw hf (by omega)

/-- The one-watch property only depends on the assignment and the literals of the clause. -/
theorem OWB.congr {t u : Solver} {r : Ref} {B : Nat} (ha : u.asg = t.asg) (hc : u.clauseL r = t.clauseL r)
    (h : t.OWB r B) : u.OWB r B := by
  have eT : u.IsTrue = t.IsTrue := by funext l; simp [IsTrue, ha]
  have eF : u.IsFalse = t.IsFalse := by funext l; simp [IsFalse, ha]
  have eL : u.lvl = t.lvl := by funext l; simp [lvl, ha]
  unfold OWB; rw [eT, eF, eL, hc]; exact h

theorem OW.congr {t u : Solver} {r : Ref} (ha : u.asg = t.asg) (hc : u.clauseL r = t.clauseL r)
    (h : t.OW r) : u.OW r := fun B => (h B).congr ha hc

/-- The watches below the level after the current one are all watches. -/
theorem OW.of_top {t : Solver} {r : Ref} (hc : t.Core) (hL : t.LevelOK) (h : t.OWB r (t.level.toNat + 1)) :
    t.OW r := by
  intro B w0 w1 rest hcl w hw hf _
  have := hL.trueLe _ (not_true_of_false hc hf)
  rw [hc.lvlVar] at this
  exact h w0 w1 rest hcl w hw hf (by omega)

theorem OW.owb {t : Solver} {r : Ref} (h : t.OW r) (B : Nat) : t.OWB r B := h B

/-- Backtracking below `B` gives the one-watch property for all watches. -/
theorem OWB.backtrack {t u : Solver} {r : Ref} {B : Nat} {L : UInt32} (h : t.OWB r B) (hB : BR t u L)
    (hLB : L.toNat < B) (hct : t.Core) (hcu : u.Core) (hLu : u.LevelOK) : u.OW r := by
  have eL : u.lvl = t.lvl := by funext l; simp [lvl, hB.aLevel]
  have ec : u.clauseL r = t.clauseL r := by unfold clauseL; rw [hB.arena]
  intro B' w0 w1 rest hcl w hw hf _
  rw [ec] at hcl ⊢
  have hfu := not_true_of_false hcu hf
  have hft : t.IsFalse w := false_of_not_true hct (hB.trueTo _ hfu)
  have hle := hLu.trueLe _ hfu
  rw [hcu.lvlVar, hB.level] at hle
  rw [eL] at hle ⊢
  obtain ⟨x, hx, hxt, hxl⟩ := h w0 w1 rest hcl w hw hft (by omega)
  exact ⟨x, hx, hB.keep x hxt (by omega), hxl⟩

theorem OW.backtrack {t u : Solver} {r : Ref} {L : UInt32} (h : t.OW r) (hB : BR t u L)
    (hct : t.Core) (hcu : u.Core) (hLu : u.LevelOK) : u.OW r :=
  (h (L.toNat + 1)).backtrack hB (by omega) hct hcu hLu

/-- After assuming a literal, the watches below its level keep the one-watch property. -/
theorem OW.assume {t u : Solver} {r : Ref} {lit : Lit} (h : t.OW r) (hA : AR t u lit) (hct : t.Core)
    (hcu : u.Core) : u.OWB r (t.level.toNat + 1) := by
  have ec : u.clauseL r = t.clauseL r := by unfold clauseL; rw [hA.arena]
  intro w0 w1 rest hcl w hw hf hl
  rw [ec] at hcl ⊢
  have hfu := not_true_of_false hcu hf
  rcases (hA.isTrue _).mp hfu with e | ht
  · exfalso
    have := hA.lvlLit; rw [← e, hcu.lvlVar] at this; omega
  · have hft : t.IsFalse w := false_of_not_true hct ht
    have elw : u.lvl w = t.lvl w := by rw [← hcu.lvlVar, hA.lvlOld _ ht, hct.lvlVar]
    obtain ⟨x, hx, hxt, hxl⟩ := h (t.lvl w + 1) w0 w1 rest hcl w hw hft (by omega)
    exact ⟨x, hx, (hA.isTrue x).mpr (Or.inr hxt), by rw [hA.lvlOld x hxt, elw]; exact hxl⟩

/-- The level form gives the pointer form when the positions before the pointer are below `B`. -/
theorem owc_of_owb {t : Solver} {r : Ref} {B P : Nat} (ho : Ordered t) (hc : t.Core) (h : t.OWB r B)
    (hP : ∀ p, p < P → t.pushLevel p < B) (hB : 0 < B) : t.OWC P (t.clauseL r) := by
  intro w0 w1 rest hcl k hw
  have g : ∀ w, (w = w0 ∨ w = w1) → t.PropFalseAt P w k → ∃ x ∈ t.clauseL r, t.IsTrue x ∧ t.lvl x ≤ k := by
    intro w hw' ⟨hf, hd⟩
    rcases hd with ⟨p, hp, hpP, hk⟩ | ⟨_, hl0, hk⟩
    · have e := ho p _ hp
      rw [hc.lvlVar] at e
      obtain ⟨x, hx, hxt, hxl⟩ := h w0 w1 rest hcl w hw' hf (by rw [e]; exact hP p hpP)
      exact ⟨x, hx, hxt, by rw [hk, ← e]; exact hxl⟩
    · obtain ⟨x, hx, hxt, hxl⟩ := h w0 w1 rest hcl w hw' hf (by rw [hl0]; exact hB)
      exact ⟨x, hx, hxt, by rw [hk, ← hl0]; exact hxl⟩
  rcases hw with hw | hw
  · exact g w0 (Or.inl rfl) hw
  · exact g w1 (Or.inr rfl) hw

/-- The pointer form gives the level form when the positions from the pointer on are not below
  `B`. -/
theorem owb_of_owc {Φ : (Nat → Bool) → Prop} {t : Solver} {r : Ref} {B q : Nat} (hs : SInv Φ t)
    (_hu : t.asg.unflushed = 0) (ho : Ordered t) (h : t.OWC q (t.clauseL r))
    (hq : ∀ p, q ≤ p → p < t.trailL.length → B ≤ t.pushLevel p) : t.OWB r B := by
  have hc := hs.core
  intro w0 w1 rest hcl w hw hf hl
  have hnt := not_true_of_false hc hf
  have hw' : w = w0 ∨ w = w1 := hw
  by_cases hm : NOT w ∈ t.trailL
  · obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp hm
    have hp' : t.trailL[p]? = some (NOT w) := by rw [List.getElem?_eq_getElem hp, hpe]
    have e := ho p _ hp'
    rw [hc.lvlVar] at e
    have hpq : p < q := by
      apply Classical.byContradiction; intro hn
      have := hq p (by omega) hp; omega
    have hpf : t.PropFalseAt q w (t.pushLevel p) := ⟨hf, Or.inl ⟨p, hp', hpq, rfl⟩⟩
    obtain ⟨x, hx, hxt, hxl⟩ := h w0 w1 rest hcl _ (by rcases hw' with rfl | rfl; exact Or.inl hpf; exact Or.inr hpf)
    exact ⟨x, hx, hxt, by rw [e]; exact hxl⟩
  · have hl0 : t.lvl w = 0 := by
      rcases hc.trueOnTrail _ hnt with h1 | h1
      · exact absurd h1 hm
      · rw [hc.lvlVar] at h1; exact h1
    have hpf : t.PropFalseAt q w 0 := ⟨hf, Or.inr ⟨hm, hl0, rfl⟩⟩
    obtain ⟨x, hx, hxt, hxl⟩ := h w0 w1 rest hcl _ (by rcases hw' with rfl | rfl; exact Or.inl hpf; exact Or.inr hpf)
    exact ⟨x, hx, hxt, by rw [hl0]; exact hxl⟩

/-- At the root level, the root part of the watch invariant gives the one-watch property. -/
theorem VB.ow0 {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) (h0 : t.level = 0) {r : Ref}
    (hl : t.LiveRef r) : t.OW r := by
  have hs := h.inv
  have hc := hs.core
  intro B w0 w1 rest hcl w hw hf _
  have hle := hs.levelOK.trueLe _ (not_true_of_false hc hf)
  rw [hc.lvlVar, h0] at hle
  have hl0 : t.lvl w = 0 := by simp at hle; exact hle
  obtain ⟨h3, -, -⟩ := hs.ws.live r hl
  have h3' : 3 ≤ (t.clauseL r).length := by unfold clauseL; simp; omega
  obtain ⟨x', rest', hrest⟩ : ∃ x' rest', rest = x' :: rest' := by
    rw [hcl] at h3'
    match rest, h3' with
    | x' :: rest', _ => exact ⟨x', rest', rfl⟩
  rw [hrest] at hcl
  have hpf : t.PropFalseAt 0 w 0 := ⟨hf, Or.inr ⟨not_mem_trail_of_lvl0 hs h.unfl hl0, hl0, rfl⟩⟩
  obtain ⟨x, hx, hxt, hxl⟩ := (h.r0 _ (Or.inl ⟨r, hl, rfl⟩)).rootWatch hcl hw hpf hl0
  exact ⟨x, hx, hxt, by rw [hl0]; exact hxl⟩

/-- A clause of at least two literals with the one-watch property is not falsified. -/
theorem OW.nonFalse {t : Solver} {r : Ref} (h : t.OW r) (hc : t.Core) (h2 : 2 ≤ (t.clauseL r).length) :
    ∃ x ∈ t.clauseL r, ¬ t.IsFalse x := by
  apply Classical.byContradiction
  intro hn
  have hall : ∀ x ∈ t.clauseL r, t.IsFalse x := fun x hx =>
    Classical.byContradiction fun e => hn ⟨x, hx, e⟩
  obtain ⟨w0, w1, rest, hcl⟩ : ∃ w0 w1 rest, t.clauseL r = w0 :: w1 :: rest := by
    match e : t.clauseL r, h2 with
    | w0 :: w1 :: rest, _ => exact ⟨w0, w1, rest, rfl⟩
  have hf0 := hall w0 (by rw [hcl]; simp)
  obtain ⟨x, hx, hxt, _⟩ := h (t.lvl w0 + 1) w0 w1 rest hcl w0 (Or.inl rfl) hf0 (by omega)
  exact true_not_false hc hxt (hall x hx)

/-- An assumption and its propagation with the candidate ignored keep the one-watch property of a
  live clause other than the candidate below the new level, and for all watches without conflict. -/
theorem assume_prop_ow {Φ : (Nat → Bool) → Prop} {s0 t u v : Solver} {lit : Lit} {cand : Ref}
    {c : Option CRef} (hV : VB Φ s0 t) (hV3 : VB Φ s0 u) (hA : AR t u lit) (hV4 : VB Φ s0 v)
    (hP : PR u v cand c) {r : Ref} (hr : u.LiveRef r) (hne : r ≠ cand) (hw : t.OW r) :
    v.OWB r (t.level.toNat + 1) ∧ (c = none → v.OW r) := by
  have hct := hV.inv.core
  have hcu := hV3.inv.core
  have h1 := hw.assume hA hct hcu
  -- the positions before the new decision are on the old levels
  have hpos : ∀ p, p < u.propagate → u.pushLevel p < t.level.toNat + 1 := by
    intro p hp
    rw [hA.propagate] at hp
    obtain ⟨l, hl⟩ : ∃ l, t.trailL[p]? = some l := ⟨_, List.getElem?_eq_getElem hp⟩
    have hu : u.trailL[p]? = some l := by rw [hA.trail, List.getElem?_append_left hp]; exact hl
    have hlt : t.IsTrue l := hct.trailTrue l (List.mem_of_getElem? hl)
    rw [← hV3.ord p l hu, hA.lvlOld l hlt]
    have := hV.inv.levelOK.trueLe l hlt
    omega
  have h2 := owc_of_owb hV3.ord hcu h1 hpos (by omega)
  obtain ⟨q, hq1, hq2, hq3⟩ := hP.ow r hr hne h2
  have hlv : v.level.toNat = t.level.toNat + 1 := by
    rw [hP.level]
    have := hA.lvlLit
    have hle := hV3.inv.levelOK.trueLe lit ((hA.isTrue lit).mpr (Or.inl rfl))
    have hb := hV3.inv.levelOK.len
    rw [hA.level] at hb ⊢
    have hsm := hV.inv.level_small
    rw [UInt32.toNat_add]; simp; omega
  -- the positions from the pointer on are on the new level
  have htop : ∀ p, q ≤ p → p < v.trailL.length → t.level.toNat + 1 ≤ v.pushLevel p := by
    intro p hp1 hp2
    obtain ⟨l, hl⟩ : ∃ l, v.trailL[p]? = some l := ⟨_, List.getElem?_eq_getElem hp2⟩
    have hm : l ∈ v.trailL.drop u.propagate := by
      rw [List.mem_iff_getElem?]
      exact ⟨p - u.propagate, by rw [List.getElem?_drop, show u.propagate + (p - u.propagate) = p by omega]; exact hl⟩
    rw [← hV4.ord p l hl, hP.top l hm, ← hP.level, hlv]; exact Nat.le_refl _
  refine ⟨owb_of_owc hV4.inv hV4.unfl hV4.ord hq3 htop, fun hc0 => ?_⟩
  have hq := hq2 hc0
  intro B
  exact owb_of_owc hV4.inv hV4.unfl hV4.ord hq3 (fun p hp1 hp2 => by omega)

end Solver
end LeanKissat
