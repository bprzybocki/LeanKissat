import LeanKissat.Proofs.ElimLoop
import LeanKissat.Proofs.ElimCollect
import LeanKissat.Proofs.ElimG

/-!
# Frames for forward subsumption

`GOnly R a b`: the arena `b` is `a` with more garbage bits, only on clauses satisfying `R`. Flushing
the units in dense mode only removes clauses with an occurrence (`flush_gonly`), so the candidates
of forward subsumption that are not connected yet stay live.
-/

namespace LeanKissat
namespace Solver

section Frame
variable {Φ : (Nat → Bool) → Prop}

/-- The clause `r` has an occurrence in some watch list of `W`. -/
def Watched (W : Solver) (r : Ref) : Prop :=
  ∃ l, ∃ w ∈ (W.watchesOf l).data.toList, watchIsBinary w = false ∧ watchRef w = r

/-- More garbage bits, only on clauses satisfying `R`. -/
def GOnly (R : Ref → Prop) (a b : Arena) : Prop :=
  GSet a b ∧ ∀ x ∈ a.chain 0 a.sizeWards, b.word0 x ≠ a.word0 x → R x

theorem GOnly.refl (R : Ref → Prop) (a : Arena) : GOnly R a a := ⟨GSet.refl' a, fun _ _ h => absurd rfl h⟩

theorem GOnly.trans {R : Ref → Prop} {a b c : Arena} (h1 : GOnly R a b) (h2 : GOnly R b c) (hl : a.Layout) :
    GOnly R a c := by
  refine ⟨h1.1.trans' h2.1 hl, fun x hx hne => ?_⟩
  by_cases e : b.word0 x = a.word0 x
  · exact h2.2 x (by rw [h1.1.chain hl]; exact hx) (by rw [e]; exact hne)
  · exact h1.2 x hx e

theorem GOnly.setGarbage {R : Ref → Prop} {a b : Arena} (h : GOnly R a b) (hl : a.Layout) {r : Ref}
    (hr : r ∈ a.chain 0 a.sizeWards) (hR : R r) : GOnly R a (b.setGarbage r true) := by
  have hlb := h.1.layout hl
  have hrb : r ∈ b.chain 0 b.sizeWards := by rw [h.1.chain hl]; exact hr
  obtain ⟨G, -, hoth⟩ := setGarbage_gset hlb hrb
  refine h.trans ⟨G, fun x hx hne => ?_⟩ hl
  by_cases e : x = r
  · rw [e]; exact hR
  · exact absurd (hoth x hx e) hne

theorem GOnly.mono {R R' : Ref → Prop} {a b : Arena} (h : GOnly R a b) (hR : ∀ x, R x → R' x) : GOnly R' a b :=
  ⟨h.1, fun x hx hne => hR x (h.2 x hx hne)⟩

/-- A clause outside `R` is unchanged. -/
theorem GOnly.keep {R : Ref → Prop} {a b : Arena} (h : GOnly R a b) (hl : a.Layout) {x : Ref}
    (hx : x ∈ a.chain 0 a.sizeWards) (hR : ¬ R x) :
    b.word0 x = a.word0 x ∧ b.size x = a.size x ∧ b.litsL x = a.litsL x := by
  refine ⟨Classical.byContradiction fun hne => hR (h.2 x hx hne), (h.1.size hl hx).1, (h.1.size hl hx).2.2⟩

theorem watched_refs {S : Solver → Prop} {P : Nat} {conn : Bool} {W : Solver} (D : DI Φ S P conn W) {r : Ref}
    (h : Watched W r) : r ∈ W.refsL := by
  obtain ⟨l, w, hw, hb, rfl⟩ := h
  by_cases hl : l.toNat < 2 * W.vars.toNat
  · exact (D.occ l hl w hw hb).1
  · have := D.hiw l (by omega); rw [this] at hw; simp at hw

/-! ### Dense propagation -/

theorem dwl_go {S : Solver → Prop} {P : Nat} {conn : Bool} {W : Solver} (D : DI Φ S P conn W) (n : Lit) (ws : WVec)
    (hws : ∀ w ∈ ws.data.toList, w ∈ (W.watchesOf n).data.toList) (j : Nat) (t : Solver) :
    t.watches = W.watches → GOnly (Watched W) W.arena t.arena →
    (denseWatchLoop n ws j t).2.watches = W.watches ∧ GOnly (Watched W) W.arena (denseWatchLoop n ws j t).2.arena := by
  have hlay := D.lay
  fun_induction denseWatchLoop n ws j t
  all_goals intro hw hG
  all_goals first | exact ⟨hw, hG⟩ | (rename_i ih; exact ih hw hG) | skip
  case case4 i t hi w hb o v _ _ _ ih =>
    obtain ⟨e1, e2⟩ := fastBinaryAssign_wa t t.probing 0 o n
    exact ih (e1.trans hw) (by rw [e2]; exact hG)
  case case6 i t hi w hb r hg _ ih =>
    obtain ⟨-, m2, m3, -⟩ := markClauseAsGarbage_lf t r
    have hW : Watched W r := ⟨n, ws[i], hws _ (wvec_mem hi), by simpa using hb, rfl⟩
    exact ih (m3.trans hw) (by rw [m2]; exact hG.setGarbage hlay (watched_refs D hW) hW)
  case case8 i t hi w hb r hg u hsc ih =>
    obtain ⟨e1, e2⟩ := assignReference_wa t u r
    exact ih (e1.trans hw) (by rw [e2]; exact hG)

theorem dpl_go {S : Solver → Prop} {P : Nat} {conn : Bool} {W : Solver} (D : DI Φ S P conn W) (bound : Nat)
    (t : Solver) (i : Nat) :
    t.watches = W.watches → GOnly (Watched W) W.arena t.arena →
    (densePropagateLoopG bound t i).2.1.watches = W.watches ∧
      GOnly (Watched W) W.arena (densePropagateLoopG bound t i).2.1.arena := by
  have key : ∀ (t t' : Solver) (lit : Lit) (res : Bool), t.watches = W.watches → GOnly (Watched W) W.arena t.arena →
      t.densePropagateLiteral lit = (res, t') → t'.watches = W.watches ∧ GOnly (Watched W) W.arena t'.arena := by
    intro t t' lit res hw hG he
    have := dwl_go D (NOT lit) (t.watchesOf (NOT lit)) (fun w hw' => by
      unfold watchesOf at hw' ⊢; rw [hw] at hw'; exact hw') 0 t hw hG
    unfold densePropagateLiteral at he
    rw [he] at this; exact this
  fun_induction densePropagateLoopG bound t i
  all_goals intro hw hG
  all_goals first | exact ⟨hw, hG⟩ | skip
  case case1 t i h lit res t' he hh => exact key t t' lit res hw hG he
  case case2 t i h lit res t' he hh ih =>
    obtain ⟨a, b⟩ := key t t' lit res hw hG he
    exact ih a b

theorem densePropagate_go {S : Solver → Prop} {P : Nat} {conn : Bool} {W : Solver} (D : DI Φ S P conn W) :
    W.densePropagateG.2.watches = W.watches ∧ GOnly (Watched W) W.arena W.densePropagateG.2.arena := by
  unfold densePropagateG
  dsimp only
  have := dpl_go D W.vars.toNat W W.propagate rfl (GOnly.refl _ _)
  generalize densePropagateLoopG W.vars.toNat W W.propagate = r at this ⊢
  obtain ⟨res, t1, i⟩ := r
  obtain ⟨h1, h2⟩ := this
  split
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩

/-! ### Flushing the units -/

/-- The watch lists of `t` are sublists of those of `W` (as sets). -/
def SubW (W t : Solver) : Prop := ∀ l, ∀ w ∈ (t.watchesOf l).data.toList, w ∈ (W.watchesOf l).data.toList

theorem Watched.of_sub {W t : Solver} (h : SubW W t) {r : Ref} (hr : Watched t r) : Watched W r := by
  obtain ⟨l, w, hw, hb, e⟩ := hr; exact ⟨l, w, h l w hw, hb, e⟩

theorem fuw_go {S : Solver → Prop} {P : Nat} {conn : Bool} {W : Solver} (D : DI Φ S P conn W) (unit : Lit) (ws : WVec)
    (hws : ∀ w ∈ ws.data.toList, w ∈ (W.watchesOf unit).data.toList) (p : Nat) (out : Array UInt32) (s : Solver) :
    GOnly (Watched W) W.arena s.arena → (∀ w ∈ out.toList, w ∈ ws.data.toList) →
    GOnly (Watched W) W.arena (flushUnitWatches unit ws p out s).2.arena ∧
      ∀ w ∈ (flushUnitWatches unit ws p out s).1.toList, w ∈ ws.data.toList := by
  have hlay := D.lay
  fun_induction flushUnitWatches unit ws p out s
  · rename_i p out t hp w hb o t' ih
    intro hG ho
    have hs : SchedOnly t' t := by
      show SchedOnly (if _ then _ else t) t
      split
      · exact updateAfterRemovingVariable_sched t _
      · exact SchedOnly.refl t
    obtain ⟨hpp, e⟩ := hs
    refine ih (by rw [e]; exact hG) (fun x hx => ?_)
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ho x hx
    · exact wvec_mem hp
  · rename_i p out t hp w hb r t' ih
    intro hG ho
    refine ih ?_ ho
    show GOnly (Watched W) W.arena (if _ then t.eliminateClause r unit else t).arena
    split
    · obtain ⟨hpp, hS⟩ := updateAfterRemovingClause_sched (t.markClauseAsGarbage r) r unit
      have hE : t.eliminateClause r unit = { t.markClauseAsGarbage r with schedule := hpp } := hS
      rw [hE]
      show GOnly _ _ (t.markClauseAsGarbage r).arena
      rw [(markClauseAsGarbage_lf t r).2.1]
      have hW : Watched W r := ⟨unit, ws[p], hws _ (wvec_mem hp), by simpa using hb, rfl⟩
      exact hG.setGarbage hlay (watched_refs D hW) hW
    · exact hG
  · intro hG ho; exact ⟨hG, ho⟩

theorem modifyWatches_sub (s : Solver) (u : Lit) (f : WVec → WVec)
    (hf : ∀ w ∈ (f (s.watchesOf u)).data.toList, w ∈ (s.watchesOf u).data.toList) :
    SubW s (s.modifyWatches u f) := by
  intro l w hw
  by_cases hu : u.toNat < s.watches.size
  · rw [modifyWatches_watchesOf s u f hu] at hw
    split at hw
    · rename_i e; subst e; exact hf w hw
    · exact hw
  · by_cases e : l = u
    · subst e
      have : (s.modifyWatches l f).watchesOf l = s.watchesOf l := by
        unfold modifyWatches watchesOf
        congr 1
        apply Array.ext (by simp)
        intro k h1 h2
        rw [Array.getElem_modify]
        split
        · rename_i e; subst e; exact absurd h2 hu
        · rfl
      rw [this] at hw; exact hw
    · rw [modifyWatches_other _ _ _ e] at hw; exact hw

theorem ful_go {S : Solver → Prop} {P : Nat} {conn : Bool} {W : Solver} (D : DI Φ S P conn W) (e : Nat) (i : Nat)
    (t : Solver) : SubW W t → GOnly (Watched W) W.arena t.arena →
    SubW W (flushUnitsLoop e i t) ∧ GOnly (Watched W) W.arena (flushUnitsLoop e i t).arena := by
  fun_induction flushUnitsLoop e i t
  · rename_i i t hi u ws hz ih
    intro hS hG; exact ih hS hG
  · rename_i i t hi u ws hz out t1 hfu t2 ih
    intro hS hG
    have hw1 := (fuw_wa u ws 0 #[] t).1
    rw [hfu] at hw1
    obtain ⟨G1, O1⟩ := fuw_go D u ws (fun w hw => hS u w hw) 0 #[] t hG (fun w hw => by simp at hw)
    rw [hfu] at G1 O1
    have hS1 : SubW W t1 := fun l w hw => hS l w (by unfold watchesOf at hw ⊢; rw [← hw1]; exact hw)
    apply ih
    · show SubW W (if out.size == ws.size then t1 else t1.modifyWatches u (fun _ => ⟨out⟩))
      split
      · exact hS1
      · have := modifyWatches_sub t1 u (fun _ => ⟨out⟩) (fun w hw => by
          have hw' : w ∈ out.toList := by simpa using hw
          have := O1 w hw'
          unfold watchesOf; rw [hw1]; exact this)
        exact fun l w hw => hS1 l w (this l w hw)
    · show GOnly _ _ (if out.size == ws.size then t1 else t1.modifyWatches u (fun _ => ⟨out⟩)).arena
      split
      · exact G1
      · exact G1
  · intro hS hG; exact ⟨hS, hG⟩

/-- Flushing the units in dense mode only removes clauses with occurrences. -/
theorem flush_gonly {S : Solver → Prop} {P : Nat} {conn : Bool} {W : Solver} (D : DI Φ S P conn W) :
    GOnly (Watched W) W.arena W.flushUnitsWhileConnectedG.arena := by
  obtain ⟨hw, hG⟩ := densePropagate_go D
  unfold flushUnitsWhileConnectedG
  dsimp only
  split
  · exact GOnly.refl _ _
  · generalize W.densePropagateG = r at hw hG ⊢
    obtain ⟨res, t⟩ := r
    cases res
    · exact hG
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hS : SubW W t := fun l w hw' => by unfold watchesOf at hw' ⊢; rw [← hw]; exact hw'
      exact (ful_go D t.asg.trail.size W.propagate t hS hG).2

end Frame

end Solver
end LeanKissat
