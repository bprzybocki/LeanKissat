import LeanKissat.Proofs.SubstProp
import LeanKissat.Proofs.Eager

/-!
# The shadow of a state without large watches

`gAll a`: the arena `a` with every clause marked as garbage. The shadow `sh s` of a state whose
watches are all binary has no live large clause, so it satisfies the search invariants as soon as
the binary clauses do; propagation on `s` is propagation on `sh s` (`SubstProp`).
-/

namespace LeanKissat
namespace Solver
open Arena

theorem GSet.refl' (a : Arena) : GSet a a :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩

theorem or_garbage_idem (w : UInt32) : (w ||| ClauseHeader.garbageBit) ||| ClauseHeader.garbageBit =
    w ||| ClauseHeader.garbageBit := by
  rw [UInt32.or_assoc, UInt32.or_self]

theorem GSet.trans' {a b c : Arena} (h1 : GSet a b) (h2 : GSet b c) (hl : a.Layout) : GSet a c := by
  have hch := h1.chain hl
  refine ⟨h2.wsize.trans h1.wsize, fun j hj => ?_, fun x hx => ?_⟩
  · rw [h2.other j (by rw [hch]; exact hj), h1.other j hj]
  · have hx' : x ∈ b.chain 0 b.sizeWards := by rw [hch]; exact hx
    rcases h2.hdr x hx' with e2 | e2 <;> rcases h1.hdr x hx with e1 | e1
    · exact Or.inl (e2.trans e1)
    · exact Or.inr (e2.trans e1)
    · exact Or.inr (by rw [e2, e1])
    · exact Or.inr (by rw [e2, e1, or_garbage_idem])

/-- Every clause marked as garbage. -/
def gAll (a : Arena) : Arena := (a.chain 0 a.sizeWards).foldl (fun b r => b.setGarbage r true) a

theorem gAll_fold (a : Arena) (hl : a.Layout) : ∀ (L : List Ref) (b : Arena), GSet a b →
    (∀ r ∈ L, r ∈ a.chain 0 a.sizeWards) →
    GSet a (L.foldl (fun b r => b.setGarbage r true) b) ∧
    (∀ r ∈ a.chain 0 a.sizeWards, b.garbage r = true → (L.foldl (fun b r => b.setGarbage r true) b).garbage r = true) ∧
    ∀ r ∈ L, (L.foldl (fun b r => b.setGarbage r true) b).garbage r = true := by
  intro L
  induction L with
  | nil => intro b hb _; exact ⟨hb, fun _ _ h => h, fun r hr => by simp at hr⟩
  | cons r L ih =>
    intro b hb hL
    have hlb : b.Layout := hb.layout hl
    have hrb : r ∈ b.chain 0 b.sizeWards := by rw [hb.chain hl]; exact hL r (by simp)
    obtain ⟨g1, g2, -⟩ := setGarbage_gset hlb hrb
    have hab := hb.trans' g1 hl
    obtain ⟨i1, i2, i3⟩ := ih (b.setGarbage r true) hab (fun x hx => hL x (by simp [hx]))
    refine ⟨i1, fun x hx hg => i2 x hx ?_, fun x hx => ?_⟩
    · have hxb : x ∈ b.chain 0 b.sizeWards := by rw [hb.chain hl]; exact hx
      exact (g1.flags hxb).2.2 hg
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact i2 x (hL x (by simp)) g2
      · exact i3 x hx

theorem gAll_spec (a : Arena) (hl : a.Layout) :
    GSet a (gAll a) ∧ (gAll a).Layout ∧ (gAll a).chain 0 (gAll a).sizeWards = a.chain 0 a.sizeWards ∧
    ∀ r ∈ a.chain 0 a.sizeWards, (gAll a).garbage r = true := by
  obtain ⟨h1, -, h3⟩ := gAll_fold a hl _ a (GSet.refl' a) (fun r h => h)
  exact ⟨h1, h1.layout hl, h1.chain hl, h3⟩

/-- The shadow of `s`: all large clauses garbage. -/
def sh (s : Solver) : Solver := { s with arena := gAll s.arena }

theorem sh_noLive {s : Solver} (hl : s.arena.Layout) (r : Ref) : ¬ (sh s).LiveRef r := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, hch, hg⟩ := gAll_spec s.arena hl
  have : r ∈ s.arena.chain 0 s.arena.sizeWards := by
    have := h1; unfold refsL sh at this; rw [hch] at this; exact this
  rw [show (sh s).arena = gAll s.arena from rfl, hg r this] at h2; simp at h2

theorem sh_refsL {s : Solver} (hl : s.arena.Layout) : (sh s).refsL = s.refsL := by
  unfold refsL sh; exact (gAll_spec s.arena hl).2.2.1

theorem parse_allBin : ∀ (L : List UInt32), (∀ w ∈ L, watchIsBinary w = true) →
    ∀ e ∈ parseWatches L, ∃ o, e = .bin o := by
  intro L
  induction L with
  | nil => intro _ e he; simp [parseWatches] at he
  | cons w L ih =>
    intro hb e he
    have hw : watchIsBinary w = true := hb w (by simp)
    rw [parseWatches_bin hw] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, rfl⟩
    · exact ih (fun x hx => hb x (by simp [hx])) e he

theorem AllBin.entries {s : Solver} {n : Nat} (h : AllBin s n) {l : Lit} (hl : l.toNat < n) :
    ∀ e ∈ s.entries l, ∃ o, e = .bin o :=
  parse_allBin _ (fun w hw => (h l.toNat hl w hw).1)

/-- The search invariants of a state without live large clauses and with only binary watches,
  from those of a state `Y` that agrees with it except on the watches and the arena. -/
theorem searchInv_bin' {Φ : (Nat → Bool) → Prop} {Y T : Solver} (hY : SearchInv Φ Y) (hl0 : Y.level = 0)
    (hS : T = { Y with watches := T.watches, arena := T.arena })
    (hlay : T.arena.Layout) (hnl : ∀ r, ¬ T.LiveRef r) (hll : LLOK T)
    (hw : ∀ l, WordsOK (T.watchesOf l).data.toList)
    (hrefOK : ∀ l b r, WEntry.large b r ∈ T.entries l → r ∈ T.refsL)
    (hbin : ∀ a b, T.BinWatched a b → T.BinWatched b a ∧ T.ValidLit a ∧ T.ValidLit b ∧ a ≠ b)
    (hsz : Y.watches.size ≤ T.watches.size)
    (hcnt : ∀ a b, (T.entries a).count (.bin b) = (T.entries b).count (.bin a))
    (himp : ∀ a b, T.BinWatched a b → Implied Φ [a, b])
    (hact : ∀ a b, T.BinWatched a b → nvF T.flags T.asg (IDX a).toNat = false ∧ nvF T.flags T.asg (IDX b).toNat = false)
    (hinv : ∀ a b, T.BinWatched a b → T.InvSAt T.propagate [a, b])
    (hhigh : ∀ l : Lit, 2 * T.vars.toNat ≤ l.toNat → T.entries l = [])
    (hfr : T.firstReducible = INVALID_REF ∨ T.firstReducible ∈ T.refsL)
    (hbt : ∀ a b, T.BinWatched a b → b ≠ NOT a) : SearchInv Φ T := by
  have hA : T.asg = Y.asg := by rw [hS]
  have hV : T.vars = Y.vars := by rw [hS]
  have hdb : ∀ c, T.InDB c → ∃ a b, T.BinWatched a b ∧ c = [a, b] := by
    rintro c (⟨r, hr, -⟩ | h)
    · exact absurd hr (hnl r)
    · exact h
  have hlv : T.level = 0 := by rw [hS]; exact hl0
  have hL : T.LevelOK := levelOK_congr hA (by rw [hS]) (by rw [hS]) (by rw [hS]) hY.inv.levelOK (by rw [hS]) (by rw [hS]) (by rw [hS])
  have hcore : T.Core := core_congr hA hV hY.inv.core
  have hvac : ∀ l, T.IsTrue l → ¬ 0 < T.lvl l := by
    intro l ht hp; have := hL.trueLe l ht; rw [hlv] at this; simp at this; omega
  have hWS : T.WatchStruct := by
    refine ⟨hw, fun l b r he => ?_, fun r hr => absurd hr (hnl r), hbin, ?_,
      by rw [hV]; exact Nat.le_trans hY.inv.ws.watchesSize hsz, by rw [hV]; exact hY.inv.ws.varsBound,
      hcnt, hhigh⟩
    · exact ⟨hrefOK l b r he, fun hg => absurd ⟨hrefOK l b r he, hg⟩ (hnl r)⟩
    · have : T.delayed = Y.delayed := by rw [hS]
      rw [this]; exact hY.inv.ws.delayed
  have hact' : ActInv T := by
    have hk1 : actF T.flags = actF Y.flags := by rw [hS]
    refine ⟨?_, fun c hc x hx _ => ?_, ?_, ?_, ?_⟩
    · have := hY.act.core; rw [show T.flags = Y.flags by rw [hS], hA, hV]; exact this
    · obtain ⟨a, b, hab', rfl⟩ := hdb c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (hact _ _ hab').1
      · exact (hact _ _ hab').2
    · have := hY.act.dec
      rw [show T.flags = Y.flags by rw [hS], hA, hV, show T.queue = Y.queue by rw [hS],
        show T.scores = Y.scores by rw [hS], show T.stable = Y.stable by rw [hS]]; exact this
    · exact hY.act.units.congr (by rw [hS]) (by rw [hS]) (by rw [hS]) (by rw [hS]) hV hA
        (fun x => by rw [show T.flags = Y.flags by rw [hS]])
    · intro x hx hi hlt
      have := hY.act.ext x (by rw [show Y.extend = T.extend by rw [hS]]; exact hx)
        (by unfold Imported at hi ⊢; rw [show Y.importBits = T.importBits by rw [hS]]; exact hi)
        (by rw [show Y.importLit = T.importLit by rw [hS], ← hV]; exact hlt)
      rw [show T.flags = Y.flags by rw [hS], hA, show T.importLit = Y.importLit by rw [hS]]; exact this
  refine ⟨⟨hcore, hL, hWS, hlay, fun l ht hp => absurd hp (hvac l ht), rootImplied_transfer hA hY.inv.roots,
    ?_, fun c hc => ?_, fun l ht hp => absurd hp (hvac l ht)⟩, fun c hc => ?_,
    by have := hY.clean; unfold abit abits at this ⊢; rw [hA]; exact this, by rw [hS]; exact hY.clauseEmpty, by rw [hS]; exact hY.incons,
    by rw [hS]; exact hY.watching, hY.imp.congr (by rw [hS]) (by rw [hS]) hV (by rw [hS]) (by rw [hS]) (by rw [hS])
      (by rw [hS]) (by rw [hS]) (by rw [hS]),
    hY.marks.congr (by rw [hS]) hV, hll, hact',
    ⟨fun r hr => absurd hr (hnl r), ⟨fun c hc => absurd hc (hnl c), hfr⟩, fun r hr => absurd hr (hnl r), hbt,
      RClr.of_noLive hnl⟩,
    by rw [show T.levels = Y.levels by rw [hS]]; exact hY.levelsEmpty, by rw [show T.shrinkable = Y.shrinkable by rw [hS]]; exact hY.shrinkEmpty, by rw [show T.analyzed = Y.analyzed by rw [hS]]; exact hY.anaEmpty,
    hY.cap.mono ⟨by rw [hS], Nat.le_of_eq (by rw [hA]), Nat.le_of_eq (by rw [hA]), Nat.le_of_eq (by rw [hA]),
      Nat.le_of_eq (by rw [hA]), hsz, Nat.le_of_eq (by rw [hS]), Nat.le_of_eq (by rw [hS]), Nat.le_of_eq (by rw [hS]),
      Nat.le_of_eq (by rw [hS]), Nat.le_of_eq (by rw [hS]), by rw [hS]⟩ hV⟩
  · have := hY.inv.rsizes; unfold ReasonSizes at *; rw [hA, hV, show T.trailL = Y.trailL by unfold trailL; rw [hA]]
    exact this
  · obtain ⟨a, b, hab', rfl⟩ := hdb c hc; exact himp a b hab'
  · obtain ⟨a, b, hab', rfl⟩ := hdb c hc; exact hinv a b hab'

theorem searchInv_bin {Φ : (Nat → Bool) → Prop} {Y T : Solver} (hY : SearchInv Φ Y) (hl0 : Y.level = 0)
    (hS : T = { Y with watches := T.watches, arena := T.arena })
    (hlay : T.arena.Layout) (hnl : ∀ r, ¬ T.LiveRef r) (hrefs : T.refsL = Y.refsL)
    (hw : ∀ l, WordsOK (T.watchesOf l).data.toList)
    (hrefOK : ∀ l b r, WEntry.large b r ∈ T.entries l → r ∈ T.refsL)
    (hbin : ∀ a b, T.BinWatched a b → T.BinWatched b a ∧ T.ValidLit a ∧ T.ValidLit b ∧ a ≠ b)
    (hsz : Y.watches.size ≤ T.watches.size)
    (hcnt : ∀ a b, (T.entries a).count (.bin b) = (T.entries b).count (.bin a))
    (himp : ∀ a b, T.BinWatched a b → Implied Φ [a, b])
    (hact : ∀ a b, T.BinWatched a b → nvF T.flags T.asg (IDX a).toNat = false ∧ nvF T.flags T.asg (IDX b).toNat = false)
    (hinv : ∀ a b, T.BinWatched a b → T.InvSAt T.propagate [a, b])
    (hhigh : ∀ l : Lit, 2 * T.vars.toNat ≤ l.toNat → T.entries l = [])
    (hbt : ∀ a b, T.BinWatched a b → b ≠ NOT a) : SearchInv Φ T :=
  searchInv_bin' hY hl0 hS hlay hnl (hY.ll.congr (by rw [hS]) hrefs) hw hrefOK hbin hsz hcnt himp hact hinv hhigh
    (by rw [hrefs, show T.firstReducible = Y.firstReducible by rw [hS]]; exact hY.x.fr.bnd) hbt

end Solver
end LeanKissat
