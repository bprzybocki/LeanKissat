import LeanKissat.Proofs.ProbeInv

/-!
# Stale levels and reasons of unassigned variables

The backbone computation (`backbone.c`) assigns literals temporarily and records their levels and
reasons; backtracking resets the values but leaves the levels and reasons of the unassigned
variables (as C does). `stale_searchInv`: the search invariants only read the levels and reasons of
assigned variables, so they survive.
-/

namespace LeanKissat
namespace Solver
open Arena

section
variable {s : Solver} {T L R : U32Vec} {B : ByteArray}

/-- The state with trail `T`, levels `L`, reasons `R` and assignment bits `B`. -/
abbrev withLR (s : Solver) (T L R : U32Vec) (B : ByteArray) : Solver :=
  { s with asg := { s.asg with trail := T, aLevel := L, aReason := R, aBits := B } }

theorem asgF_of_assigned {s : Solver} (hc : s.Core) {l : Lit} (h : s.IsTrue l ∨ s.IsFalse l) :
    asgF s.asg (IDX l).toNat = true := by
  rcases h with h | h
  · exact asgF_of_true hc h
  · have ht : s.IsTrue (NOT l) := (hc.valCons (NOT l)).1.mpr (by rw [NOT_NOT]; exact h)
    have := asgF_of_true hc ht; rwa [IDX_NOT] at this

theorem withLR_isTrue (s : Solver) (T L R : U32Vec) (B : ByteArray) : (withLR s T L R B).IsTrue = s.IsTrue := by
  funext l; simp [IsTrue]
theorem withLR_isFalse (s : Solver) (T L R : U32Vec) (B : ByteArray) : (withLR s T L R B).IsFalse = s.IsFalse := by
  funext l; simp [IsFalse]

theorem withLR_trailL (hT : T.view = s.asg.trail.view) : (withLR s T L R B).trailL = s.trailL := by
  unfold trailL; exact hT

variable (hT : T.view = s.asg.trail.view) (hc : s.Core) (hL : ∀ v, asgF s.asg v = true → L.get! v = s.asg.aLevel.get! v)
  (hR : ∀ v, asgF s.asg v = true → R.get! v = s.asg.aReason.get! v)
  (hB : ∀ i : UInt32, (B.get! i.toNat &&& ABits.binary != 0) = (s.asg.aBits.get! i.toNat &&& ABits.binary != 0))
include hT hc hL hR hB

omit hT hR hB in
theorem withLR_lvl {l : Lit} (h : s.IsTrue l ∨ s.IsFalse l) : (withLR s T L R B).lvl l = s.lvl l := by
  unfold lvl; dsimp only; rw [hL _ (asgF_of_assigned hc h)]

omit hT hL hB in
theorem withLR_reasonOf {l : Lit} (h : s.IsTrue l ∨ s.IsFalse l) :
    (withLR s T L R B).reasonOf l = s.reasonOf l := by
  unfold reasonOf reasonIdx; dsimp only; rw [hR _ (asgF_of_assigned hc h)]

omit hR hB in
theorem withLR_ante {l x : Lit} (hl : s.IsTrue l) (h : s.Ante l x) : (withLR s T L R B).Ante l x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [withLR_isFalse]; exact h1, ?_, fun hp => ?_⟩
  · rw [withLR_lvl hc hL (Or.inr h1), withLR_lvl hc hL (Or.inl hl)]; exact h2
  · rw [withLR_lvl hc hL (Or.inr h1)] at hp
    unfold Before; rw [withLR_trailL hT]; exact h3 hp

omit hR hB in
theorem withLR_core (hLs : L.size = s.asg.aLevel.size) : (withLR s T L R B).Core := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; rw [withLR_isTrue, withLR_isFalse]; exact hc.valCons l
  · intro l hl; rw [withLR_isTrue] at hl; rw [withLR_trailL hT, withLR_lvl hc hL (Or.inl hl)]
    exact hc.trueOnTrail l hl
  · intro l hl; rw [withLR_trailL hT] at hl; rw [withLR_isTrue]; exact hc.trailTrue l hl
  · intro l; unfold lvl; rw [IDX_NOT]
  · unfold Sizes; dsimp only; rw [hLs]; exact hc.sizes
  · intro j; exact hc.domain j

theorem withLR_levelOK (hl : s.LevelOK) (hLs : L.size = s.asg.aLevel.size) : (withLR s T L R B).LevelOK := by
  have eFr : (withLR s T L R B).framesL = s.framesL := rfl
  have eP : (withLR s T L R B).pushLevel = s.pushLevel := rfl
  refine ⟨fun l ht => ?_, fun p l hp => ?_, hl.sorted, hl.len, hl.framesLe, by rw [withLR_trailL hT]; exact hl.propLe,
    hl.strict, by rw [withLR_trailL hT]; exact hl.framesLt, hl.frames0, hl.fsz, ?_, hl.usz, hl.uin,
    TPos.of_eq (by show L.size ≤ s.asg.aTrail.size; rw [hLs]; exact hl.tpos.size) (withLR_trailL hT)
      (fun l hm => withLR_lvl hc hL (Or.inl (hc.trailTrue l hm))) (fun _ _ => rfl) hl.tpos⟩
  rotate_left 2
  · obtain ⟨D1, D2⟩ := hl.dec
    refine ⟨fun l ht hp hb hr => ?_, fun L' h0 hLn => ?_⟩
    · rw [withLR_isTrue] at ht
      have e1 := withLR_lvl (T := T) (R := R) (B := B) hc hL (Or.inl ht)
      have e2 : (withLR s T L R B).isBinaryReason (IDX l) = s.isBinaryReason (IDX l) := by
        unfold isBinaryReason abit abits; dsimp only; rw [hB]
      have e3 : (withLR s T L R B).reasonIdx (IDX l) = s.reasonIdx (IDX l) :=
        withLR_reasonOf (T := T) (L := L) (B := B) hc hR (Or.inl ht)
      rw [e1] at hp ⊢; rw [e2] at hb; rw [e3] at hr
      obtain ⟨f, hf1, hf2⟩ := D1 l ht hp hb hr
      exact ⟨f, hf1, by rw [withLR_trailL hT]; exact hf2⟩
    · obtain ⟨f, hf1, hf2, hf3⟩ := D2 L' h0 hLn
      have hd : s.IsTrue (s.frameDecision.get! L') := hc.trailTrue _ (List.mem_of_getElem? hf2)
      exact ⟨f, hf1, by rw [withLR_trailL hT]; exact hf2,
        by rw [withLR_lvl (T := T) (R := R) (B := B) hc hL (Or.inl hd)]; exact hf3⟩
  · rw [withLR_isTrue] at ht; rw [withLR_lvl hc hL (Or.inl ht)]; exact hl.trueLe l ht
  · rw [withLR_trailL hT] at hp
    have ht : s.IsTrue l := hc.trailTrue l (List.mem_of_getElem? hp)
    rw [withLR_lvl hc hL (Or.inl ht), eP]; exact hl.pushLe p l hp

theorem withLR_reasonAt {l : Lit} (ht : s.IsTrue l) (h : s.ReasonAt l) : (withLR s T L R B).ReasonAt l := by
  have eB : (withLR s T L R B).binOf l = s.binOf l := by
    unfold binOf isBinaryReason abit abits; dsimp only; rw [hB]
  have eRo := withLR_reasonOf (T := T) (L := L) (B := B) hc hR (Or.inl ht)
  have eLive : ∀ r, (withLR s T L R B).LiveRef r ↔ s.LiveRef r := fun _ => Iff.rfl
  have eCl : ∀ r, (withLR s T L R B).clauseL r = s.clauseL r := fun _ => rfl
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h3'⟩ | ⟨h1, h2, h3, h4, h6⟩
  · exact Or.inl ⟨by rw [eB]; exact h1, by rw [eRo]; exact h2⟩
  · refine Or.inr (Or.inl ⟨by rw [eB]; exact h1, by rw [eRo]; exact withLR_ante hT hc hL ht h2, ?_, ?_⟩)
    · rw [eRo, withLR_lvl hc hL (Or.inr h2.1)]; exact h3
    · rw [eRo, withLR_lvl hc hL (Or.inr h2.1), withLR_lvl hc hL (Or.inl ht)]; exact h3'
  · refine Or.inr (Or.inr ⟨by rw [eB]; exact h1, by rw [eRo]; exact h2, by rw [eRo, eCl]; exact h3,
      fun x hx hne => ?_, ?_⟩)
    · rw [eRo, eCl] at hx
      exact withLR_ante hT hc hL ht (h4 x hx hne)
    · obtain ⟨z, hz, hzne, hzl⟩ := h6
      refine ⟨z, by rw [eRo, eCl]; exact hz, hzne, ?_⟩
      rw [withLR_lvl hc hL (Or.inr (h4 z hz hzne).1), withLR_lvl hc hL (Or.inl ht)]; exact hzl

omit hR hB in
theorem withLR_invSAt {P : Nat} {c : List Lit} (h : s.InvSAt P c) : (withLR s T L R B).InvSAt P c := by
  have back : ∀ w k, (withLR s T L R B).PropFalseAt P w k → s.PropFalseAt P w k := by
    intro w k ⟨h1, h2⟩
    rw [withLR_isFalse] at h1
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨p, hp, hpP, hk⟩ | ⟨h3, h4, h5⟩
    · exact Or.inl ⟨p, by rw [← withLR_trailL hT]; exact hp, hpP, hk⟩
    · exact Or.inr ⟨by rw [← withLR_trailL hT]; exact h3, by rw [← withLR_lvl hc hL (Or.inr h1)]; exact h4, h5⟩
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun w0 w1 rest hcw k0 k1 hf0 hf1 => ?_, fun a b rest hab k hf hb => ?_,
    fun a b x rest hab k hf hb => ?_⟩
  · obtain ⟨t, htc, htt, htl⟩ := h1 w0 w1 rest hcw k0 k1 (back _ _ hf0) (back _ _ hf1)
    exact ⟨t, htc, by rw [withLR_isTrue]; exact htt, by rw [withLR_lvl hc hL (Or.inl htt)]; exact htl⟩
  · have hbf := back _ _ hf
    rw [withLR_lvl hc hL (Or.inr hbf.1)] at hb
    obtain ⟨t, htc, htt, htl⟩ := h2 a b rest hab k hbf hb
    exact ⟨t, htc, by rw [withLR_isTrue]; exact htt, by rw [withLR_lvl hc hL (Or.inl htt)]; exact htl⟩
  · have hbf := back _ _ hf
    rw [withLR_lvl hc hL (Or.inr hbf.1)] at hb
    obtain ⟨t, htc, htt, htl⟩ := h3 a b x rest hab k hbf hb
    exact ⟨t, htc, by rw [withLR_isTrue]; exact htt, by rw [withLR_lvl hc hL (Or.inl htt)]; exact htl⟩

theorem withLR_sinv {Φ : (Nat → Bool) → Prop} (hs : SInv Φ s) (hLs : L.size = s.asg.aLevel.size)
    (hRs : R.size = s.asg.aReason.size) (hBs : B.size = s.asg.aBits.size) : SInv Φ (withLR s T L R B) := by
  refine ⟨withLR_core hT hc hL hLs, withLR_levelOK hT hc hL hR hB hs.levelOK hLs,
    WatchStruct.congr (s := s) rfl rfl rfl rfl hs.ws, hs.layout, fun l ht hl => ?_, fun l ht hl => ?_, ?_, hs.db, fun l ht hl hb => ?_⟩
  · rw [withLR_isTrue] at ht; rw [withLR_lvl hc hL (Or.inl ht)] at hl
    exact withLR_reasonAt hT hc hL hR hB ht (hs.reasons l ht hl)
  · rw [withLR_isTrue] at ht; rw [withLR_lvl hc hL (Or.inl ht)] at hl
    exact hs.roots l ht hl
  · obtain ⟨r1, r2, r3, r4, r5⟩ := hs.rsizes
    refine ⟨by show _ ≤ R.size; rw [hRs]; exact r1, by show _ ≤ B.size; rw [hBs]; exact r2, r3,
      by rw [withLR_trailL hT]; exact r4, ?_⟩
    have e : (withLR s T L R B).asg.UFCount ↔ s.asg.UFCount := by
      unfold Asg.UFCount
      have : (List.countP (fun l => L.get! (IDX l).toNat == 0) s.asg.trail.view) =
          (List.countP (fun l => s.asg.aLevel.get! (IDX l).toNat == 0) s.asg.trail.view) := by
        apply List.countP_congr; intro l hl
        have ht : s.IsTrue l := hc.trailTrue l (by unfold trailL; exact hl)
        rw [hL _ (asgF_of_true hc ht)]
      show List.countP (fun l => L.get! (IDX l).toNat == 0) T.view = _ ↔ _
      rw [hT, this]
    exact e.mpr r5
  · rw [withLR_isTrue] at ht; rw [withLR_lvl hc hL (Or.inl ht)] at hl
    rw [withLR_reasonOf hc hR (Or.inl ht)]
    have eB : (withLR s T L R B).binOf l = s.binOf l := by
      unfold binOf isBinaryReason abit abits; dsimp only; rw [hB]
    rw [eB] at hb
    exact hs.binImp l ht hl hb

omit hT hc hR hB in
theorem withLR_actF {f : U32Vec} {n : Nat} (h : ActF f s.asg n) : ActF f (withLR s T L R B).asg n := by
  have eA : asgF (withLR s T L R B).asg = asgF s.asg := rfl
  refine ⟨h.count, fun v hv ha hl => ?_, h.bound, fun v hv => ?_, h.elim, h.fsize, h.hi, h.fna⟩
  · rw [eA] at ha
    have e : L.get! v = s.asg.aLevel.get! v := hL v ha
    exact h.shape v hv ha (by show s.asg.aLevel.get! v ≠ 0; rw [← e]; exact hl)
  · rw [eA]
    cases ha : asgF s.asg v
    · have := h.fixd v hv; rw [ha] at this; simpa using this
    · have e : L.get! v = s.asg.aLevel.get! v := hL v ha
      show fixF f v = true ↔ true = true ∧ L.get! v = 0
      rw [e]; have := h.fixd v hv; rw [ha] at this; exact this

theorem withLR_searchInv {Φ : (Nat → Bool) → Prop} (hs : SearchInv Φ s) (hLs : L.size = s.asg.aLevel.size)
    (hRs : R.size = s.asg.aReason.size) (hBs : B.size = s.asg.aBits.size)
    (hBc : ∀ (i : UInt32) b, AnaBit b → (B.get! i.toNat &&& b != 0) = false) : SearchInv Φ (withLR s T L R B) ∧ IMono s (withLR s T L R B) := by
  have hroots : ∀ l, s.RootTrue l → (withLR s T L R B).RootTrue l := fun l ⟨h1, h2⟩ =>
    ⟨by rw [withLR_isTrue]; exact h1, by rw [withLR_lvl hc hL (Or.inl h1)]; exact h2⟩
  refine ⟨⟨withLR_sinv hT hc hL hR hB hs.inv hLs hRs hBs, fun c hc' => withLR_invSAt hT hc hL (hs.invS c hc'),
    fun i b hb => by unfold abit abits; dsimp only; exact hBc _ _ hb, hs.clauseEmpty, hs.incons, hs.watching, hs.imp.congr rfl rfl rfl rfl, hs.marks, hs.ll,
    ⟨withLR_actF hL hs.act.core, hs.act.db, hs.act.dec.of_vals rfl rfl,
      hs.act.units.mono rfl rfl rfl rfl rfl (fun _ => rfl) hroots, hs.act.ext⟩, hs.x.congr (s := s) rfl rfl rfl, hs.levelsEmpty, hs.shrinkEmpty, hs.anaEmpty,
    hs.cap.mono (SzMono.of_eq rfl rfl hLs hRs hBs rfl rfl rfl rfl rfl rfl) rfl⟩,
    IrrMono.mk' (fun d hd => Or.inr ⟨d, hd, fun x hx => hx⟩) hroots, ⟨rfl, rfl, rfl⟩⟩

end

end Solver
end LeanKissat
