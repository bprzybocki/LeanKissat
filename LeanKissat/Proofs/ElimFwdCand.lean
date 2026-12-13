import LeanKissat.Proofs.ElimFwdAll

/-!
# Forward subsumption: the candidates (`find_forward_subsumption_candidates`)

Clearing the `subsume` bit of a clause changes only its header word (`DI.arenaHdr`); satisfied
candidates are removed; the candidates are distinct live irredundant clauses.
-/

namespace LeanKissat
namespace Solver

section Cand
variable {Φ : (Nat → Bool) → Prop}

/-- An arena with the same clauses (layout, sizes, literals, garbage and redundancy). -/
theorem DI.arenaHdr {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {A : Arena}
    (hlay : A.Layout) (hch : A.chain 0 A.sizeWards = t.arena.chain 0 t.arena.sizeWards)
    (hx : ∀ x ∈ t.arena.chain 0 t.arena.sizeWards, A.size x = t.arena.size x ∧ A.litsL x = t.arena.litsL x ∧
      A.garbage x = t.arena.garbage x ∧ A.redundant x = t.arena.redundant x)
    (hrs : ∀ x ∈ t.arena.chain 0 t.arena.sizeWards, A.reason x = t.arena.reason x) :
    DI Φ S P conn { t with arena := A } := by
  generalize hu : ({ t with arena := A } : Solver) = u
  have hua : u.arena = A := by rw [← hu]
  have hsh : u = { t with arena := u.arena } := by rw [← hu]
  have hrefs : u.refsL = t.refsL := by unfold refsL; rw [hua, hch]
  have hasg : u.asg = t.asg := by rw [hsh]
  have hv : u.vars = t.vars := by rw [hsh]
  have hwt : u.watches = t.watches := by rw [hsh]
  have hfl : u.flags = t.flags := by rw [hsh]
  have hT : ∀ y, u.IsTrue y ↔ t.IsTrue y := fun y => by unfold IsTrue; rw [hasg]
  have hF : ∀ y, u.IsFalse y ↔ t.IsFalse y := fun y => by unfold IsFalse; rw [hasg]
  have hTr : u.trailL = t.trailL := by unfold trailL; rw [hasg]
  have hO : ∀ x ∈ t.refsL, u.arena.garbage x = t.arena.garbage x ∧ u.arena.redundant x = t.arena.redundant x ∧
      u.clauseL x = t.clauseL x ∧ u.arena.size x = t.arena.size x := by
    intro x hx'
    obtain ⟨e1, e2, e3, e4⟩ := hx x hx'
    exact ⟨by rw [hua]; exact e3, by rw [hua]; exact e4, by rw [clauseL_eq_litsL, clauseL_eq_litsL, hua, e2],
      by rw [hua, e1]⟩
  have hlive : ∀ x, u.LiveRef x ↔ t.LiveRef x := by
    intro x
    constructor
    · intro ⟨h1, h2⟩; rw [hrefs] at h1; exact ⟨h1, by rw [← (hO x h1).1]; exact h2⟩
    · intro ⟨h1, h2⟩; exact ⟨by rw [hrefs]; exact h1, by rw [(hO x h1).1]; exact h2⟩
  have hshd : SearchInv Φ (dsh u) := by
    have hlu : u.arena.Layout := by rw [hua]; exact hlay
    refine searchInv_sh_congr h.shd h.level (by rw [hsh]; rfl) (gAll_spec _ hlu).2.1 (sh_noLive (s := u) hlu) ?_
    show (gAll u.arena).chain 0 (gAll u.arena).sizeWards = (gAll t.arena).chain 0 (gAll t.arena).sizeWards
    rw [(gAll_spec _ hlu).2.2.1, (gAll_spec _ h.lay).2.2.1, hua, hch]
  have hTR : TRel (bv t) (bv u) := by
    refine TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y (by
        unfold RootTrue IsTrue lvl at hy ⊢; show _ ∧ _; rw [show (bv u).asg = t.asg from hasg]; exact hy)⟩)
      (by rw [hsh]; rfl) (by rw [hsh]; rfl) (by rw [hsh]; rfl)
    rcases hd with ⟨x, hx', hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · obtain ⟨-, k2, k3, -⟩ := hO x hx'.1
      have := hτ.irr ((bv u).clauseL x) (Or.inl ⟨x, (hlive x).mpr hx', by
        show u.arena.redundant x = false; rw [k2]; exact hred, rfl⟩)
      have e' : (bv u).clauseL x = t.clauseL x := k3
      rw [e'] at this; exact this
    · refine hτ.irr [a, b] (Or.inr ⟨a, b, ?_, rfl⟩)
      unfold BinWatched entries watchesOf at hab ⊢
      show WEntry.bin b ∈ parseWatches ((u.watches.map binOnly)[a.toNat]!).data.toList
      rw [hwt]; exact hab
  refine ⟨hshd, by rw [hua]; exact hlay, by rw [hsh]; exact h.level, by rw [hsh]; exact h.incons,
    by rw [hsh]; exact h.dense, by rw [hsh]; exact h.p0, fun e => by rw [hsh]; exact h.pconn e,
    fun l hl w hw hb => ?_, fun l hl => by unfold watchesOf; rw [hwt]; rw [hv] at hl; exact h.hiw l hl,
    fun x hx' => ?_, fun x hx' => ?_, fun x hx' hrd y hy => ?_, fun x hx' y hy => ?_, fun e x hx' hrd y hy => ?_,
    fun x hx' hrd => ?_, fun x hx' hrd => ?_, h.cov.trans hTR, fun x hx' hrd => ?_,
    h.fr.mono (t := u) (by rw [hsh]) (fun r hr => ⟨(hlive r).mp hr, (hO r ((hlive r).mp hr).1).2.1⟩), fun x hx' => ?_,
    fun a b hab => h.btaut a b (by unfold DBin watchesOf at hab ⊢; rw [hwt] at hab; exact hab),
    h.rclr.mono (fun x hx => ⟨(hlive x).mp hx, by rw [hua]; exact hrs x ((hlive x).mp hx).1⟩)⟩
  · rw [hv] at hl
    have hw' : w ∈ (t.watchesOf l).data.toList := by unfold watchesOf at hw ⊢; rw [← hwt]; exact hw
    obtain ⟨o1, o2, o3⟩ := h.occ l hl w hw' hb
    obtain ⟨k1, k2, k3, -⟩ := hO _ o1
    exact ⟨by rw [hrefs]; exact o1, by rw [k2]; exact o2, fun hg => by rw [k3]; exact o3 (by rw [← k1]; exact hg)⟩
  · have hx := (hlive x).mp hx'
    obtain ⟨-, -, k3, k4⟩ := hO x hx.1
    obtain ⟨a1, a2, a3⟩ := h.live x hx
    exact ⟨by rw [k4]; exact a1, by rw [k3]; exact a2, fun y hy => by
      rw [k3] at hy; unfold ValidLit; rw [hv]; exact a3 y hy⟩
  · have hx := (hlive x).mp hx'
    rw [(hO x hx.1).2.2.1]; exact h.db x hx
  · have hx := (hlive x).mp hx'
    obtain ⟨-, k2, k3, -⟩ := hO x hx.1
    rw [k3] at hy; rw [k2] at hrd; rw [hfl, hasg]; exact h.act x hx hrd y hy
  · have hx := (hlive x).mp hx'
    rw [(hO x hx.1).2.2.1] at hy; rw [hfl, hasg]; exact h.ract x hx y hy
  · have hx := (hlive x).mp hx'
    obtain ⟨-, k2, k3, -⟩ := hO x hx.1
    rw [k3] at hy; rw [k2] at hrd; unfold watchesOf; rw [hwt]; exact h.conn e x hx hrd y hy
  · have hx := (hlive x).mp hx'
    obtain ⟨-, k2, k3, -⟩ := hO x hx.1
    rw [k2] at hrd
    exact DGood.congr hasg k3 (h.good x hx hrd)
  · have hx := (hlive x).mp hx'
    obtain ⟨-, k2, k3, k4⟩ := hO x hx.1
    rw [k2] at hrd
    have h3' := (h.live x hx).1
    have hlits : u.arena.litsL x = t.arena.litsL x := by
      rw [← clauseL_eq_litsL, ← clauseL_eq_litsL]; exact k3
    have e0 : u.arena.lit x 0 = t.arena.lit x 0 := lit_eq_of_litsL_eq hlits (by rw [k4]; omega)
    have e1 : u.arena.lit x 1 = t.arena.lit x 1 := lit_eq_of_litsL_eq hlits (by rw [k4]; omega)
    have hFF : ∀ y, FF u y ↔ FF t y := fun y => by unfold FF; rw [hF, hTr]
    rcases h.red x hx hrd with ⟨y, hy, hyt⟩ | hnff
    · exact Or.inl ⟨y, by rw [k3]; exact hy, (hT y).mpr hyt⟩
    · right
      rw [e0, e1, hFF, hFF]; exact hnff
  · exact h.li.mono (t := u) (by rw [hsh]) (fun r hr => ⟨(hlive r).mp hr, (hO r ((hlive r).mp hr).1).2.1⟩) x hx' hrd
  · have hx := (hlive x).mp hx'
    rw [(hO x hx.1).2.2.1]; exact h.taut x hx

/-! ### Clearing the `subsume` bit -/

theorem subsume_clear_bits (w : UInt32) :
    ((w &&& ~~~ClauseHeader.subsumeBit) &&& ClauseHeader.garbageBit != 0) = (w &&& ClauseHeader.garbageBit != 0) ∧
    ((w &&& ~~~ClauseHeader.subsumeBit) &&& ClauseHeader.redundantBit != 0) = (w &&& ClauseHeader.redundantBit != 0) ∧
    ((w &&& ~~~ClauseHeader.subsumeBit) &&& ClauseHeader.shrunkenBit != 0) = (w &&& ClauseHeader.shrunkenBit != 0) := by
  simp only [ClauseHeader.subsumeBit, ClauseHeader.garbageBit, ClauseHeader.redundantBit, ClauseHeader.shrunkenBit]
  have k : ∀ (x y : UInt32), (x = 0 ↔ y = 0) → (x != 0) = (y != 0) := by
    intro x y h; cases h1 : (x != 0) <;> cases h2 : (y != 0) <;> simp_all
  exact ⟨k _ _ (by constructor <;> intro h <;> bv_k), k _ _ (by constructor <;> intro h <;> bv_k),
    k _ _ (by constructor <;> intro h <;> bv_k)⟩

theorem setSubsume_hdr {a : Arena} (hl : a.Layout) {c : Ref} (hc : c ∈ a.chain 0 a.sizeWards) :
    (a.setSubsume c false).Layout ∧
    (a.setSubsume c false).chain 0 (a.setSubsume c false).sizeWards = a.chain 0 a.sizeWards ∧
    ∀ x ∈ a.chain 0 a.sizeWards, (a.setSubsume c false).size x = a.size x ∧
      (a.setSubsume c false).litsL x = a.litsL x ∧ (a.setSubsume c false).garbage x = a.garbage x ∧
      (a.setSubsume c false).redundant x = a.redundant x ∧ (x ≠ c → (a.setSubsume c false).word0 x = a.word0 x) ∧
      (a.setSubsume c false).reason x = a.reason x := by
  have hw : (a.setSubsume c false).words.size = a.words.size := by
    simp [Arena.setSubsume, Arena.setFlag, Arena.setWord0]
  have hget : ∀ j, j ≠ Arena.base c → (a.setSubsume c false).words.get! j = a.words.get! j := by
    intro j hj
    unfold Arena.setSubsume Arena.setFlag Arena.setWord0
    simp only [Bool.false_eq_true, ite_false]
    rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hj)]
  have hb : Arena.base c < a.words.size := by
    have := hl.mem_bounds hc; have := hl.mult4; have := Arena.wardsOfClause_pos (a.ext c)
    unfold Arena.base; omega
  have hw0 : (a.setSubsume c false).word0 c = a.word0 c &&& ~~~ClauseHeader.subsumeBit := by
    unfold Arena.setSubsume Arena.setFlag
    simp only [Bool.false_eq_true, ite_false]
    rw [Arena.word0_setWord0 _ _ _ hb]
  have hoth : ∀ x ∈ a.chain 0 a.sizeWards, x ≠ c → (a.setSubsume c false).word0 x = a.word0 x := by
    intro x hx hne
    exact hget _ (Arena.header_ne hl hx hc |>.2.2.2 hne)
  have hflag : ∀ x ∈ a.chain 0 a.sizeWards, ∀ bit, (bit = ClauseHeader.garbageBit ∨ bit = ClauseHeader.redundantBit ∨
      bit = ClauseHeader.shrunkenBit) → (a.setSubsume c false).flag x bit = a.flag x bit := by
    intro x hx bit hbit
    by_cases e : x = c
    · subst e
      unfold Arena.flag; rw [hw0]
      obtain ⟨b1, b2, b3⟩ := subsume_clear_bits (a.word0 x)
      rcases hbit with rfl | rfl | rfl
      · exact b1
      · exact b2
      · exact b3
    · exact Arena.flag_eq_of_word0 (hoth x hx e) _
  obtain ⟨hch, hlay⟩ := Arena.chain_of_hdr hl hw (fun j hj => hget j (hj c hc))
    (fun x hx => hflag x hx _ (Or.inr (Or.inr rfl)))
  refine ⟨hlay, hch, fun x hx => ⟨?_, ?_, hflag x hx _ (Or.inl rfl), hflag x hx _ (Or.inr (Or.inl rfl)), hoth x hx, ?_⟩⟩
  rotate_left 2
  · exact Arena.setFlag_reason _ _ (by simp only [ClauseHeader.subsumeBit, ClauseHeader.reasonBit]; decide) _ x
  · exact hget _ (fun e => (Arena.header_ne hl hc hx).2.1 e.symm)
  · unfold Arena.litsL
    have hs : (a.setSubsume c false).size x = a.size x := hget _ (fun e => (Arena.header_ne hl hc hx).2.1 e.symm)
    rw [hs]
    apply List.map_congr_left
    intro k hk
    simp at hk
    exact hget _ (fun e => (Arena.header_ne hl hc hx).2.2.1 k hk e.symm)

/-! ### The candidate loop -/

theorem candScan_none (s : Solver) (hc : s.Core) (c : Ref) : ∀ (i subsume : Nat), s.candScan c i subsume = none →
    ∃ y ∈ s.clauseL c, s.IsTrue y := by
  intro i subsume
  fun_induction s.candScan c i subsume with
  | case1 i sub hi lit hp => intro _; exact ⟨lit, lit_mem_clauseL' hi, (vPos_value hc lit).mp hp⟩
  | case2 i sub hi lit sub' hp ih => exact ih
  | case3 i sub hi => intro e; simp at e

/-- The result of the candidate loop. -/
structure FCLOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (s : Solver) (R : Solver × Array Ref) :
    Prop where
  di : DI Φ S P false R.1
  nw : ∀ r, ¬ Watched R.1 r
  key : FKey R.1 = FKey s
  nd : R.2.toList.Nodup
  live : ∀ r ∈ R.2.toList, R.1.LiveRef r ∧ R.1.arena.redundant r = false

theorem candLoop_spec {S : Solver → Prop} {P : Nat} (last : Ref) (clslim : Nat) :
    ∀ (cs : List Ref) (s : Solver) (cands : Array Ref) (done : List Ref), done ++ cs = s.refsL →
      DI Φ S P false s → (∀ r, ¬ Watched s r) → cands.toList.Nodup →
      (∀ r ∈ cands.toList, r ∈ done ∧ s.LiveRef r ∧ s.arena.redundant r = false) →
      FCLOut Φ S P s (candLoop last clslim cs s cands) := by
  intro cs
  induction cs with
  | nil => intro s cands done _ D hw hnd hl; exact ⟨D, hw, rfl, hnd, fun r hr => (hl r hr).2⟩
  | cons c cs ih =>
    intro s cands done hsp D hw hnd hl
    have hlay := D.lay
    have hrnd : s.refsL.Nodup := (Arena.layoutFrom_iff.mp hlay.chain).nodup
    have hcr : c ∈ s.refsL := by rw [← hsp]; simp
    have hcd : c ∉ done := by
      intro hm; rw [← hsp] at hrnd
      exact (List.nodup_append.mp hrnd).2.2 c hm c (by simp) rfl
    have hsp' : (done ++ [c]) ++ cs = s.refsL := by rw [← hsp]; simp
    have hl' : ∀ r ∈ cands.toList, r ∈ done ++ [c] ∧ s.LiveRef r ∧ s.arena.redundant r = false :=
      fun r hr => ⟨List.mem_append_left _ (hl r hr).1, (hl r hr).2⟩
    unfold candLoop
    split
    · exact ⟨D, hw, rfl, hnd, fun r hr => (hl r hr).2⟩
    split
    · exact ih s cands (done ++ [c]) hsp' D hw hnd hl'
    -- clearing the `subsume` bit
    rename_i hg
    obtain ⟨H1, H2, H3⟩ := setSubsume_hdr hlay hcr
    have key : ∀ s1 : Solver, s1 = { s with arena := s.arena.setSubsume c false } →
        FCLOut Φ S P s (if s1.arena.redundant c = true then candLoop last clslim cs s1 cands
          else if (s1.arena.size c).toNat > clslim then candLoop last clslim cs s1 cands
          else match s1.candScan c 0 0 with
            | none => candLoop last clslim cs (s1.markClauseAsGarbage c) cands
            | some subsume =>
              if subsume < 2 then candLoop last clslim cs s1 cands else candLoop last clslim cs s1 (cands.push c)) := by
      intro s1 hs1
      have D1 : DI Φ S P false s1 := by
        rw [hs1]
        exact D.arenaHdr H1 H2 (fun x hx => ⟨(H3 x hx).1, (H3 x hx).2.1, (H3 x hx).2.2.1, (H3 x hx).2.2.2.1⟩)
          (fun x hx => (H3 x hx).2.2.2.2.2)
      have hs1a : s1.arena = s.arena.setSubsume c false := by rw [hs1]
      have hr1 : s1.refsL = s.refsL := by unfold refsL; rw [hs1a, H2]
      have hw1 : ∀ r, ¬ Watched s1 r := fun r h => hw r (by rw [hs1] at h; exact h)
      have hl1 : ∀ r ∈ cands.toList, r ∈ done ++ [c] ∧ s1.LiveRef r ∧ s1.arena.redundant r = false := by
        intro r hr
        obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hl' r hr
        obtain ⟨-, -, e3, e4, -⟩ := H3 r h2
        exact ⟨h1, ⟨by rw [hr1]; exact h2, by rw [hs1a, e3]; exact h3⟩, by rw [hs1a, e4]; exact h4⟩
      have hsp1 : (done ++ [c]) ++ cs = s1.refsL := by rw [hr1]; exact hsp'
      have hk1 : FKey s1 = FKey s := by rw [hs1]; rfl
      have hg1 : s1.arena.garbage c = false := by
        rw [hs1a, (H3 c hcr).2.2.1]; simpa using hg
      have hc1 : c ∈ s1.refsL := by rw [hr1]; exact hcr
      have lift : ∀ t, FCLOut Φ S P s1 t → FCLOut Φ S P s t := fun t h => ⟨h.di, h.nw, h.key.trans hk1, h.nd, h.live⟩
      split
      · exact lift _ (ih s1 cands (done ++ [c]) hsp1 D1 hw1 hnd hl1)
      rename_i hred
      split
      · exact lift _ (ih s1 cands (done ++ [c]) hsp1 D1 hw1 hnd hl1)
      split
      · rename_i hsc
        have hsat := candScan_none s1 D1.core c 0 0 hsc
        have D2 := D1.garbageSat hc1 hsat
        obtain ⟨-, m2, m3, -⟩ := markClauseAsGarbage_lf s1 c
        obtain ⟨G, -, hoth⟩ := setGarbage_gset D1.lay hc1
        have hr2 : (s1.markClauseAsGarbage c).refsL = s1.refsL := by unfold refsL; rw [m2]; exact G.chain D1.lay
        have hl2 : ∀ r ∈ cands.toList, r ∈ done ++ [c] ∧ (s1.markClauseAsGarbage c).LiveRef r ∧
            (s1.markClauseAsGarbage c).arena.redundant r = false := by
          intro r hr
          obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hl1 r hr
          have hne : r ≠ c := fun e => hcd (by rw [← e]; exact (hl r hr).1)
          exact ⟨h1, ⟨by rw [hr2]; exact h2, by rw [m2, garbage_of_word0 (hoth r h2 hne)]; exact h3⟩,
            by rw [m2, (G.flags h2).1]; exact h4⟩
        have R := ih (s1.markClauseAsGarbage c) cands (done ++ [c]) (by rw [hr2]; exact hsp1) D2
          (fun r h => hw1 r (by unfold Watched watchesOf at h ⊢; rw [m3] at h; exact h)) hnd hl2
        exact ⟨R.di, R.nw, R.key.trans ((mcg_fkey s1 c).trans hk1), R.nd, R.live⟩
      · split
        · exact lift _ (ih s1 cands (done ++ [c]) hsp1 D1 hw1 hnd hl1)
        · have hcn : c ∉ cands.toList := fun h => hcd (hl c h).1
          refine lift _ (ih s1 (cands.push c) (done ++ [c]) hsp1 D1 hw1 ?_ (fun r hr => ?_))
          · rw [Array.toList_push]
            exact List.nodup_append.mpr ⟨hnd, (by simp), fun a ha b hb e => by
              simp at hb; subst hb; subst e; exact hcn ha⟩
          · rw [Array.toList_push] at hr
            rcases List.mem_append.mp hr with hr | hr
            · exact hl1 r hr
            · simp at hr; subst hr
              exact ⟨by simp, ⟨hc1, hg1⟩, by simpa using hred⟩
    exact key _ rfl

end Cand

end Solver
end LeanKissat
