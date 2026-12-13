import LeanKissat.Proofs.LearnRef
import LeanKissat.Proofs.Loop

/-!
# Eager subsumption of recently learned clauses (`eagersubsume`)

`eagerly_subsume_last_learned` marks as garbage recent redundant clauses that the new learned
clause subsumes. The new clause contains its asserting literal, so does every subsumed clause; such
a clause is no reason (the asserting literal is true, and the new clause, the only clause that can
be its reason, is not larger than itself).
-/

namespace LeanKissat
namespace Solver
open Arena

/-! ### Setting garbage bits -/

theorem garbageBit_or_flags (w : UInt32) :
    ((w ||| ClauseHeader.garbageBit) &&& ClauseHeader.redundantBit != 0) = (w &&& ClauseHeader.redundantBit != 0) ∧
    ((w ||| ClauseHeader.garbageBit) &&& ClauseHeader.shrunkenBit != 0) = (w &&& ClauseHeader.shrunkenBit != 0) ∧
    ((w ||| ClauseHeader.garbageBit) &&& ClauseHeader.garbageBit != 0) = true := by
  simp only [ClauseHeader.shrunkenBit, ClauseHeader.redundantBit, ClauseHeader.garbageBit]
  have k : ∀ (x y : UInt32), (x = 0 ↔ y = 0) → (x != 0) = (y != 0) := by
    intro x y h; cases h1 : (x != 0) <;> cases h2 : (y != 0) <;> simp_all
  refine ⟨k _ _ (by constructor <;> intro h <;> bv_k), k _ _ (by constructor <;> intro h <;> bv_k), ?_⟩
  have : (w ||| ((1 : UInt32) <<< 19)) &&& ((1 : UInt32) <<< 19) = (1 : UInt32) <<< 19 := by bv_k
  rw [this]; decide

/-- `b` is `a` with garbage bits set on some clauses. -/
structure GSet (a b : Arena) : Prop where
  wsize : b.words.size = a.words.size
  other : ∀ j, (∀ x ∈ a.chain 0 a.sizeWards, j ≠ base x) → b.words.get! j = a.words.get! j
  hdr : ∀ x ∈ a.chain 0 a.sizeWards, b.word0 x = a.word0 x ∨ b.word0 x = a.word0 x ||| ClauseHeader.garbageBit

section GS
variable {a b : Arena}

theorem GSet.flags (h : GSet a b) {x : Ref} (hx : x ∈ a.chain 0 a.sizeWards) :
    b.redundant x = a.redundant x ∧ b.shrunken x = a.shrunken x ∧ (a.garbage x = true → b.garbage x = true) := by
  unfold redundant shrunken garbage flag
  rcases h.hdr x hx with e | e
  · rw [e]; exact ⟨rfl, rfl, id⟩
  · obtain ⟨f1, f2, f3⟩ := garbageBit_or_flags (a.word0 x)
    rw [e, f1, f2, f3]
    exact ⟨rfl, rfl, fun _ => rfl⟩

theorem garbageBit_or_reason (w : UInt32) :
    ((w ||| ClauseHeader.garbageBit) &&& ClauseHeader.reasonBit != 0) = (w &&& ClauseHeader.reasonBit != 0) := by
  simp only [ClauseHeader.reasonBit, ClauseHeader.garbageBit]
  have k : ∀ (x y : UInt32), (x = 0 ↔ y = 0) → (x != 0) = (y != 0) := by
    intro x y h; cases h1 : (x != 0) <;> cases h2 : (y != 0) <;> simp_all
  exact k _ _ (by constructor <;> intro h <;> bv_k)

theorem GSet.reason (h : GSet a b) {x : Ref} (hx : x ∈ a.chain 0 a.sizeWards) : b.reason x = a.reason x := by
  unfold Arena.reason Arena.flag
  rcases h.hdr x hx with e | e
  · rw [e]
  · rw [e, garbageBit_or_reason]

theorem GSet.size (h : GSet a b) (hl : a.Layout) {x : Ref} (hx : x ∈ a.chain 0 a.sizeWards) :
    b.size x = a.size x ∧ b.searched x = a.searched x ∧ b.litsL x = a.litsL x := by
  have hne : ∀ y ∈ a.chain 0 a.sizeWards, base y ≠ base x + 1 ∧ base y ≠ base x + 2 ∧
      (∀ k, k < (a.size x).toNat → base y ≠ litPos x k) ∧ (y ≠ x → base y ≠ base x) :=
    fun y hy => header_ne hl hy hx
  have hs : b.size x = a.size x := h.other _ (fun y hy => Ne.symm (hne y hy).2.1)
  refine ⟨hs, h.other _ (fun y hy => Ne.symm (hne y hy).1), ?_⟩
  unfold litsL; rw [hs]
  apply List.map_congr_left; intro k hk; simp at hk
  exact h.other _ (fun y hy => Ne.symm ((hne y hy).2.2.1 k hk))

theorem GSet.chain (h : GSet a b) (hl : a.Layout) : b.chain 0 b.sizeWards = a.chain 0 a.sizeWards :=
  (chain_of_hdr hl h.wsize h.other (fun _ hx => (h.flags hx).2.1)).1

theorem GSet.layout (h : GSet a b) (hl : a.Layout) : b.Layout :=
  (chain_of_hdr hl h.wsize h.other (fun _ hx => (h.flags hx).2.1)).2

theorem GSet.ext (h : GSet a b) (hl : a.Layout) : ∀ x ∈ a.chain 0 a.sizeWards, b.ext x = a.ext x ∧ b.TermOK x :=
  ext_of_hdr hl h.other (fun _ hx => (h.flags hx).2.1)

theorem setGarbage_gset (hl : a.Layout) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards) :
    GSet a (a.setGarbage r true) ∧ (a.setGarbage r true).garbage r = true ∧
    ∀ x ∈ a.chain 0 a.sizeWards, x ≠ r → (a.setGarbage r true).word0 x = a.word0 x := by
  have hb := hl.mem_bounds hr
  have hm := hl.mult4
  have hw := wardsOfClause_pos (a.ext r)
  have hget : ∀ j, (a.setGarbage r true).words.get! j = if base r = j then a.word0 r ||| ClauseHeader.garbageBit
      else a.words.get! j := by
    intro j
    show (a.words.set! (base r) (if true = true then a.word0 r ||| _ else _)).get! j = _
    rw [U32Vec.get!_set!]
    by_cases e : base r = j
    · rw [ite_eq_left ⟨e, by rw [← e]; unfold base; omega⟩, ite_eq_left e]; rfl
    · rw [ite_eq_right (fun h => e h.1), ite_eq_right e]
  have hw0 : (a.setGarbage r true).word0 r = a.word0 r ||| ClauseHeader.garbageBit := by
    unfold word0; rw [hget, ite_eq_left rfl]; rfl
  refine ⟨⟨by simp [setGarbage, setFlag, setWord0], fun j hj => ?_, fun x hx => ?_⟩, ?_, fun x hx hne => ?_⟩
  · rw [hget, ite_eq_right (fun e => hj r hr e.symm)]
  · by_cases e : x = r
    · subst e; right; exact hw0
    · left; unfold word0; rw [hget, ite_eq_right ((header_ne hl hr hx).2.2.2 (Ne.symm e))]
  · unfold garbage flag; rw [hw0]; exact (garbageBit_or_flags _).2.2
  · unfold word0; rw [hget, ite_eq_right ((header_ne hl hr hx).2.2.2 (Ne.symm hne))]

end GS

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem markClauseAsGarbage_red_eq (s : Solver) (r : Ref) (hred : s.arena.redundant r = true) :
    s.markClauseAsGarbage r = { s with stats := (s.decClause true false).stats, arena := s.arena.setGarbage r true } := by
  unfold markClauseAsGarbage decClause
  rw [hred]
  rfl

/-- Marking clauses garbage keeps the database facts. -/
theorem XInv0.of_gset {s t : Solver} (hl : s.arena.Layout) (G : GSet s.arena t.arena) (hw : t.watches = s.watches)
    (hli : LKey t = LKey s) (hx : XInv0 s) : XInv0 t := by
  have hch := G.chain hl
  have hlive : ∀ r, t.LiveRef r → s.LiveRef r := fun r ⟨h1, h2⟩ => by
    have h1' : r ∈ s.arena.chain 0 s.arena.sizeWards := by unfold refsL at h1; rw [hch] at h1; exact h1
    refine ⟨h1', ?_⟩
    cases e : s.arena.garbage r
    · rfl
    · have := (G.flags h1').2.2 e; rw [h2] at this; exact absurd this (by simp)
  have hL : LiveSub s t := fun r hr => ⟨hlive r hr, (G.flags (hlive r hr).1).1⟩
  have hsz : ∀ x ∈ s.refsL, x ∈ t.refsL := fun x hx => by unfold refsL at *; rw [hch]; exact hx
  refine ⟨hx.li.mono (LKey.li hli) hL, hx.fr.mono (LKey.fr hli) hL hsz, fun r hr => ?_, fun a b hab => hx.btaut a b ?_⟩
  · have hr' := hlive r hr
    have e : t.clauseL r = s.clauseL r := (G.size hl hr'.1).2.2
    rw [e]; exact hx.taut r hr'
  · unfold BinWatched entries watchesOf at hab ⊢; rw [← hw]; exact hab

/-- Marking clauses garbage keeps the live clauses' reason bits. -/
theorem RClr.of_gset {s t : Solver} (hl : s.arena.Layout) (G : GSet s.arena t.arena) (hx : RClr s) : RClr t := by
  have hch := G.chain hl
  refine hx.mono (fun r ⟨h1, h2⟩ => ?_)
  have h1' : r ∈ s.arena.chain 0 s.arena.sizeWards := by unfold refsL at h1; rw [hch] at h1; exact h1
  refine ⟨⟨h1', ?_⟩, G.reason h1'⟩
  cases e : s.arena.garbage r
  · rfl
  · have := (G.flags h1').2.2 e; rw [h2] at this; exact absurd this (by simp)

theorem XInv.of_gset {s t : Solver} (hl : s.arena.Layout) (G : GSet s.arena t.arena) (hw : t.watches = s.watches)
    (hli : LKey t = LKey s) (hx : XInv s) : XInv t :=
  (XInv0.of_gset hl G hw hli hx.x0).x (hx.rclr.of_gset hl G)

/-- Marking a redundant clause that is no reason as garbage keeps the invariants. -/
theorem garbage_step {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (hinv : ∀ c, s.InDB c → s.InvS c)
    {r : Ref} (hr : r ∈ s.refsL) (hred : s.arena.redundant r = true)
    (hnr : ∀ l, s.IsTrue l → 0 < s.lvl l → s.binOf l = false → s.reasonOf l ≠ r) :
    SInv Φ (s.markClauseAsGarbage r) ∧ (∀ c, (s.markClauseAsGarbage r).InDB c → (s.markClauseAsGarbage r).InvS c) ∧
    IrrMono s (s.markClauseAsGarbage r) ∧ GSet s.arena (s.markClauseAsGarbage r).arena ∧
    (s.markClauseAsGarbage r).arena.garbage r = true ∧ (∀ c, (s.markClauseAsGarbage r).InDB c → s.InDB c) := by
  rw [markClauseAsGarbage_red_eq s r hred]
  generalize hst : (s.decClause true false).stats = st
  have hl := hs.layout
  obtain ⟨G, hg, hother⟩ := setGarbage_gset hl hr
  generalize hb : s.arena.setGarbage r true = b at G hg hother
  generalize ht : ({ s with stats := st, arena := b } : Solver) = t
  have tA : t.arena = b := by rw [← ht]
  have tAsg : t.asg = s.asg := by rw [← ht]
  have tW : t.watches = s.watches := by rw [← ht]
  have hch : t.refsL = s.refsL := by unfold refsL; rw [tA]; exact G.chain hl
  have hsz : ∀ x ∈ s.refsL, t.arena.size x = s.arena.size x ∧ t.arena.searched x = s.arena.searched x ∧
      t.arena.litsL x = s.arena.litsL x := by
    intro x hx; rw [tA]; exact G.size hl hx
  have hcl : ∀ x ∈ s.refsL, t.clauseL x = s.clauseL x := fun x hx => (hsz x hx).2.2
  have hgar : ∀ x ∈ s.refsL, t.arena.garbage x = false → s.arena.garbage x = false := by
    intro x hx h
    cases e : s.arena.garbage x
    · rfl
    · have := (G.flags hx).2.2 e; rw [← tA, h] at this; exact absurd this (by simp)
  have hlive : ∀ x, t.LiveRef x → s.LiveRef x := by
    intro x ⟨h1, h2⟩; rw [hch] at h1; exact ⟨h1, hgar x h1 h2⟩
  have hlive' : ∀ x, s.LiveRef x → x ≠ r → t.LiveRef x := by
    intro x ⟨h1, h2⟩ hne
    refine ⟨by rw [hch]; exact h1, ?_⟩
    unfold garbage flag at h2 ⊢; rw [tA, hother x h1 hne]; exact h2
  have eE : t.entries = s.entries := by funext l; simp [entries, watchesOf, tW]
  have eB : ∀ a b', t.BinWatched a b' ↔ s.BinWatched a b' := by intro a b'; simp [BinWatched, eE]
  have hlits : ∀ x ∈ s.refsL, ∀ k, k < (s.arena.size x).toNat → t.arena.lit x k = s.arena.lit x k := by
    intro x hx k hk
    exact lit_eq_of_litsL_eq (hsz x hx).2.2 (by rw [(hsz x hx).1]; exact hk)
  have hdb : ∀ c, t.InDB c → s.InDB c := by
    intro c hc
    rcases (inDB_iff _ c).mp hc with ⟨x, hx, rfl⟩ | ⟨a, b', hab, rfl⟩
    · have hx' := hlive x hx
      exact (inDB_iff _ _).mpr (Or.inl ⟨x, hx', (hsz x hx'.1).2.2⟩)
    · exact (inDB_iff _ _).mpr (Or.inr ⟨a, b', (eB a b').mp hab, rfl⟩)
  have hW := hs.ws
  have hws : t.WatchStruct := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [eE]; exact hW.binCnt,
      fun l hl => by rw [eE]; rw [show t.vars = s.vars by rw [← ht]] at hl; exact hW.high l hl⟩
    · intro l; simp only [watchesOf, tW]; exact hW.words l
    · intro l b' x hm
      rw [eE] at hm
      obtain ⟨h1, h2⟩ := hW.refOK l b' x hm
      refine ⟨by rw [hch]; exact h1, fun hg' => ?_⟩
      have hg0 := hgar x h1 hg'
      obtain ⟨h3, h4⟩ := h2 hg0
      have hsz3 := (hW.live x ⟨h1, hg0⟩).1
      have e0 : t.lit0 x = s.lit0 x := hlits x h1 0 (by omega)
      have e1 : t.lit1 x = s.lit1 x := hlits x h1 1 (by omega)
      rw [e0, e1, hcl x h1]; exact ⟨h3, h4⟩
    · intro x hx
      have hx' := hlive x hx
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hW.live x hx'
      obtain ⟨z1, z2, z3⟩ := hsz x hx'.1
      have e0 : t.lit0 x = s.lit0 x := hlits x hx'.1 0 (by omega)
      have e1 : t.lit1 x = s.lit1 x := hlits x hx'.1 1 (by omega)
      have z4 := hcl x hx'.1
      refine ⟨by rw [z1]; exact h1, by rw [z4]; exact h2, by rw [z2]; exact h3, by rw [z2, z1]; exact h4,
        by rw [eE, e0]; exact h5, by rw [eE, e1]; exact h6, fun y hy => ?_⟩
      rw [z4] at hy
      unfold ValidLit; rw [show t.vars = s.vars by rw [← ht]]; exact h7 y hy
    · intro a b' hab
      rw [eB] at hab
      unfold ValidLit; rw [show t.vars = s.vars by rw [← ht], eB]; exact hW.bin a b' hab
    · rw [show t.delayed = s.delayed by rw [← ht]]; exact hW.delayed
    · rw [tW, show t.vars = s.vars by rw [← ht]]; exact hW.watchesSize
    · rw [show t.vars = s.vars by rw [← ht]]; exact hW.varsBound
  have eR : t.reasonOf = s.reasonOf := by funext l; simp [reasonOf, reasonIdx, tAsg]
  have eBo : t.binOf = s.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, tAsg]
  have eT : t.IsTrue = s.IsTrue := by funext l; simp [IsTrue, tAsg]
  have eL : t.lvl = s.lvl := by funext l; simp [lvl, tAsg]
  have hreas : t.ReasonOK := by
    intro l htl hlv
    rw [eT] at htl; rw [eL] at hlv
    have hR := hs.reasons l htl hlv
    unfold ReasonAt at hR ⊢
    rw [eR, eBo]
    rcases hR with e | ⟨b1, b3⟩ | ⟨b1, b2, b3, b4, b6⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨b1, binAnte_congr tAsg b3⟩)
    · have hne : s.reasonOf l ≠ r := hnr l htl hlv b1
      refine Or.inr (Or.inr ⟨b1, hlive' _ b2 hne, by rw [hcl _ b2.1]; exact b3, fun x hx hxl => ?_,
        tight_congr tAsg (fun x hx => by rw [hcl _ b2.1]; exact hx) b6⟩)
      rw [hcl _ b2.1] at hx
      exact (ante_congr tAsg).mpr (b4 x hx hxl)
  have hsinv : SInv Φ t := by
    refine ⟨core_congr tAsg (by rw [← ht]) hs.core, ?_, hws, by rw [tA]; exact G.layout hl, hreas, ?_, ?_,
      fun c hc => hs.db c (hdb c hc), hs.binImp.congr tAsg⟩
    · exact levelOK_congr tAsg (by rw [← ht]) (by rw [← ht]) (by rw [← ht]) hs.levelOK (by rw [← ht]) (by rw [← ht]) (by rw [← ht])
    · rw [← ht]; exact hs.roots
    · rw [← ht]; exact hs.rsizes
  refine ⟨hsinv, fun c hc => ?_, ?_, by rw [tA]; exact G, by rw [tA]; exact hg, hdb⟩
  · have := hinv c (hdb c hc)
    unfold InvS at *
    rw [show t.propagate = s.propagate by rw [← ht]]
    exact (invSAt_congr tAsg (by rw [← ht]) _ c).mpr this
  · refine ⟨fun d hd => Or.inr ⟨d, ?_, fun _ h => Or.inl h⟩, fun l hl' => by
      unfold RootTrue at *; simp only [IsTrue, lvl, tAsg] at hl' ⊢; exact hl'⟩
    rcases hd with ⟨x, hx, hxr, rfl⟩ | ⟨a, b', hab, rfl⟩
    · have hne : x ≠ r := by intro e; rw [e, hred] at hxr; simp at hxr
      refine Or.inl ⟨x, hlive' x hx hne, ?_, (hcl x hx.1).symm⟩
      rw [tA, (G.flags hx.1).1]; exact hxr
    · exact Or.inr ⟨a, b', (eB a b').mpr hab, rfl⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem zero_ref {a : Arena} (hl : a.Layout) (h : a.redundant 0 = true) : (0 : Ref) ∈ a.chain 0 a.sizeWards := by
  by_cases hz : a.sizeWards = 0
  · exfalso
    have hw : a.words.size = 0 := by rw [hl.mult4, hz]
    have : a.word0 0 = 0 := by
      unfold word0; rw [U32Vec.get!_eq_view]
      have : a.words.view = [] := List.eq_nil_of_length_eq_zero (by simp [hw])
      rw [this]; rfl
    unfold redundant flag at h; rw [this] at h; simp at h
  · obtain ⟨n, hn⟩ : ∃ n, a.sizeWards = n + 1 := ⟨a.sizeWards - 1, by omega⟩
    rw [hn]; unfold chain
    rw [ite_eq_left (by simp; omega)]; exact List.mem_cons_self ..

/-- The counting loop of `eagerly_subsume_last_learned`: if `needed` reaches 0, at least `D` of the
  visited positions were marked. -/
theorem count_loop (mk : Nat → Bool) (D n : Nat) :
    (forIn (m := Id) [:n] (D, n) (fun j (st : Nat × Nat) =>
      if mk j = true then
        if (st.1 - 1 == 0) = true then pure (ForInStep.done (st.1 - 1, st.2))
        else if st.2 - 1 < st.1 - 1 then pure (ForInStep.done (st.1 - 1, st.2 - 1))
        else pure (ForInStep.yield (st.1 - 1, st.2 - 1))
      else if st.2 - 1 < st.1 then pure (ForInStep.done (st.1, st.2 - 1))
      else pure (ForInStep.yield (st.1, st.2 - 1)))).1 = 0 →
    D ≤ ((List.range n).filter (fun j => mk j)).length := by
  have mono : ∀ k, k ≤ n → ((List.range k).filter (fun j => mk j)).length ≤
      ((List.range n).filter (fun j => mk j)).length := by
    intro k hk
    apply List.Sublist.length_le
    apply List.Sublist.filter
    rw [show n = k + (n - k) by omega, List.range_add]
    exact List.sublist_append_left _ _
  generalize hF : (fun j (st : Nat × Nat) =>
      if mk j = true then
        if (st.1 - 1 == 0) = true then (pure (ForInStep.done (st.1 - 1, st.2)) : Id (ForInStep (Nat × Nat)))
        else if st.2 - 1 < st.1 - 1 then pure (ForInStep.done (st.1 - 1, st.2 - 1))
        else pure (ForInStep.yield (st.1 - 1, st.2 - 1))
      else if st.2 - 1 < st.1 then pure (ForInStep.done (st.1, st.2 - 1))
      else pure (ForInStep.yield (st.1, st.2 - 1))) = F
  obtain ⟨k, hk, hP⟩ := forIn_range_idx (fun j (st : Nat × Nat) =>
      D ≤ st.1 + ((List.range j).filter (fun j => mk j)).length) n F (by
      intro j st _ h
      simp only [List.range_succ, List.filter_append, List.length_append]
      rw [← hF]
      by_cases hm : mk j = true
      · simp only [hm, ite_true, List.filter_cons, List.filter_nil, List.length_singleton]
        split
        · show D ≤ st.1 - 1 + _; omega
        · split
          · show D ≤ st.1 - 1 + _; omega
          · show D ≤ st.1 - 1 + _; omega
      · have hm' : mk j = false := by simpa using hm
        simp only [hm', Bool.false_eq_true, ite_false, List.filter_cons, List.filter_nil, List.length_nil]
        split
        · show D ≤ st.1 + _; omega
        · show D ≤ st.1 + _; omega) (D, n) (by simp)
  intro h0
  rw [h0] at hP
  exact Nat.le_trans (by simpa using hP) (mono k hk)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- If at least `|D|` distinct literals of `L` are marked and the marks are on `D`, every
  literal of `D` (in particular `u`) occurs in `L`. -/
theorem mem_of_count {M : ByteArray} {D L : List Lit} {u : Lit} (hu : u ∈ D) (hD : D.Nodup) (hL : L.Nodup)
    (hM : ∀ j, M.get! j ≠ 0 → ∃ x ∈ D, j = x.toNat)
    (hcnt : D.length ≤ (L.filter (fun x => M.get! x.toNat != 0)).length) : u ∈ L := by
  apply Classical.byContradiction
  intro hn
  have hsub : L.filter (fun x => M.get! x.toNat != 0) ⊆ D.erase u := by
    intro x hx
    obtain ⟨hxL, hxm⟩ := List.mem_filter.mp hx
    obtain ⟨y, hy, hxy⟩ := hM _ (by simpa using hxm)
    have : x = y := UInt32.toNat_inj.mp hxy
    subst this
    exact (List.Nodup.mem_erase_iff hD).mpr ⟨fun e => hn (e ▸ hxL), hy⟩
  have h1 := List.Nodup.length_le_of_subset (hL.sublist List.filter_sublist) hsub
  rw [List.length_erase_of_mem hu] at h1
  have : 0 < D.length := List.length_pos_of_mem hu
  omega

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The facts kept by eager subsumption. -/
structure EOut (Φ : (Nat → Bool) → Prop) (t0 t : Solver) : Prop where
  inv : SInv Φ t
  invS : ∀ c, t.InDB c → t.InvS c
  mono : IrrMono t0 t
  asg : t.asg = t0.asg
  ana : anaSide t = anaSide t0
  marks : t.marks = t0.marks
  refs : t.refsL = t0.refsL
  ll : LLOK t
  fq : FQ t t0
  db : ∀ c, t.InDB c → t0.InDB c
  x : XInv t0 → XInv t

/-- The marking loop of `eagerly_subsume_last_learned`. -/
theorem markLoop_spec (t0 : Solver) :
    (forIn (m := Id) [:t0.clause.size] t0 (fun i (t : Solver) =>
      pure (ForInStep.yield { t with marks := t.marks.set! (t.clause.get! i).toNat 1 }))) =
      { t0 with marks := (forIn (m := Id) [:t0.clause.size] t0 (fun i (t : Solver) =>
        pure (ForInStep.yield { t with marks := t.marks.set! (t.clause.get! i).toNat 1 }))).marks } ∧
    (forIn (m := Id) [:t0.clause.size] t0 (fun i (t : Solver) =>
      pure (ForInStep.yield { t with marks := t.marks.set! (t.clause.get! i).toNat 1 }))).marks.size =
      t0.marks.size ∧
    ∀ j, (forIn (m := Id) [:t0.clause.size] t0 (fun i (t : Solver) =>
      pure (ForInStep.yield { t with marks := t.marks.set! (t.clause.get! i).toNat 1 }))).marks.get! j ≠
      t0.marks.get! j → ∃ k, k < t0.clause.size ∧ j = (t0.clause.get! k).toNat := by
  have := forIn_range_inv' (fun (t : Solver) => t = { t0 with marks := t.marks } ∧ t.marks.size = t0.marks.size ∧
      ∀ j, t.marks.get! j ≠ t0.marks.get! j → ∃ k, k < t0.clause.size ∧ j = (t0.clause.get! k).toNat)
    t0.clause.size (fun i (t : Solver) =>
      pure (ForInStep.yield { t with marks := t.marks.set! (t.clause.get! i).toNat 1 }))
    (by
      intro i t hi ⟨h1, h2, h3⟩
      have hc : t.clause = t0.clause := by rw [h1]
      refine ⟨by rw [h1]; rfl, by show (t.marks.set! _ 1).size = _; rw [ByteArray.size_set!']; exact h2,
        fun j hj => ?_⟩
      change (t.marks.set! (t.clause.get! i).toNat 1).get! j ≠ _ at hj
      by_cases e : (t.clause.get! i).toNat = j
      · exact ⟨i, hi, by rw [← e, hc]⟩
      · rw [ByteArray.get!_set!_ne _ _ _ _ e] at hj; exact h3 j hj)
    t0 ⟨rfl, rfl, fun j h => absurd rfl h⟩
  exact this

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The unmarking loop of `eagerly_subsume_last_learned`. -/
theorem unmarkLoop_spec (t2 : Solver) :
    let t3 := forIn (m := Id) [:t2.clause.size] t2 (fun i (t : Solver) =>
      pure (ForInStep.yield { t with marks := t.marks.set! (t.clause.get! i).toNat 0 }))
    t3 = { t2 with marks := t3.marks } ∧ t3.marks.size = t2.marks.size ∧
    ∀ j, ((∃ k, k < t2.clause.size ∧ j = (t2.clause.get! k).toNat) → t3.marks.get! j = 0) ∧
      ((¬ ∃ k, k < t2.clause.size ∧ j = (t2.clause.get! k).toNat) → t3.marks.get! j = t2.marks.get! j) := by
  intro t3
  exact forIn_range_all (fun n (t : Solver) => t = { t2 with marks := t.marks } ∧
      t.marks.size = t2.marks.size ∧
      ∀ j, ((∃ k, k < n ∧ j = (t2.clause.get! k).toNat) → t.marks.get! j = 0) ∧
        ((¬ ∃ k, k < n ∧ j = (t2.clause.get! k).toNat) → t.marks.get! j = t2.marks.get! j))
    t2.clause.size (fun i (t : Solver) =>
      pure (ForInStep.yield { t with marks := t.marks.set! (t.clause.get! i).toNat 0 }))
    (by
      intro i t hi ⟨h1, h2, h3⟩
      have hc : t.clause = t2.clause := by rw [h1]
      refine ⟨_, rfl, by rw [h1], by show (t.marks.set! _ 0).size = _; rw [ByteArray.size_set!']; exact h2,
        fun j => ⟨fun ⟨k, hk1, hk2⟩ => ?_, fun hn => ?_⟩⟩
      · show (t.marks.set! (t.clause.get! i).toNat 0).get! j = 0
        rw [hc]
        by_cases e : (t2.clause.get! i).toNat = j
        · subst e
          by_cases hs : (t2.clause.get! i).toNat < t.marks.size
          · rw [ByteArray.get!_set!_self _ _ _ hs]
          · rw [ByteArray.get!_set!, ite_eq_right (fun hc => hs hc.2), ByteArray.get!_oob _ _ hs]
        · rw [ByteArray.get!_set!_ne _ _ _ _ e]
          apply (h3 j).1
          refine ⟨k, ?_, hk2⟩
          rcases Nat.lt_or_ge k i with h | h
          · exact h
          · have : k = i := by omega
            subst this; exact absurd hk2.symm e
      · show (t.marks.set! (t.clause.get! i).toNat 0).get! j = _
        rw [hc]
        have e : (t2.clause.get! i).toNat ≠ j := fun e => hn ⟨i, by omega, e.symm⟩
        rw [ByteArray.get!_set!_ne _ _ _ _ e]
        exact (h3 j).2 (fun ⟨k, hk1, hk2⟩ => hn ⟨k, by omega, hk2⟩))
    t2 ⟨rfl, rfl, fun j => ⟨fun ⟨_, hk, _⟩ => absurd hk (by omega), fun _ => rfl⟩⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem insertLastLearned_eq (s : Solver) (r : Ref) :
    s.insertLastLearned r = { s with lastLearned := (s.insertLastLearned r).lastLearned } := by
  unfold insertLastLearned; rfl

theorem flushLastLearned_eq (s : Solver) :
    s.flushLastLearned = { s with lastLearned := s.flushLastLearned.lastLearned } := by
  unfold flushLastLearned; rfl

theorem insertLastLearned_llok {s : Solver} {r : Ref} (hr : r ∈ s.refsL) (h : LLOK s) :
    LLOK (s.insertLastLearned r) := by
  have hrefs : (s.insertLastLearned r).refsL = s.refsL := by rw [insertLastLearned_eq]; rfl
  unfold LLOK; rw [hrefs]
  have key : ∀ x : Array Ref × Ref, x = forIn (m := Id) [:s.options.eagersubsume] (s.lastLearned, r)
      (fun i (st : Array Ref × Ref) => pure (ForInStep.yield (st.1.set! i st.2, st.1[i]!))) →
      x.1.size = s.lastLearned.size ∧ ∀ i, i < x.1.size → x.1[i]! ≠ INVALID_REF → x.1[i]! ∈ s.refsL := by
    intro x hx
    obtain ⟨h1, h2, _⟩ := forIn_range_all (fun k (st : Array Ref × Ref) => st.1.size = s.lastLearned.size ∧
        (∀ i, i < st.1.size → st.1[i]! ≠ INVALID_REF → st.1[i]! ∈ s.refsL) ∧
        (k < s.lastLearned.size → st.2 ≠ INVALID_REF → st.2 ∈ s.refsL))
      s.options.eagersubsume (fun i (st : Array Ref × Ref) => pure (ForInStep.yield (st.1.set! i st.2, st.1[i]!)))
      (by
        intro j st _ ⟨g1, g2, g3⟩
        refine ⟨_, rfl, by simp [g1], fun i hi hne => ?_, fun hj hne => ?_⟩
        · simp only [Array.size_set!] at hi
          show (st.1.set! j st.2)[i]! ∈ s.refsL
          have hne' : (st.1.set! j st.2)[i]! ≠ INVALID_REF := hne
          by_cases e : j = i
          · subst e
            rw [Array.getElem!_set!_self _ _ _ (by omega)] at hne' ⊢
            exact g3 (by rw [← g1]; exact hi) hne'
          · rw [Array.getElem!_set!_ne _ _ _ _ e] at hne' ⊢
            exact g2 i hi hne'
        · exact g2 j (by rw [g1]; omega) hne)
      (s.lastLearned, r) ⟨rfl, h, fun _ _ => hr⟩
    rw [hx]; exact ⟨h1, h2⟩
  have := key _ rfl
  unfold insertLastLearned
  exact this.2

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- All entries are clause references. -/
def AllRefs (s : Solver) (out : Array Ref) : Prop := ∀ x ∈ out, x ∈ s.refsL

theorem flushLastLearned_llok {s : Solver} (h : LLOK s) (h0 : (0 : Ref) ∈ s.refsL) :
    LLOK s.flushLastLearned := by
  have hrefs : s.flushLastLearned.refsL = s.refsL := by rw [flushLastLearned_eq]; rfl
  unfold LLOK; rw [hrefs]
  have hout : AllRefs s (forIn (m := Id) [:s.options.eagersubsume] (#[] : Array Ref) (fun i (out : Array Ref) =>
      if (s.lastLearned[i]! != INVALID_REF) = true then pure (ForInStep.yield (out.push s.lastLearned[i]!))
      else pure (ForInStep.yield out))) := by
    apply forIn_range_inv' (fun (out : Array Ref) => AllRefs s out)
    · intro i out _ hP
      split
      · rename_i hne
        intro x hx
        rcases Array.mem_push.mp hx with hx | hx
        · exact hP x hx
        · subst hx
          by_cases hi : i < s.lastLearned.size
          · exact h i hi (by simpa using hne)
          · have : s.lastLearned[i]! = 0 := by
              rw [getElem!_neg s.lastLearned i hi]; rfl
            rw [this]; exact h0
      · exact hP
    · intro x hx; simp at hx
  obtain ⟨O, hO⟩ : ∃ O : Array Ref, (forIn (m := Id) [:s.options.eagersubsume] (#[] : Array Ref)
      (fun i (out : Array Ref) =>
      if (s.lastLearned[i]! != INVALID_REF) = true then pure (ForInStep.yield (out.push s.lastLearned[i]!))
      else pure (ForInStep.yield out))) = O := ⟨_, rfl⟩
  rw [hO] at hout
  have key := forIn_range_inv' (fun (res : Array Ref) => res.size = s.lastLearned.size ∧
      ∀ i, i < res.size → res[i]! ≠ INVALID_REF → res[i]! ∈ s.refsL) s.options.eagersubsume
    (fun i (res : Array Ref) => pure (ForInStep.yield (res.set! i (if i < O.size then O[i]! else INVALID_REF))))
    (by
      intro j res _ ⟨g1, g2⟩
      refine ⟨by show (res.set! j _).size = _; rw [Array.size_set!, g1], fun i hi hne => ?_⟩
      change i < (res.set! j (if j < O.size then O[j]! else INVALID_REF)).size at hi
      rw [Array.size_set!] at hi
      show (res.set! j (if j < O.size then O[j]! else INVALID_REF))[i]! ∈ s.refsL
      have hne' : (res.set! j (if j < O.size then O[j]! else INVALID_REF))[i]! ≠ INVALID_REF := hne
      by_cases e : j = i
      · subst e
        rw [Array.getElem!_set!_self _ _ _ (by omega)] at hne' ⊢
        split
        · rename_i hj
          apply hout
          rw [getElem!_pos (O : Array Ref) j hj]; exact Array.getElem_mem hj
        · rename_i hj; rw [ite_eq_right hj] at hne'; exact absurd rfl hne'
      · rw [Array.getElem!_set!_ne _ _ _ _ e] at hne' ⊢
        exact g2 i hi hne')
    s.lastLearned ⟨rfl, h⟩
  unfold flushLastLearned
  dsimp only [Id.run]
  rw [show (forIn (m := Id) [:s.options.eagersubsume] (#[] : Array Ref) (fun i (out : Array Ref) =>
      if (s.lastLearned[i]! != INVALID_REF) = true then pure (ForInStep.yield (out.push s.lastLearned[i]!))
      else pure (ForInStep.yield out))) = O from hO]
  exact key.2

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem zero_mem_chain {a : Arena} {x : Ref} {n : Nat} (h : x ∈ a.chain 0 n) : (0 : Ref) ∈ a.chain 0 n := by
  cases n with
  | zero => simp [chain] at h
  | succ n =>
    unfold chain at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]; exact List.mem_cons_self ..
    · simp at h

/-- The invariant of the subsumption loop of `eagerly_subsume_last_learned`. -/
structure SubInv (Φ : (Nat → Bool) → Prop) (t1 t : Solver) : Prop where
  inv : SInv Φ t
  invS : ∀ c, t.InDB c → t.InvS c
  mono : IrrMono t1 t
  asg : t.asg = t1.asg
  ana : anaSide t = anaSide t1
  marks : t.marks = t1.marks
  refs : t.refsL = t1.refsL
  sizes : ∀ x ∈ t1.refsL, t.arena.size x = t1.arena.size x
  llsize : t.lastLearned.size = t1.lastLearned.size
  ll : ∀ i : Nat, t.lastLearned[i]! = t1.lastLearned[i]! ∨ t.lastLearned[i]! = INVALID_REF
  fq : FQ t t1
  db : ∀ c, t.InDB c → t1.InDB c
  x : XInv t1 → XInv t

theorem SubInv.refl {Φ : (Nat → Bool) → Prop} {t : Solver} (hs : SInv Φ t) (hinv : ∀ c, t.InDB c → t.InvS c) :
    SubInv Φ t t :=
  ⟨hs, hinv, IrrMono.refl _, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun _ => Or.inl rfl, FQ.refl _, fun _ h => h, id⟩

/-- One subsumed clause: mark it as garbage and clear its last-learned entry. -/
theorem SubInv.step {Φ : (Nat → Bool) → Prop} {t1 t : Solver} (h : SubInv Φ t1 t) {c : Ref} (i : Nat)
    (hr : c ∈ t.refsL) (hred : t.arena.redundant c = true)
    (hnr : ∀ l, t.IsTrue l → 0 < t.lvl l → t.binOf l = false → t.reasonOf l ≠ c) :
    SubInv Φ t1 { t.markClauseAsGarbage c with lastLearned := (t.markClauseAsGarbage c).lastLearned.set! i INVALID_REF } := by
  obtain ⟨g1, g2, g3, G, _, g6⟩ := garbage_step h.inv h.invS hr hred hnr
  have eq := markClauseAsGarbage_red_eq t c hred
  have hl := h.inv.layout
  generalize hu : t.markClauseAsGarbage c = u at g1 g2 g3 G eq g6 ⊢
  have hS : Same { u with lastLearned := u.lastLearned.set! i INVALID_REF } u :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have uAsg : u.asg = t.asg := by rw [eq]
  have uAna : anaSide u = anaSide t := by rw [eq]; rfl
  have uMk : u.marks = t.marks := by rw [eq]
  have uLL : u.lastLearned = t.lastLearned := by rw [eq]
  have uFl : FQ u t := by rw [eq]; exact ⟨rfl, rfl, rfl, rfl, unitsKey_eq rfl rfl rfl rfl⟩
  have uRefs : u.refsL = t.refsL := by unfold refsL; exact G.chain hl
  refine ⟨hS.sinv g1, fun d hd => ?_, h.mono.trans (g3.trans (IrrMono.of_eq hS.asg hS.arena hS.watches)), uAsg.trans h.asg, uAna.trans h.ana,
    uMk.trans h.marks, by unfold refsL at *; rw [show u.arena.chain 0 u.arena.sizeWards = _ from uRefs]; exact h.refs,
    fun x hx => ?_, by simp [uLL, h.llsize], fun j => ?_, FQ.trans (t := u) ⟨rfl, rfl, rfl, rfl, unitsKey_eq rfl rfl rfl rfl⟩ (uFl.trans h.fq), fun d hd => h.db d (g6 d ((hS.inDB d).mp hd)),
    fun hx => (XInv.of_gset hl G (by rw [eq]) (anaSide_li uAna) (h.x hx)).congr (s := u) rfl rfl rfl⟩
  · unfold InvS; rw [hS.invSAt, hS.propagate]; exact g2 d ((hS.inDB d).mp hd)
  · have hx' : x ∈ t.refsL := by rw [h.refs]; exact hx
    show (u.arena.size x) = _
    rw [(G.size hl hx').1]; exact h.sizes x hx
  · show (u.lastLearned.set! i INVALID_REF)[j]! = _ ∨ (u.lastLearned.set! i INVALID_REF)[j]! = _
    by_cases e : i = j
    · subst e
      by_cases hi : i < u.lastLearned.size
      · right; exact Array.getElem!_set!_self _ _ _ hi
      · have : (u.lastLearned.set! i INVALID_REF)[i]! = u.lastLearned[i]! := by
          simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds]
          simp [hi]
        rw [this, uLL]; exact h.ll i
    · rw [Array.getElem!_set!_ne _ _ _ _ e, uLL]; exact h.ll j

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem filter_litsL_length (a : Arena) (c : Ref) (p : Lit → Bool) :
    ((a.litsL c).filter p).length = ((List.range (a.size c).toNat).filter (fun j => p (a.lit c j))).length := by
  unfold litsL
  rw [List.filter_map, List.length_map]
  rfl

/-- Eager subsumption (`eagerly_subsume_last_learned`) after learning: only redundant recent
  clauses that contain the asserting literal are marked as garbage, so no reason is lost. -/
theorem eager_spec {Φ : (Nat → Bool) → Prop} {t0 : Solver} {ref : Ref} (hs : SInv Φ t0)
    (hinv : ∀ c, t0.InDB c → t0.InvS c) (hmk : MarksClean t0) (hll : LLOK t0) (hu : UF t0 ref) :
    EOut Φ t0 t0.eagerlySubsumeLastLearned := by
  obtain ⟨huT, huR, hnd, hpos, _⟩ := hu
  unfold eagerlySubsumeLastLearned
  dsimp only [Id.run]
  obtain ⟨m1, m2, m3⟩ := markLoop_spec t0
  generalize (forIn (m := Id) [:t0.clause.size] t0 (fun i (t : Solver) =>
      pure (ForInStep.yield { t with marks := t.marks.set! (t.clause.get! i).toNat 1 }))) = t1 at m1 m2 m3 ⊢
  refine id_bind_inv (P := EOut Φ t0) (Q := fun x => x = t1) rfl ?_
  intro x hx; subst hx
  -- facts on the marked state `x`
  have hS1 : Same x t0 := by rw [m1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have x1 : x.clause = t0.clause := by rw [m1]
  have x2 : x.lastLearned = t0.lastLearned := by rw [m1]
  have x3 : anaSide x = anaSide t0 := by rw [m1]; rfl
  have x4 : x.refsL = t0.refsL := by unfold refsL; rw [hS1.arena]
  have hsx : SInv Φ x := hS1.sinv hs
  have hix : ∀ c, x.InDB c → x.InvS c := fun c hc => by
    unfold InvS; rw [hS1.invSAt, hS1.propagate]; exact hinv c ((hS1.inDB c).mp hc)
  have eT : ∀ l, x.IsTrue l ↔ t0.IsTrue l := by intro l; unfold IsTrue; rw [hS1.asg]
  -- the marks are on the learned clause
  have hM : ∀ j, x.marks.get! j ≠ 0 → ∃ y ∈ x.clause.view, j = y.toNat := by
    intro j hj
    obtain ⟨k, hk, e⟩ := m3 j (by rw [hmk.1 j]; exact hj)
    exact ⟨_, by rw [x1]; exact U32Vec.get!_mem_view _ _ hk, e⟩
  -- the subsumption loop
  refine id_bind_inv (P := EOut Φ t0)
    (Q := fun r : Solver × Nat => SubInv Φ x r.1 ∧ (r.2 ≠ 0 → (0 : Ref) ∈ r.1.refsL)) ?_ ?_
  · apply forIn_range_inv' (fun r : Solver × Nat => SubInv Φ x r.1 ∧ (r.2 ≠ 0 → (0 : Ref) ∈ r.1.refsL))
    · intro i ⟨t, k⟩ _ ⟨hP, hk⟩
      dsimp only
      split
      · exact ⟨hP, hk⟩
      rename_i hc0
      split
      · exact ⟨hP, hk⟩
      rename_i hg0
      split
      · exact ⟨hP, hk⟩
      rename_i hr0
      split
      · exact ⟨hP, hk⟩
      rename_i hsz0
      have hgar : t.arena.garbage t.lastLearned[i]! = false := by simpa using hg0
      have hred : t.arena.redundant t.lastLearned[i]! = true := by simpa using hr0
      have hcne : t.lastLearned[i]! ≠ INVALID_REF := by simpa using hc0
      generalize hcdef : t.lastLearned[i]! = c at hgar hred hcne hsz0 ⊢
      -- `c` is a clause reference
      have hcr : c ∈ t.refsL := by
        rcases hP.ll i with e | e
        · rw [hcdef, x2] at e
          by_cases hi : i < t0.lastLearned.size
          · rw [hP.refs, x4, e]; exact hll i hi (by rw [← e]; exact hcne)
          · rw [getElem!_neg t0.lastLearned i hi] at e
            have hc0' : c = 0 := e
            subst hc0'
            exact zero_ref hP.inv.layout hred
        · rw [hcdef] at e; exact absurd e hcne
      refine id_bind_inv (P := fun (y : ForInStep (Solver × Nat)) => SubInv Φ x (ForInStep.value y).1 ∧
          ((ForInStep.value y).2 ≠ 0 → (0 : Ref) ∈ (ForInStep.value y).1.refsL))
        (Q := fun r : Nat × Nat => r.1 = 0 → x.clause.size ≤
          ((List.range (t.arena.size c).toNat).filter (fun j => t.mark (t.arena.lit c j) != 0)).length)
        (count_loop (fun j => t.mark (t.arena.lit c j) != 0) x.clause.size (t.arena.size c).toNat) ?_
      intro r hcnt
      split
      · exact ⟨hP, hk⟩
      rename_i hr1
      have hr1' : r.1 = 0 := by simpa using hr1
      have hcnt' := hcnt hr1'
      -- the first literal of the learned clause occurs in `c`
      have hlive : t.LiveRef c := ⟨hcr, hgar⟩
      have hLnd : (t.arena.litsL c).Nodup := (hP.inv.ws.live c hlive).2.1
      have huin : t0.clause.get! 0 ∈ t.arena.litsL c := by
        have hum : t0.clause.get! 0 ∈ x.clause.view := by rw [x1]; exact U32Vec.get!_mem_view _ _ hpos
        apply mem_of_count (M := t.marks) (D := x.clause.view) hum (by rw [x1]; exact hnd) hLnd
          (fun j hj => hM j (by rw [← hP.marks]; exact hj))
        rw [U32Vec.length_view, filter_litsL_length]; exact hcnt'
      -- `c` is no reason
      have hnr : ∀ l, t.IsTrue l → 0 < t.lvl l → t.binOf l = false → t.reasonOf l ≠ c := by
        intro l hl hlv hb heq
        have eTt : ∀ y, t.IsTrue y ↔ t0.IsTrue y := by intro y; unfold IsTrue; rw [hP.asg, hS1.asg]
        have eLt : ∀ y, t.lvl y = t0.lvl y := by intro y; unfold lvl; rw [hP.asg, hS1.asg]
        have eBt : ∀ y, t.binOf y = t0.binOf y := by
          intro y; unfold binOf isBinaryReason abit abits; rw [hP.asg, hS1.asg]
        have eRt : ∀ y, t.reasonOf y = t0.reasonOf y := by
          intro y; unfold reasonOf reasonIdx; rw [hP.asg, hS1.asg]
        rcases hP.inv.reasons l hl hlv with ⟨_, hd⟩ | ⟨hb1, _⟩ | ⟨_, _, _, hante, _⟩
        · rw [heq] at hd
          have h1 := hP.inv.layout.mem_bounds hcr
          have h2 := hP.inv.layout.bound
          have h3 : c.toNat = 4294967295 := by rw [hd]; rfl
          omega
        · rw [hb] at hb1; exact absurd hb1 (by simp)
        · rw [heq] at hante
          by_cases hul : t0.clause.get! 0 = l
          · subst hul
            rcases huR with h0 | h0 | ⟨_, h2, h3, h4⟩
            · rw [eLt] at hlv; omega
            · rw [eBt] at hb; rw [hb] at h0; exact absurd h0 (by simp)
            · rw [eRt, h2] at heq
              subst heq
              apply hsz0
              have hr0 : ref ∈ x.refsL := by rw [x4]; exact h3
              rw [hP.sizes ref hr0, hS1.arena, h4, x1]; exact Nat.le_refl _
          · have hf := (hante _ huin (Ne.symm (by intro e; exact hul e.symm))).1
            exact (hP.inv.core.valCons _).2 ⟨(eTt _).mpr huT, hf⟩
      refine ⟨hP.step i hcr hred hnr, fun _ => ?_⟩
      have := (hP.step i hcr hred hnr).refs
      show (0 : Ref) ∈ Solver.refsL { t.markClauseAsGarbage c with
        lastLearned := (t.markClauseAsGarbage c).lastLearned.set! i INVALID_REF }
      rw [this, ← hP.refs]; exact zero_mem_chain hcr
    · exact ⟨SubInv.refl hsx hix, fun h => absurd rfl h⟩
  intro r ⟨hP, hk⟩
  obtain ⟨t2, k⟩ := r
  dsimp only at hP hk ⊢
  obtain ⟨u1, u2, u3⟩ := unmarkLoop_spec t2
  generalize (forIn (m := Id) [:t2.clause.size] t2 (fun i (t : Solver) =>
      pure (ForInStep.yield { t with marks := t.marks.set! (t.clause.get! i).toNat 0 }))) = t3 at u1 u2 u3 ⊢
  have hS3 : Same t3 t2 := by rw [u1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcl2 : t2.clause = t0.clause := by
    have := hP.ana.trans x3; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  have hmk3 : t3.marks = t0.marks := by
    apply ByteArray.ext_get! _ _ (by rw [u2, hP.marks, m2])
    intro j
    by_cases hex : ∃ k, k < t2.clause.size ∧ j = (t2.clause.get! k).toNat
    · rw [(u3 j).1 hex, hmk.1 j]
    · rw [(u3 j).2 hex, hP.marks]
      by_cases e : x.marks.get! j = t0.marks.get! j
      · exact e
      · obtain ⟨k, hk1, hk2⟩ := m3 j e
        exact absurd ⟨k, by rw [hcl2]; exact hk1, by rw [hcl2]; exact hk2⟩ hex
  have hll3 : LLOK t3 := by
    intro i hi hne
    have e3 : t3.lastLearned = t2.lastLearned := by rw [u1]
    have r3 : t3.refsL = t2.refsL := by unfold refsL; rw [hS3.arena]
    rw [e3] at hi hne ⊢; rw [r3]
    rcases hP.ll i with e | e
    · rw [e] at hne ⊢
      rw [hP.refs, x4, x2]
      exact hll i (by rw [← x2, ← hP.llsize]; exact hi) (by rw [← x2]; exact hne)
    · exact absurd e hne
  have hsinv3 : SInv Φ t3 := hS3.sinv hP.inv
  have hinv3 : ∀ c, t3.InDB c → t3.InvS c := fun c hc => by
    unfold InvS; rw [hS3.invSAt, hS3.propagate]; exact hP.invS c ((hS3.inDB c).mp hc)
  have hmono3 : IrrMono t0 t3 :=
    ((IrrMono.of_eq hS1.asg hS1.arena hS1.watches).trans hP.mono).trans (IrrMono.of_eq hS3.asg hS3.arena hS3.watches)
  have hasg3 : t3.asg = t0.asg := hS3.asg.trans (hP.asg.trans hS1.asg)
  have hana3 : anaSide t3 = anaSide t0 := by rw [u1]; exact hP.ana.trans x3
  have hrefs3 : t3.refsL = t0.refsL := by unfold refsL; rw [hS3.arena]; exact hP.refs.trans x4
  have hflags3 : FQ t3 t0 := by
    have e1 : FQ t3 t2 := by rw [u1]; exact ⟨rfl, rfl, rfl, rfl, unitsKey_eq rfl rfl rfl rfl⟩
    have e2 : FQ x t0 := by rw [m1]; exact ⟨rfl, rfl, rfl, rfl, unitsKey_eq rfl rfl rfl rfl⟩
    exact (e1.trans hP.fq).trans e2
  have hdb3 : ∀ c, t3.InDB c → t0.InDB c := fun c hc =>
    (hS1.inDB c).mp (hP.db c ((hS3.inDB c).mp hc))
  have hx3 : XInv t0 → XInv t3 := fun hx =>
    (hP.x (hx.congr (s := t0) hS1.arena hS1.watches (anaSide_li x3))).congr (s := t2) hS3.arena hS3.watches
      (by rw [u1])
  split
  · show EOut Φ t0 t3.flushLastLearned
    have hS4 : Same t3.flushLastLearned t3 := by rw [flushLastLearned_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨hS4.sinv hsinv3, fun c hc => ?_, hmono3.trans (IrrMono.of_eq hS4.asg hS4.arena hS4.watches),
      hS4.asg.trans hasg3, by rw [flushLastLearned_eq]; exact hana3, by rw [flushLastLearned_eq]; exact hmk3,
      by unfold refsL; rw [hS4.arena]; exact hrefs3, flushLastLearned_llok hll3 ?_, by rw [flushLastLearned_eq]; exact FQ.trans (t := t3) ⟨rfl, rfl, rfl, rfl, unitsKey_eq rfl rfl rfl rfl⟩ hflags3,
      fun c hc => hdb3 c ((hS4.inDB c).mp hc), fun hx => (hx3 hx).congr (s := t3) (by rw [flushLastLearned_eq])
        (by rw [flushLastLearned_eq]) (by rw [flushLastLearned_eq])⟩
    · unfold InvS; rw [hS4.invSAt, hS4.propagate]; exact hinv3 c ((hS4.inDB c).mp hc)
    · rename_i hk0
      have := hk (by simpa using hk0)
      unfold refsL at *; rw [hS3.arena]; exact this
  · show EOut Φ t0 t3
    exact ⟨hsinv3, hinv3, hmono3, hasg3, hana3, hmk3, hrefs3, hll3, hflags3, hdb3, hx3⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem markClauseAsGarbage_flags (s : Solver) (r : Ref) :
    (s.markClauseAsGarbage r).overflowed = s.overflowed ∧
    (s.markClauseAsGarbage r).outOfResources = s.outOfResources := by
  have key : ∀ (L : List Lit) (u : Solver), (L.foldl markRemovedLiteral u).overflowed = u.overflowed ∧
      (L.foldl markRemovedLiteral u).outOfResources = u.outOfResources := by
    intro L
    induction L with
    | nil => intro u; exact ⟨rfl, rfl⟩
    | cons a L ih =>
      intro u
      have f : (u.markRemovedLiteral a).overflowed = u.overflowed ∧
          (u.markRemovedLiteral a).outOfResources = u.outOfResources := by
        unfold markRemovedLiteral
        dsimp only
        split
        · exact ⟨rfl, rfl⟩
        split <;> exact ⟨rfl, rfl⟩
      simp only [List.foldl]
      rw [(ih _).1, (ih _).2, f.1, f.2]; exact ⟨rfl, rfl⟩
  have k2 : ∀ u : Solver, (if !s.arena.redundant r then s.markRemovedLiterals (s.arena.lits r) else s) = u →
      u.overflowed = s.overflowed ∧ u.outOfResources = s.outOfResources := by
    intro u hu; subst hu
    split
    · unfold markRemovedLiterals; rw [← Array.foldl_toList]; exact key _ _
    · exact ⟨rfl, rfl⟩
  unfold markClauseAsGarbage decClause
  obtain ⟨u, hu⟩ : ∃ u, (if !s.arena.redundant r then s.markRemovedLiterals (s.arena.lits r) else s) = u := ⟨_, rfl⟩
  have := k2 u hu
  simp only [hu]
  split
  · exact this
  · split <;> exact this

theorem insertLastLearned_flags (s : Solver) (r : Ref) :
    (s.insertLastLearned r).overflowed = s.overflowed ∧
    (s.insertLastLearned r).outOfResources = s.outOfResources := by
  rw [insertLastLearned_eq]; exact ⟨rfl, rfl⟩

theorem eager_flags (t0 : Solver) :
    t0.eagerlySubsumeLastLearned.overflowed = t0.overflowed ∧
    t0.eagerlySubsumeLastLearned.outOfResources = t0.outOfResources := by
  let F : Solver → Prop := fun y => y.overflowed = t0.overflowed ∧ y.outOfResources = t0.outOfResources
  unfold eagerlySubsumeLastLearned
  dsimp only [Id.run]
  refine id_bind_inv (P := F) (Q := F) ?_ ?_
  · apply forIn_range_inv F _ _ ?_ _ ⟨rfl, rfl⟩
    intro _ u hu; exact hu
  intro x hx
  refine id_bind_inv (P := F) (Q := fun r : Solver × Nat => F r.1) ?_ ?_
  · apply forIn_range_inv (fun r : Solver × Nat => F r.1) _ _ ?_ _ hx
    intro i ⟨t, k⟩ ht
    dsimp only
    split
    · exact ht
    split
    · exact ht
    split
    · exact ht
    split
    · exact ht
    refine id_bind_inv (P := fun (y : ForInStep (Solver × Nat)) => F (ForInStep.value y).1)
      (Q := fun _ => True) trivial ?_
    intro _ _
    split
    · exact ht
    · have g := markClauseAsGarbage_flags t t.lastLearned[i]!
      show (t.markClauseAsGarbage t.lastLearned[i]!).overflowed = t0.overflowed ∧
        (t.markClauseAsGarbage t.lastLearned[i]!).outOfResources = t0.outOfResources
      exact ⟨g.1.trans ht.1, g.2.trans ht.2⟩
  intro r hr
  obtain ⟨t2, k⟩ := r
  dsimp only at hr ⊢
  refine id_bind_inv (P := F) (Q := F) ?_ ?_
  · apply forIn_range_inv F _ _ ?_ _ hr
    intro _ u hu; exact hu
  intro y hy
  split
  · rw [flushLastLearned_eq]; exact hy
  · exact hy

theorem LOut.trans_eout {Φ : (Nat → Bool) → Prop} {s t u : Solver} (h : LOut Φ s t) (e : EOut Φ t u) :
    LOut Φ s u :=
  ⟨e.inv, e.invS, fun i c hc hb => h.bits i c hc (by unfold abit abits at *; rw [← e.asg]; exact hb),
   by rw [anaRest_of_ana e.ana]; exact h.rest, h.mono.trans e.mono, e.marks.trans h.marks,
   fun _ => e.ll, fun r hr => by rw [e.refs]; exact h.refs r hr,
   fun hc ha => (h.act hc ha).of_db (by rw [e.fq.flags]) e.asg (by
     have := e.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
     e.fq.queue e.fq.scores e.fq.stable (by rw [e.fq.flags]) e.fq.ukey (fun c hc => Or.inl (e.db c hc)),
   fun hx => e.x (h.x hx), e.fq.stable.trans h.stable⟩

theorem LOut.insertLL {Φ : (Nat → Bool) → Prop} {s t : Solver} {r : Ref} (h : LOut Φ s t)
    (hr : r ∈ t.refsL) (hl : LLOK t) : LOut Φ s (t.insertLastLearned r) := by
  have hS : Same (t.insertLastLearned r) t := by
    rw [insertLastLearned_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine h.trans_eout ⟨hS.sinv h.inv, fun c hc => ?_, IrrMono.of_eq hS.asg hS.arena hS.watches, hS.asg,
    by rw [insertLastLearned_eq]; rfl, by rw [insertLastLearned_eq], by unfold refsL; rw [hS.arena],
    insertLastLearned_llok hr hl, by rw [insertLastLearned_eq]; exact ⟨rfl, rfl, rfl, rfl, unitsKey_eq rfl rfl rfl rfl⟩, fun c hc => (hS.inDB c).mp hc,
    fun hx => hx.congr (s := t) hS.arena hS.watches (by rw [insertLastLearned_eq])⟩
  unfold InvS; rw [hS.invSAt, hS.propagate]; exact h.invS c ((hS.inDB c).mp hc)

theorem qkey_markRemovedLiteral (s : Solver) (lit : Lit) : QKey (s.markRemovedLiteral lit) = QKey s := by
  have h1 := actF_markRemovedLiteral s lit
  have h2 : (s.markRemovedLiteral lit).queue = s.queue := by
    unfold markRemovedLiteral; dsimp only; split
    · rfl
    · split <;> rfl
  have h3 : (s.markRemovedLiteral lit).vars = s.vars := by
    unfold markRemovedLiteral; dsimp only; split
    · rfl
    · split <;> rfl
  unfold QKey; rw [h1, h2, h3]

theorem qkey_markRemovedLiterals (L : List Lit) : ∀ s : Solver, QKey (L.foldl markRemovedLiteral s) = QKey s := by
  induction L with
  | nil => intro s; rfl
  | cons x xs ih => intro s; rw [List.foldl_cons, ih, qkey_markRemovedLiteral]

theorem markClauseAsGarbage_qkey (s : Solver) (r : Ref) : QKey (s.markClauseAsGarbage r) = QKey s := by
  have k2 : ∀ u : Solver, (if !s.arena.redundant r then s.markRemovedLiterals (s.arena.lits r) else s) = u →
      QKey u = QKey s := by
    intro u hu; subst hu
    split
    · unfold markRemovedLiterals; rw [← Array.foldl_toList]; exact qkey_markRemovedLiterals _ _
    · rfl
  unfold markClauseAsGarbage decClause
  obtain ⟨u, hu⟩ : ∃ u, (if !s.arena.redundant r then s.markRemovedLiterals (s.arena.lits r) else s) = u := ⟨_, rfl⟩
  have := k2 u hu
  simp only [hu]
  split
  · exact this
  · split <;> exact this

/-- The fields of `QKey` agree with those of `t0`. -/
def EKey (t0 y : Solver) : Prop := actF y.flags = actF t0.flags ∧ y.vars = t0.vars ∧ y.queue = t0.queue

theorem eager_qkey (t0 : Solver) : QKey t0.eagerlySubsumeLastLearned = QKey t0 := by
  let F : Solver → Prop := EKey t0
  suffices h : EKey t0 t0.eagerlySubsumeLastLearned by unfold QKey; rw [h.1, h.2.1, h.2.2]
  unfold eagerlySubsumeLastLearned
  dsimp only [Id.run]
  refine id_bind_inv (P := F) (Q := F) ?_ ?_
  · apply forIn_range_inv F _ _ ?_ _ ⟨rfl, rfl, rfl⟩
    intro _ u hu; exact hu
  intro x hx
  refine id_bind_inv (P := F) (Q := fun r : Solver × Nat => F r.1) ?_ ?_
  · apply forIn_range_inv (fun r : Solver × Nat => F r.1) _ _ ?_ _ (by exact hx)
    intro i ⟨t, k⟩ ht
    dsimp only
    split
    · exact ht
    split
    · exact ht
    split
    · exact ht
    split
    · exact ht
    refine id_bind_inv (P := fun (y : ForInStep (Solver × Nat)) => F (ForInStep.value y).1)
      (Q := fun _ => True) trivial ?_
    intro _ _
    split
    · exact ht
    · have g := markClauseAsGarbage_qkey t t.lastLearned[i]!
      simp only [QKey, Prod.mk.injEq] at g
      show EKey t0 (t.markClauseAsGarbage t.lastLearned[i]!)
      exact ⟨g.1.trans ht.1, g.2.1.trans ht.2.1, g.2.2.trans ht.2.2⟩
  intro r hr
  obtain ⟨t2, k⟩ := r
  dsimp only at hr ⊢
  refine id_bind_inv (P := F) (Q := F) ?_ ?_
  · apply forIn_range_inv F _ _ ?_ _ (by exact hr)
    intro _ u hu; exact hu
  intro y hy
  split
  · rw [flushLastLearned_eq]; exact hy
  · exact hy

theorem insertLastLearned_qkey (s : Solver) (r : Ref) : QKey (s.insertLastLearned r) = QKey s := by
  rw [insertLastLearned_eq]; rfl

theorem QPres.quiet {s s1 t : Solver} (hq : Quiet s1 s) (h : QPres s1 t) : QPres s t :=
  fun hcl ha => h (fun y hy => by rw [hq.act]; rw [hq.clause] at hy; exact hcl y hy) (ActInv.of_key hq.actKey ha)

/-- The size dispatch of `learnClause`. -/
theorem learnClause_key {Φ : (Nat → Bool) → Prop} {s1 : Solver} {P : Nat} (hp1 : LPre Φ s1 P) (hsh1 : LShape s1)
    (g : UInt32) :
    LResU Φ s1 (if s1.clause.size == 1 then (INVALID_REF, s1.learnUnit (s1.clause.get! 0))
      else if s1.clause.size == 2 then (INVALID_REF, s1.learnBinary (s1.clause.get! 0))
      else s1.learnReference (s1.clause.get! 0) g).2
      (if s1.clause.size == 1 then (INVALID_REF, s1.learnUnit (s1.clause.get! 0))
      else if s1.clause.size == 2 then (INVALID_REF, s1.learnBinary (s1.clause.get! 0))
      else s1.learnReference (s1.clause.get! 0) g).1 := by
  have hpos1 : 0 < s1.level.toNat := by
    have : s1.level.toNat ≠ 0 := fun e => hp1.level (UInt32.toNat_inj.mp (by simpa using e))
    omega
  split
  · rename_i h1
    have h1' : s1.clause.size = 1 := by simpa using h1
    exact learnPrefix_spec hp1 hsh1 0 ⟨hpos1, fun k h1 h2 => by omega⟩ _ (fun s4 hok hc _ _ => by
      have := learnUnitTail_spec hok (by rw [hc]; exact h1')
      have hu := learnUnitTail_uf hok (by rw [hc]; exact h1')
      rw [hc] at this hu; exact ⟨this, hu⟩)
  · split
    · rename_i _ h2
      have h2' : s1.clause.size = 2 := by simpa using h2
      have hj : (s1.level' (s1.clause.get! 1)).toNat < s1.level.toNat ∧ ∀ k, 1 ≤ k → k < s1.clause.size →
          s1.lvl (s1.clause.get! k) ≤ (s1.level' (s1.clause.get! 1)).toNat :=
        ⟨(hsh1.rest 1 (Nat.le_refl _) (by omega)).2, fun k h1 h2 => by rw [show k = 1 by omega]; exact Nat.le_refl _⟩
      exact learnPrefix_spec hp1 hsh1 (s1.level' (s1.clause.get! 1)) hj
        (learnBinaryTail (s1.clause.get! 0) (s1.clause.get! 1)) (fun s4 hok hc _ _ => by
        have := learnBinaryTail_spec hok (by rw [hc]; exact h2')
        have hu := learnBinaryTail_uf hok (by rw [hc]; exact h2')
        rw [hc] at this hu; exact ⟨this, hu⟩)
    · rename_i h1 h2
      have := hsh1.pos
      have r := learnReference_spec hp1 hsh1 (by simp at h1 h2; omega) g
      -- the dispatch has type `UInt32 × Solver`, `learnReference` has `Ref × Solver`
      generalize s1.learnReference (s1.clause.get! 0) g = X at r ⊢
      exact r

/-- Learning the clause in `s.clause` (with eager subsumption when `eagersubsume ≠ 0`). -/
theorem learnClause_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {P : Nat} (h : LPre Φ s P) (hsh : LShape s) :
    LRes Φ s s.learnClause := by
  unfold learnClause
  dsimp only
  have hq : Quiet (if !s.probing then s.updateLearned (UInt32.ofNat s.levels.size) (UInt32.ofNat s.clause.size) else s) s := by
    split
    · exact updateLearned_quiet _ _ _
    · exact Quiet.refl _
  have hcl : (if !s.probing then s.updateLearned (UInt32.ofNat s.levels.size) (UInt32.ofNat s.clause.size) else s).clause = s.clause :=
    hq.clause
  generalize (if !s.probing then s.updateLearned (UInt32.ofNat s.levels.size) (UInt32.ofNat s.clause.size) else s) = s1 at hq hcl ⊢
  have hp1 : LPre Φ s1 P := hq.lpre h
  have hsh1 : LShape s1 := hsh.congr hcl hq.same.asg hq.same.level
  have hopt : s1.options = s.options := hq.same.options
  rw [← hcl]
  have key := learnClause_key hp1 hsh1 (UInt32.ofNat s.levels.size)
  generalize (if s1.clause.size == 1 then (INVALID_REF, s1.learnUnit (s1.clause.get! 0))
      else if s1.clause.size == 2 then (INVALID_REF, s1.learnBinary (s1.clause.get! 0))
      else s1.learnReference (s1.clause.get! 0) (UInt32.ofNat s.levels.size)) = R at key ⊢
  obtain ⟨ref, t⟩ := R
  dsimp only at key ⊢
  by_cases hes : s.options.eagersubsume = 0
  · rw [ite_eq_right (by simp [hes])]
    rcases key with k | k | ⟨k, _⟩
    · exact Or.inl ⟨k.1, k.2.quiet hq⟩
    · exact Or.inr (Or.inl ⟨k.1, k.2.quiet hq⟩)
    · exact Or.inr (Or.inr (k.trans_quiet hq))
  rw [ite_eq_left (by simpa using hes)]
  have hf : ((if ref != INVALID_REF then t.eagerlySubsumeLastLearned.insertLastLearned ref
      else t.eagerlySubsumeLastLearned).overflowed = t.overflowed) ∧
      ((if ref != INVALID_REF then t.eagerlySubsumeLastLearned.insertLastLearned ref
      else t.eagerlySubsumeLastLearned).outOfResources = t.outOfResources) := by
    have := eager_flags t
    split
    · rw [(insertLastLearned_flags _ _).1, (insertLastLearned_flags _ _).2]; exact this
    · exact this
  have hk : QKey (if ref != INVALID_REF then t.eagerlySubsumeLastLearned.insertLastLearned ref
      else t.eagerlySubsumeLastLearned) = QKey t := by
    split
    · rw [insertLastLearned_qkey, eager_qkey]
    · exact eager_qkey t
  rcases key with k | k | ⟨k, hu⟩
  · exact Or.inl ⟨by rw [hf.1]; exact k.1, QPres.quiet hq (fun hcl ha => QueueOK.of_key hk (k.2 hcl ha))⟩
  · exact Or.inr (Or.inl ⟨by rw [hf.2]; exact k.1, QPres.quiet hq (fun hcl ha => QueueOK.of_key hk (k.2 hcl ha))⟩)
  have hl : LLOK t := k.ll hp1.ll
  have E := eager_spec k.inv k.invS (hp1.marks.congr k.marks (Flg.vars (flg_of_anaRest k.rest))) hl hu
  have k2 := k.trans_eout E
  right; right
  split
  · rename_i hne
    have hr : ref ∈ t.eagerlySubsumeLastLearned.refsL := by
      rw [E.refs]; exact hu.2.2.2.2 (by simpa using hne)
    exact (k2.insertLL hr E.ll).trans_quiet hq
  · exact k2.trans_quiet hq

end Solver
end LeanKissat
