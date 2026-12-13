import LeanKissat.Proofs.ElimFwdSub

/-!
# Forward subsumption: the invariant of dense mode

Removing a subsumed clause (`DI.cov_sub`), replacing a clause in place by a strengthened one
(`DI.replaceC`), and the resolution step justifying strengthening (`DI.implied_res`).
-/

namespace LeanKissat
namespace Solver

section FwdDI
variable {Φ : (Nat → Bool) → Prop}

theorem Implied.resolve {r : Lit} {K : List Lit} (h1 : Implied Φ (r :: K)) (h2 : Implied Φ (NOT r :: K)) :
    Implied Φ K := by
  intro β hβ
  obtain ⟨x, hx, hv⟩ := h1 β hβ
  rcases List.mem_cons.mp hx with rfl | hx
  · obtain ⟨z, hz, hz'⟩ := h2 β hβ
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [litVal_NOT, hv] at hz'; simp at hz'
    · exact ⟨z, hz, hz'⟩
  · exact ⟨x, hx, hv⟩

/-- Strengthening by resolution on `r` with root-level false literals dropped. -/
theorem DI.implied_res {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t)
    {C D K : List Lit} {r : Lit} (hC : Implied Φ C) (hD : Implied Φ D)
    (hCr : ∀ y ∈ C, y = r ∨ y ∈ K ∨ t.IsFalse y) (hDr : ∀ y ∈ D, y = NOT r ∨ y ∈ K ∨ t.IsFalse y) :
    Implied Φ K := by
  refine Implied.resolve (r := r) (h.implied_filter hC (fun y hy => ?_)) (h.implied_filter hD (fun y hy => ?_))
  · rcases hCr y hy with e | e | e
    · exact Or.inl (by rw [e]; simp)
    · exact Or.inl (List.mem_cons_of_mem _ e)
    · exact Or.inr e
  · rcases hDr y hy with e | e | e
    · exact Or.inl (by rw [e]; simp)
    · exact Or.inl (List.mem_cons_of_mem _ e)
    · exact Or.inr e

theorem DI.implied_finw {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t)
    {c : Ref} {D : List Lit} (hD : FInW t c D) : Implied Φ D := by
  rcases hD with ⟨a, b, hab, rfl⟩ | ⟨d, -, hd, -, rfl⟩
  · exact (h.dbin hab).2.2.2.2.1
  · exact h.db d hd

/-- A root-level false literal is false under every assignment satisfying the roots. -/
theorem DI.tau_false {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {τ : Lit → Bool}
    (hneg : ∀ x, τ (NOT x) = !τ x) (hroots : ∀ y, t.RootTrue y → τ y = true) {y : Lit} (hy : t.IsFalse y) :
    τ y = false := by
  have hT : t.IsTrue (NOT y) := (h.core.valCons (NOT y)).1.mpr (by rw [NOT_NOT]; exact hy)
  have hr := hroots (NOT y) ⟨hT, h.lvl0 hT⟩
  rw [hneg] at hr
  cases e : τ y
  · rfl
  · rw [e] at hr; simp at hr

/-- The coverage after removing the clause `c` subsumed by another database clause `D` (up to
  root-level false literals). -/
theorem DI.cov_sub {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {c : Ref}
    (hc : c ∈ t.refsL) {D : List Lit} (hD : FInW t c D) (hDc : ∀ y ∈ D, y ∈ t.clauseL c ∨ t.IsFalse y) :
    CovP S (bv (t.markClauseAsGarbage c)) := by
  have hsh := markClauseAsGarbage_shape t c
  obtain ⟨-, m2, m3, -⟩ := markClauseAsGarbage_lf t c
  have hlay := h.lay
  obtain ⟨G, hg, hother⟩ := setGarbage_gset hlay hc
  generalize hu : t.markClauseAsGarbage c = u at hsh m2 m3 ⊢
  have hch : u.arena.chain 0 u.arena.sizeWards = t.arena.chain 0 t.arena.sizeWards := by rw [m2]; exact G.chain hlay
  have hasg : u.asg = t.asg := by rw [hsh]
  have hlive : ∀ x, t.LiveRef x → x ≠ c → (bv u).LiveRef x ∧ (bv u).arena.redundant x = t.arena.redundant x ∧
      (bv u).clauseL x = t.clauseL x := by
    intro x hx hne
    have hsz := G.size hlay hx.1
    refine ⟨⟨by show x ∈ u.arena.chain 0 u.arena.sizeWards; rw [hch]; exact hx.1, ?_⟩, ?_, ?_⟩
    · show u.arena.garbage x = false
      rw [m2, garbage_of_word0 (hother x hx.1 hne)]; exact hx.2
    · show u.arena.redundant x = _; rw [m2, (G.flags hx.1).1]
    · show u.clauseL x = t.clauseL x
      rw [clauseL_eq_litsL, clauseL_eq_litsL, m2, hsz.2.2]
  have hbin : ∀ a b, DBin t a b → (bv u).BinWatched a b := by
    intro a b hab
    have := (bv_bin t a b).mpr hab
    unfold BinWatched entries watchesOf at this ⊢
    show WEntry.bin b ∈ parseWatches ((u.watches.map binOnly)[a.toNat]!).data.toList
    rw [m3]; exact this
  refine h.cov.trans (TRel.of_tau (fun τ hτ => ?_) (by rw [hsh]; rfl) (by rw [hsh]; rfl) (by rw [hsh]; rfl))
  have hroots : ∀ y, t.RootTrue y → τ y = true := fun y hy => hτ.roots y (by
    unfold RootTrue IsTrue lvl at hy ⊢; show _ ∧ _; rw [show (bv u).asg = t.asg from hasg]; exact hy)
  refine ⟨hτ.neg, fun d hd => ?_, fun y hy => hroots y hy⟩
  · rcases hd with ⟨x, hx, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · by_cases e : x = c
      · subst e
        -- the subsuming clause is satisfied
        have hDs : ∃ y ∈ D, τ y = true := by
          rcases hD with ⟨a, b, hab, rfl⟩ | ⟨d, hne, hdl, hdr, rfl⟩
          · exact hτ.irr _ (Or.inr ⟨a, b, hbin a b hab, rfl⟩)
          · obtain ⟨k1, k2, k3⟩ := hlive d hdl hne
            have := hτ.irr ((bv u).clauseL d) (Or.inl ⟨d, k1, by rw [k2]; exact hdr, rfl⟩)
            rw [k3] at this; exact this
        obtain ⟨y, hy, hyt⟩ := hDs
        rcases hDc y hy with h1 | h1
        · exact ⟨y, h1, hyt⟩
        · rw [h.tau_false hτ.neg hroots h1] at hyt; simp at hyt
      · obtain ⟨k1, k2, k3⟩ := hlive x hx e
        have := hτ.irr ((bv u).clauseL x) (Or.inl ⟨x, k1, by rw [k2]; exact hred, rfl⟩)
        rw [k3] at this; exact this
    · exact hτ.irr [a, b] (Or.inr ⟨a, b, hbin a b ((bv_bin t a b).mp hab), rfl⟩)

/-- Replacing the unconnected irredundant clause `c` in place by the implied clause `K ⊆ c` of at least
  three non-false literals. -/
theorem DI.replaceC {S : Solver → Prop} {P : Nat} {t : Solver} (h : DI Φ S P false t) {c : Ref}
    (hc : t.LiveRef c) (hcr : t.arena.redundant c = false) (hcw : ¬ Watched t c) {A : Arena} (hlay : A.Layout)
    (hch : A.chain 0 A.sizeWards = t.arena.chain 0 t.arena.sizeWards)
    (hoth : ∀ x ∈ t.arena.chain 0 t.arena.sizeWards, x ≠ c →
      A.word0 x = t.arena.word0 x ∧ A.size x = t.arena.size x ∧ A.litsL x = t.arena.litsL x)
    (hgc : A.garbage c = false) (hrc : A.redundant c = false) (hrsc : A.reason c = t.arena.reason c)
    {K : List Lit} (hK : A.litsL c = K)
    (h3 : 3 ≤ K.length) (hnd : K.Nodup) (hsub : ∀ y ∈ K, y ∈ t.clauseL c) (himp : Implied Φ K)
    (hnf : ∀ y ∈ K, ¬ t.IsFalse y) :
    DI Φ S P false { t with arena := A } ∧ TRel (bv t) (bv { t with arena := A }) := by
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
  have hcK : u.clauseL c = K := by rw [clauseL_eq_litsL, hua, hK]
  -- the other clauses
  have hO : ∀ x ∈ t.refsL, x ≠ c → u.arena.garbage x = t.arena.garbage x ∧
      u.arena.redundant x = t.arena.redundant x ∧ u.clauseL x = t.clauseL x ∧ u.arena.size x = t.arena.size x := by
    intro x hx hne
    obtain ⟨e0, e1, e2⟩ := hoth x hx hne
    refine ⟨by rw [hua]; exact garbage_of_word0 e0, by rw [hua]; unfold Arena.redundant; exact Arena.flag_eq_of_word0 e0 _,
      by rw [clauseL_eq_litsL, clauseL_eq_litsL, hua, e2], by rw [hua, e1]⟩
  have hlive : ∀ x, u.LiveRef x → t.LiveRef x := by
    intro x ⟨h1, h2⟩
    rw [hrefs] at h1
    by_cases e : x = c
    · subst e; exact hc
    · exact ⟨h1, by rw [← (hO x h1 e).1]; exact h2⟩
  have hliveB : ∀ x, t.LiveRef x → u.LiveRef x := by
    intro x ⟨h1, h2⟩
    refine ⟨by rw [hrefs]; exact h1, ?_⟩
    by_cases e : x = c
    · subst e; rw [hua]; exact hgc
    · rw [(hO x h1 e).1]; exact h2
  have hLS : LiveSub t u := fun x hx => ⟨hlive x hx, by
    by_cases e : x = c
    · subst e; rw [hua, hrc, hcr]
    · exact (hO x (hlive x hx).1 e).2.1⟩
  have hcl3 : 3 ≤ (u.arena.size c).toNat := by rw [hua, ← Arena.length_litsL, hK]; exact h3
  -- the shadow
  have hshd : SearchInv Φ (dsh u) := by
    have hlu : u.arena.Layout := by rw [hua]; exact hlay
    refine searchInv_sh_congr h.shd h.level (by rw [hsh]; rfl) (gAll_spec _ hlu).2.1 (sh_noLive (s := u) hlu) ?_
    show (gAll u.arena).chain 0 (gAll u.arena).sizeWards = (gAll t.arena).chain 0 (gAll t.arena).sizeWards
    rw [(gAll_spec _ hlu).2.2.1, (gAll_spec _ h.lay).2.2.1, hua, hch]
  have hTR : TRel (bv t) (bv u) := by
    refine TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y (by
        unfold RootTrue IsTrue lvl at hy ⊢; show _ ∧ _; rw [show (bv u).asg = t.asg from hasg]; exact hy)⟩)
      (by rw [hsh]; rfl) (by rw [hsh]; rfl) (by rw [hsh]; rfl)
    rcases hd with ⟨x, hx, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · by_cases e : x = c
      · subst e
        obtain ⟨y, hy, hyt⟩ := hτ.irr ((bv u).clauseL x) (Or.inl ⟨x, hliveB x hx, by
          show u.arena.redundant x = false; rw [hua]; exact hrc, rfl⟩)
        exact ⟨y, hsub y (by have : (bv u).clauseL x = K := hcK; rw [this] at hy; exact hy), hyt⟩
      · obtain ⟨-, k2, k3, -⟩ := hO x hx.1 e
        have := hτ.irr ((bv u).clauseL x) (Or.inl ⟨x, hliveB x hx, by show u.arena.redundant x = false; rw [k2]; exact hred,
          rfl⟩)
        have e' : (bv u).clauseL x = t.clauseL x := k3
        rw [e'] at this; exact this
    · refine hτ.irr [a, b] (Or.inr ⟨a, b, ?_, rfl⟩)
      unfold BinWatched entries watchesOf at hab ⊢
      show WEntry.bin b ∈ parseWatches ((u.watches.map binOnly)[a.toNat]!).data.toList
      rw [hwt]; exact hab
  refine ⟨?_, hTR⟩
  refine ⟨hshd, by rw [hua]; exact hlay, by rw [hsh]; exact h.level, by rw [hsh]; exact h.incons,
    by rw [hsh]; exact h.dense, by rw [hsh]; exact h.p0, fun e => by simp at e, fun l hl w hw hb => ?_, fun l hl => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx hrd y hy => ?_, fun x hx y hy => ?_, fun e => by simp at e,
    fun x hx hrd => ?_, fun x hx hrd => ?_, h.cov.trans hTR, fun x hx hrd => ?_, h.fr.mono (by rw [hsh]) hLS,
    fun x hx => ?_,
    fun a b hab => h.btaut a b (by unfold DBin watchesOf at hab ⊢; rw [hwt] at hab; exact hab),
    h.rclr.mono (fun x hx => ⟨hlive x hx, by
      rw [hua]
      by_cases e : x = c
      · subst e; exact hrsc
      · exact Arena.flag_eq_of_word0 (hoth x (hlive x hx).1 e).1 _⟩)⟩
  · rw [hv] at hl
    have hw' : w ∈ (t.watchesOf l).data.toList := by unfold watchesOf at hw ⊢; rw [← hwt]; exact hw
    obtain ⟨o1, o2, o3⟩ := h.occ l hl w hw' hb
    have hne : watchRef w ≠ c := fun e => hcw ⟨l, w, hw', hb, e⟩
    obtain ⟨k1, k2, k3, -⟩ := hO _ o1 hne
    exact ⟨by rw [hrefs]; exact o1, by rw [k2]; exact o2, fun hg => by rw [k3]; exact o3 (by rw [← k1]; exact hg)⟩
  · unfold watchesOf; rw [hwt]; rw [hv] at hl; exact h.hiw l hl
  · have hx' := hlive x hx
    by_cases e : x = c
    · subst e
      refine ⟨hcl3, by rw [hcK]; exact hnd, fun y hy => ?_⟩
      rw [hcK] at hy
      unfold ValidLit; rw [hv]; exact (h.live x hx').2.2 y (hsub y hy)
    · obtain ⟨-, -, k3, k4⟩ := hO x hx'.1 e
      obtain ⟨a1, a2, a3⟩ := h.live x hx'
      refine ⟨by rw [k4]; exact a1, by rw [k3]; exact a2, fun y hy => ?_⟩
      rw [k3] at hy; unfold ValidLit; rw [hv]; exact a3 y hy
  · have hx' := hlive x hx
    by_cases e : x = c
    · subst e; rw [hcK]; exact himp
    · rw [(hO x hx'.1 e).2.2.1]; exact h.db x hx'
  · have hx' := hlive x hx
    have hnv : nvF u.flags u.asg (IDX y).toNat = nvF t.flags t.asg (IDX y).toNat := by rw [hfl, hasg]
    rw [hnv]
    by_cases e : x = c
    · subst e; rw [hcK] at hy; exact h.act x hx' hcr y (hsub y hy)
    · obtain ⟨-, k2, k3, -⟩ := hO x hx'.1 e
      rw [k3] at hy; rw [k2] at hrd; exact h.act x hx' hrd y hy
  · have hx' := hlive x hx
    have hnv : nvF u.flags u.asg (IDX y).toNat = nvF t.flags t.asg (IDX y).toNat := by rw [hfl, hasg]
    rw [hnv, hfl]
    by_cases e : x = c
    · subst e; rw [hcK] at hy; exact h.ract x hx' y (hsub y hy)
    · rw [(hO x hx'.1 e).2.2.1] at hy; exact h.ract x hx' y hy
  · have hx' := hlive x hx
    by_cases e : x = c
    · subst e
      obtain ⟨y, hy, z, hz, hyz⟩ := exists_two_of_nodup hnd (by omega)
      exact Or.inr (Or.inl ⟨y, by rw [hcK]; exact hy, z, by rw [hcK]; exact hz, hyz,
        fun hf => hnf y hy ((hF y).mp hf), fun hf => hnf z hz ((hF z).mp hf)⟩)
    · obtain ⟨-, k2, k3, -⟩ := hO x hx'.1 e
      rw [k2] at hrd
      exact DGood.congr hasg k3 (h.good x hx' hrd)
  · have hx' := hlive x hx
    by_cases e : x = c
    · subst e; rw [hua, hrc] at hrd; simp at hrd
    · obtain ⟨-, k2, k3, k4⟩ := hO x hx'.1 e
      rw [k2] at hrd
      have h3' := (h.live x hx').1
      have hlits : u.arena.litsL x = t.arena.litsL x := by rw [← clauseL_eq_litsL, ← clauseL_eq_litsL]; exact k3
      have e0 : u.arena.lit x 0 = t.arena.lit x 0 := lit_eq_of_litsL_eq hlits (by rw [k4]; omega)
      have e1 : u.arena.lit x 1 = t.arena.lit x 1 := lit_eq_of_litsL_eq hlits (by rw [k4]; omega)
      rcases h.red x hx' hrd with ⟨y, hy, hyt⟩ | hnff
      · exact Or.inl ⟨y, by rw [k3]; exact hy, (hT y).mpr hyt⟩
      · right
        rw [e0, e1]
        exact ⟨fun ⟨a1, a2⟩ => hnff.1 ⟨(hF _).mp a1, by rw [← hTr]; exact a2⟩,
          fun ⟨b1, b2⟩ => hnff.2 ⟨(hF _).mp b1, by rw [← hTr]; exact b2⟩⟩
  · have e : u.lastIrredundant = t.lastIrredundant := by rw [hsh]
    exact h.li.mono e hLS x hx hrd
  · have hx' := hlive x hx
    by_cases e : x = c
    · subst e; rw [hcK]
      intro y hy hn
      exact h.taut x hx' y (hsub y hy) (hsub _ hn)
    · rw [(hO x hx'.1 e).2.2.1]; exact h.taut x hx'

end FwdDI

end Solver
end LeanKissat
