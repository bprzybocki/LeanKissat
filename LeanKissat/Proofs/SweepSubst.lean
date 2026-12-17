import LeanKissat.Proofs.FactorInv
import LeanKissat.Proofs.ElimAdd
import LeanKissat.Proofs.ElimFwdDI
import LeanKissat.Proofs.SweepStale
import LeanKissat.Proofs.SweepCore
import LeanKissat.Search.Sweep

/-!
# The substitution of `sweep_equivalence_candidates`

`substitute_connected_clauses (sweeper, lit, repr)` replaces `lit` by its representative `repr` in
the clauses connected to `lit` (dense mode, the irredundant large clauses connected). The binary
clauses `lit ∨ ¬repr` and `¬lit ∨ repr` are in the database, so every replaced clause is implied
and the new database implies the old one.

During sweeping the watch lists may hold stale large watches (`Stale`): C keeps the watch of a
shrunken clause in the list of the substituted literal, and the false literals removed from a
clause keep their watches. A stale watch is in the list of a false literal or of a literal that
is no longer a representative, so the clauses watched by an unassigned representative contain it.
-/

namespace LeanKissat
namespace Solver

variable {Φ : (Nat → Bool) → Prop}

/-! ### Watch words -/

theorem ss_large_eq {w : UInt32} (hb : watchIsBinary w = false) : w = largeWatch (watchRef w) := by
  unfold watchIsBinary WATCH_BINARY_BIT at hb; unfold largeWatch watchRef
  bv_k

theorem ss_bin_eq {w : UInt32} (hb : watchIsBinary w = true) : w = binaryWatch (watchLit w) := by
  unfold watchIsBinary WATCH_BINARY_BIT at hb; unfold binaryWatch watchLit WATCH_BINARY_BIT
  bv_k

theorem ss_large_inj {w v : UInt32} (hw : watchIsBinary w = false) (hv : watchIsBinary v = false)
    (h : watchRef w = watchRef v) : w = v := by
  rw [ss_large_eq hw, ss_large_eq hv, h]

theorem ss_bin_inj {w v : UInt32} (hw : watchIsBinary w = true) (hv : watchIsBinary v = true)
    (h : watchLit w = watchLit v) : w = v := by
  rw [ss_bin_eq hw, ss_bin_eq hv, h]

/-- `DBin` is a positive count of binary watches. -/
theorem ss_dbin_bcnt (t : Solver) (a b : Lit) : DBin t a b ↔ 0 < bcnt (t.watchesOf a).data.toList b := by
  unfold DBin bcnt
  rw [List.count_pos_iff]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨w, hw, hb, he⟩; exact ⟨w, ⟨hw, hb⟩, he⟩
  · rintro ⟨w, ⟨hw, hb⟩, he⟩; exact ⟨w, hw, hb, he⟩

/-! ### Changing the watch lists in dense mode (non-strict) -/

section Rewatch
variable {Φ : (Nat → Bool) → Prop}

/-- Another coverage predicate. -/
theorem DI.withCov {S S' : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool}
    (h : DI Φ S P conn t sb) (hc : CovP S' (bv t)) : DI Φ S' P conn t sb :=
  { h with cov := hc }

/-- The non-strict invariant. -/
theorem DI.ns {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool}
    (h : DI Φ S P conn t sb) : DI Φ S P conn t false :=
  { h with occ := fun l hl w hw hb => ⟨(h.occ l hl w hw hb).1, (h.occ l hl w hw hb).2.1, trivial⟩ }

/-- A new binary clause `(a ∨ b)` of dense mode: valid, distinct, not a tautology, implied, not
  false and active. -/
def NewBin (Φ : (Nat → Bool) → Prop) (t : Solver) (a b : Lit) : Prop :=
  t.ValidLit a ∧ t.ValidLit b ∧ a ≠ b ∧ b ≠ NOT a ∧ Implied Φ [a, b] ∧ ¬ t.IsFalse a ∧ ¬ t.IsFalse b ∧
    nvF t.flags t.asg (IDX a).toNat = false ∧ nvF t.flags t.asg (IDX b).toNat = false

theorem NewBin.symm {t : Solver} {a b : Lit} (h : NewBin Φ t a b) : NewBin Φ t b a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h2, h1, Ne.symm h3, fun e => h4 (by rw [e, NOT_NOT]), ?_, h7, h6, h9, h8⟩
  exact h5.perm (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)

/-- New watch lists with symmetric binary watches, whose new binary clauses are `NewBin`, keep the
  non-strict invariant of dense mode, given the facts on the occurrences and the coverage. -/
theorem DI.rewatch {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P conn t sb)
    (W : Array WVec) (hsz : W.size = t.watches.size)
    (hcnt : ∀ a b : Lit, bcnt (W[a.toNat]!).data.toList b = bcnt (W[b.toNat]!).data.toList a)
    (hnew : ∀ a b, DBin { t with watches := W } a b → DBin t a b ∨ NewBin Φ t a b)
    (hocc : ∀ (l : Lit), l.toNat < 2 * t.vars.toNat → ∀ w ∈ (W[l.toNat]!).data.toList, watchIsBinary w = false →
        watchRef w ∈ t.refsL ∧ t.arena.redundant (watchRef w) = false)
    (hiw : ∀ (l : Lit), 2 * t.vars.toNat ≤ l.toNat → (W[l.toNat]!).data.toList = [])
    (hconn : conn = true → ∀ r, t.LiveRef r → t.arena.redundant r = false → ∀ x ∈ t.clauseL r,
      largeWatch r ∈ (W[x.toNat]!).data.toList)
    (hcov : CovP S (bv { t with watches := W })) :
    DI Φ S P conn { t with watches := W } false := by
  generalize hT : ({ t with watches := W } : Solver) = T at hnew hcov
  have hshape : T = { t with watches := T.watches } := by rw [← hT]
  have hTW : T.watches = W := by rw [← hT]
  have hwo : ∀ l, T.watchesOf l = W[l.toNat]! := fun l => by unfold watchesOf; rw [hTW]
  have eTa : T.arena = t.arena := by rw [hshape]
  have eTasg : T.asg = t.asg := by rw [hshape]
  have eTv : T.vars = t.vars := by rw [hshape]
  have eTf : T.flags = t.flags := by rw [hshape]
  have hsym : ∀ x y : Lit, bcnt (T.watchesOf x).data.toList y = bcnt (T.watchesOf y).data.toList x := by
    intro x y; rw [hwo, hwo]; exact hcnt x y
  have hDsym : ∀ x y, DBin T x y → DBin T y x := by
    intro x y hxy; rw [ss_dbin_bcnt] at hxy ⊢; rw [← hsym]; exact hxy
  have hNB : ∀ x y, DBin T x y → (DBin t x y ∧ DBin t y x) ∨ NewBin Φ t x y := by
    intro x y hxy
    rcases hnew x y hxy with h1 | h1
    · exact Or.inl ⟨h1, (h.dbin h1).1⟩
    · exact Or.inr h1
  have hshd : SearchInv Φ (dsh T) := by
    have hdT : ∀ x y, (dsh T).BinWatched x y ↔ DBin T x y := fun x y => dsh_bin T x y
    have hY := h.shd
    have hVT : ∀ x, t.ValidLit x → (dsh T).ValidLit x := fun x hx => by
      unfold ValidLit at hx ⊢; rw [show (dsh T).vars = t.vars from eTv]; exact hx
    have hIT : ∀ c, (dsh t).InvSAt (dsh t).propagate c → (dsh T).InvSAt (dsh T).propagate c := fun c hc => by
      have ep : (dsh T).propagate = (dsh t).propagate := by rw [hshape]; rfl
      rw [ep, invSAt_congr (s := dsh t) (by show T.asg = t.asg; exact eTasg) (by rw [hshape]; rfl)]; exact hc
    refine searchInv_bin hY h.level (by rw [hshape]; rfl) (by show (gAll T.arena).Layout; rw [eTa]; exact hY.inv.layout)
      (gAll_noLive (a := t.arena) h.lay (dsh T) (by show gAll T.arena = gAll t.arena; rw [eTa]))
      (by show (gAll T.arena).chain 0 (gAll T.arena).sizeWards = (gAll t.arena).chain 0 (gAll t.arena).sizeWards; rw [eTa])
      (fun l => by rw [dsh_watchesOf, binOnly_data]; exact wordsOK_filter _)
      (fun l c r hm => absurd hm (dsh_noLarge T l c r)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun x y hxy => by
        rcases hNB x y ((hdT x y).mp hxy) with ⟨h1, -⟩ | h1
        · exact h.btaut x y h1
        · exact h1.2.2.2.1)
    · intro x y hxy
      have hxy' := (hdT x y).mp hxy
      refine ⟨(hdT y x).mpr (hDsym x y hxy'), ?_⟩
      rcases hNB x y hxy' with ⟨h1, -⟩ | h1
      · obtain ⟨-, k2, k3, k4, -⟩ := h.dbin h1
        exact ⟨hVT _ k2, hVT _ k3, k4⟩
      · exact ⟨hVT _ h1.1, hVT _ h1.2.1, h1.2.2.1⟩
    · show (t.watches.map binOnly).size ≤ (T.watches.map binOnly).size
      rw [Array.size_map, Array.size_map, hTW, hsz]; exact Nat.le_refl _
    · intro x y
      rw [dsh_entries, dsh_entries, count_bin_map, count_bin_map]
      exact hsym x y
    · intro x y hxy
      rcases hNB x y ((hdT x y).mp hxy) with ⟨h1, -⟩ | h1
      · exact (h.dbin h1).2.2.2.2.1
      · exact h1.2.2.2.2.1
    · intro x y hxy
      show nvF T.flags T.asg _ = false ∧ nvF T.flags T.asg _ = false
      rw [eTf, eTasg]
      rcases hNB x y ((hdT x y).mp hxy) with ⟨h1, -⟩ | h1
      · exact ⟨(h.dbin h1).2.2.2.2.2.1, (h.dbin h1).2.2.2.2.2.2⟩
      · exact ⟨h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2⟩
    · intro x y hxy
      rcases hNB x y ((hdT x y).mp hxy) with ⟨h1, -⟩ | h1
      · exact hIT _ (hY.invS [x, y] (Or.inr ⟨x, y, (dsh_bin t x y).mpr h1, rfl⟩))
      · have hfa := h1.2.2.2.2.2.1
        have hfb := h1.2.2.2.2.2.2.1
        refine invSAt_of_watches fun w0 w1 rest he => ?_
        simp only [List.cons.injEq] at he
        obtain ⟨e1, e2, -⟩ := he
        rw [← e1, ← e2]
        refine ⟨fun f => hfa ?_, fun f => hfb ?_⟩ <;> (unfold IsFalse at f ⊢; rw [← eTasg]; exact f)
    · intro l hl
      rw [dsh_entries, hwo, hiw l (by rw [show (dsh T).vars = t.vars from eTv] at hl; exact hl)]; rfl
  rw [hshape]
  refine ⟨by rw [← hshape]; exact hshd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, fun l hl w hw hb => ?_,
    fun l hl => ?_, h.live, h.db, h.act, h.ract, fun hc r hr hred x hx => ?_, h.good, h.red, ?_, h.li, h.fr, h.taut,
    fun x y hxy => ?_, h.rclr⟩
  · have hw' : w ∈ (W[l.toNat]!).data.toList := by rw [← hwo]; exact hw
    exact ⟨(hocc l hl w hw' hb).1, (hocc l hl w hw' hb).2, trivial⟩
  · show (T.watchesOf l).data.toList = []
    rw [hwo]; exact hiw l hl
  · show largeWatch r ∈ (T.watchesOf x).data.toList
    rw [hwo]; exact hconn hc r hr hred x hx
  · rw [← hshape]; exact hcov
  · rcases hNB x y hxy with ⟨h1, -⟩ | h1
    · exact h.btaut x y h1
    · exact h1.2.2.2.1

end Rewatch

/-! ### Replacing a connected clause in place -/

section Replace
variable {Φ : (Nat → Bool) → Prop}

/-- Replacing the live irredundant clause `c` in place by an implied clause `K` of at least three
  distinct non-false active literals, each watching `c`, keeps the non-strict invariant of dense
  mode, given the coverage. -/
theorem DI.replaceW {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P conn t sb)
    {c : Ref} (hc : t.LiveRef c) (hcr : t.arena.redundant c = false) {A : Arena} (hlay : A.Layout)
    (hch : A.chain 0 A.sizeWards = t.arena.chain 0 t.arena.sizeWards)
    (hoth : ∀ x ∈ t.arena.chain 0 t.arena.sizeWards, x ≠ c →
      A.word0 x = t.arena.word0 x ∧ A.size x = t.arena.size x ∧ A.litsL x = t.arena.litsL x)
    (hgc : A.garbage c = false) (hrc : A.redundant c = false) (hrsc : A.reason c = t.arena.reason c)
    {K : List Lit} (hK : A.litsL c = K)
    (h3 : 3 ≤ K.length) (hnd : K.Nodup) (hval : ∀ y ∈ K, t.ValidLit y) (himp : Implied Φ K)
    (hnf : ∀ y ∈ K, ¬ t.IsFalse y) (hnv : ∀ y ∈ K, nvF t.flags t.asg (IDX y).toNat = false)
    (htaut : NoTaut K) (hcw : ∀ y ∈ K, largeWatch c ∈ (t.watchesOf y).data.toList)
    (hcov : CovP S (bv { t with arena := A })) :
    DI Φ S P conn { t with arena := A } false := by
  generalize hu : ({ t with arena := A } : Solver) = u at hcov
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
  have hLS : LiveSub t u := fun x hx => ⟨hlive x hx, by
    by_cases e : x = c
    · subst e; rw [hua, hrc, hcr]
    · exact (hO x (hlive x hx).1 e).2.1⟩
  have hcl3 : 3 ≤ (u.arena.size c).toNat := by rw [hua, ← Arena.length_litsL, hK]; exact h3
  have hshd : SearchInv Φ (dsh u) := by
    have hlu : u.arena.Layout := by rw [hua]; exact hlay
    refine searchInv_sh_congr h.shd h.level (by rw [hsh]; rfl) (gAll_spec _ hlu).2.1 (sh_noLive (s := u) hlu) ?_
    show (gAll u.arena).chain 0 (gAll u.arena).sizeWards = (gAll t.arena).chain 0 (gAll t.arena).sizeWards
    rw [(gAll_spec _ hlu).2.2.1, (gAll_spec _ h.lay).2.2.1, hua, hch]
  rw [← hu] at hshd hcov ⊢
  rw [← hu] at hua hsh hrefs hasg hv hwt hfl hT hF hTr hcK hO hlive hLS hcl3
  refine ⟨hshd, by rw [hua]; exact hlay, h.level, h.incons, h.dense, h.p0, h.pconn, fun l hl w hw hb => ?_,
    fun l hl => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hrd y hy => ?_, fun x hx y hy => ?_,
    fun hcn x hx hrd y hy => ?_, fun x hx hrd => ?_, fun x hx hrd => ?_, hcov, fun x hx hrd => ?_,
    FRLe.mono (s := t) rfl hLS h.fr, fun x hx => ?_, h.btaut,
    h.rclr.mono (fun x hx => ⟨hlive x hx, by
      rw [hua]
      by_cases e : x = c
      · subst e; exact hrsc
      · exact Arena.flag_eq_of_word0 (hoth x (hlive x hx).1 e).1 _⟩)⟩
  · obtain ⟨o1, o2, -⟩ := h.occ l hl w hw hb
    refine ⟨by rw [hrefs]; exact o1, ?_, trivial⟩
    by_cases e : watchRef w = c
    · rw [e, hua, hrc]
    · rw [(hO _ o1 e).2.1]; exact o2
  · exact h.hiw l hl
  · have hx' := hlive x hx
    by_cases e : x = c
    · subst e
      refine ⟨hcl3, by rw [hcK]; exact hnd, fun y hy => ?_⟩
      rw [hcK] at hy; exact hval y hy
    · obtain ⟨-, -, k3, k4⟩ := hO x hx'.1 e
      obtain ⟨a1, a2, a3⟩ := h.live x hx'
      refine ⟨by rw [k4]; exact a1, by rw [k3]; exact a2, fun y hy => ?_⟩
      rw [k3] at hy; exact a3 y hy
  · have hx' := hlive x hx
    by_cases e : x = c
    · subst e; rw [hcK]; exact himp
    · rw [(hO x hx'.1 e).2.2.1]; exact h.db x hx'
  · have hx' := hlive x hx
    by_cases e : x = c
    · subst e; rw [hcK] at hy; exact hnv y hy
    · obtain ⟨-, k2, k3, -⟩ := hO x hx'.1 e
      rw [k3] at hy; rw [k2] at hrd; exact h.act x hx' hrd y hy
  · have hx' := hlive x hx
    by_cases e : x = c
    · subst e; rw [hcK] at hy; exact Or.inl (hnv y hy)
    · rw [(hO x hx'.1 e).2.2.1] at hy; exact h.ract x hx' y hy
  · have hx' := hlive x hx
    by_cases e : x = c
    · subst e; rw [hcK] at hy; exact hcw y hy
    · obtain ⟨-, k2, k3, -⟩ := hO x hx'.1 e
      rw [k3] at hy; rw [k2] at hrd; exact h.conn hcn x hx' hrd y hy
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
      have hlits : ({ t with arena := A } : Solver).arena.litsL x = t.arena.litsL x := by
        rw [← clauseL_eq_litsL, ← clauseL_eq_litsL]; exact k3
      have e0 : ({ t with arena := A } : Solver).arena.lit x 0 = t.arena.lit x 0 :=
        lit_eq_of_litsL_eq hlits (by rw [k4]; omega)
      have e1 : ({ t with arena := A } : Solver).arena.lit x 1 = t.arena.lit x 1 :=
        lit_eq_of_litsL_eq hlits (by rw [k4]; omega)
      rcases h.red x hx' hrd with ⟨y, hy, hyt⟩ | hnff
      · exact Or.inl ⟨y, by rw [k3]; exact hy, (hT y).mpr hyt⟩
      · right
        rw [e0, e1]
        exact ⟨fun ⟨a1, a2⟩ => hnff.1 ⟨(hF _).mp a1, by rw [← hTr]; exact a2⟩,
          fun ⟨b1, b2⟩ => hnff.2 ⟨(hF _).mp b1, by rw [← hTr]; exact b2⟩⟩
  · exact LIOK.mono (s := t) (t := { t with arena := A }) rfl hLS h.li x hx hrd
  · have hx' := hlive x hx
    by_cases e : x = c
    · subst e; rw [hcK]; exact htaut
    · rw [(hO x hx'.1 e).2.2.1]; exact h.taut x hx'

end Replace

/-! ### The arena of a shrunken substituted clause -/

section ShrinkArena

theorem wcl_size (A : Arena) (c : Ref) (K : Array Lit) (i : Nat) :
    (writeClauseLits A c K i).words.size = A.words.size := by
  fun_induction writeClauseLits A c K i with
  | case1 A i h ih => rw [ih]; unfold Arena.setLit; simp only [U32Vec.size_set!]
  | case2 => rfl

theorem wcl_out (A : Arena) (c : Ref) (K : Array Lit) (i j : Nat)
    (hj : ∀ k, i ≤ k → k < K.size → j ≠ Arena.litPos c k) :
    (writeClauseLits A c K i).words.get! j = A.words.get! j := by
  fun_induction writeClauseLits A c K i with
  | case1 A i h ih =>
    rw [ih (fun k h1 h2 => hj k (by omega) h2)]
    unfold Arena.setLit
    exact U32Vec.get!_set!_ne _ _ _ _ (fun e => hj i (Nat.le_refl _) h e.symm)
  | case2 => rfl

theorem wcl_lit (A : Arena) (c : Ref) (K : Array Lit) (i k : Nat) (hik : i ≤ k) (hk : k < K.size)
    (hb : Arena.litPos c k < A.words.size) : (writeClauseLits A c K i).lit c k = K[k] := by
  fun_induction writeClauseLits A c K i with
  | case1 A i h ih =>
    by_cases e : k = i
    · subst e
      unfold Arena.lit
      rw [wcl_out _ _ _ _ _ (fun k' h1 _ e' => by unfold Arena.litPos at e'; omega)]
      have := Arena.lit_setLit A c k k K[k] hb
      unfold Arena.lit at this; rw [this, ite_eq_left rfl]
    · exact ih (by omega) (by unfold Arena.setLit; simp only [U32Vec.size_set!]; exact hb)
  | case2 A i h => omega

/-- The arena writes of `substShrink`. -/
def sshA (A : Arena) (c : Ref) (K : Array Lit) : Arena :=
  if K.size < (A.size c).toNat then
    if !(((writeClauseLits A c K 0).setSize c (UInt32.ofNat K.size)).setSearched c 2).shrunken c then
      ((((writeClauseLits A c K 0).setSize c (UInt32.ofNat K.size)).setSearched c 2).setShrunken c true).setLit c
        ((A.size c).toNat - 1) INVALID_LIT
    else ((writeClauseLits A c K 0).setSize c (UInt32.ofNat K.size)).setSearched c 2
  else writeClauseLits A c K 0

theorem wcl_word0 (A : Arena) (c : Ref) (K : Array Lit) : (writeClauseLits A c K 0).word0 c = A.word0 c :=
  wcl_out _ _ _ _ _ (fun k _ _ e => by unfold Arena.litPos Arena.base at e; omega)

theorem wcl_sz (A : Arena) (c : Ref) (K : Array Lit) : (writeClauseLits A c K 0).size c = A.size c :=
  wcl_out _ _ _ _ _ (fun k _ _ e => by unfold Arena.litPos Arena.base at e; omega)

theorem substShrink_eq (t : Solver) (c : Ref) (K : Array Lit) (hr : t.arena.redundant c = false) :
    substShrink t c K = { t with arena := sshA t.arena c K } := by
  have hr2 : (((writeClauseLits t.arena c K 0).setSize c (UInt32.ofNat K.size)).setSearched c 2).redundant c = false := by
    unfold Arena.redundant Arena.flag
    rw [Arena.word0_setSearched, Arena.word0_setSize, wcl_word0]; exact hr
  unfold substShrink sshA
  dsimp only
  by_cases h1 : K.size < (t.arena.size c).toNat
  · rw [ite_eq_left h1, ite_eq_left h1]
    simp only [hr2, Bool.false_and, Bool.false_eq_true, ite_false]
    split <;> rfl
  · rw [ite_eq_right h1, ite_eq_right h1]

/-- A clause whose header and literal slots are rewritten, keeping its extent, its garbage,
  redundant and reason bits, with the literals `K`. -/
theorem ssh_core {A B : Arena} (hl : A.Layout) {c : Ref} (hc : c ∈ A.chain 0 A.sizeWards) {K : List Lit}
    (hsz : B.words.size = A.words.size) (hout : Arena.OutEq A B c) (hext : B.ext c = A.ext c) (hterm : B.TermOK c)
    (hgr : (B.word0 c &&& Arena.grMask) = (A.word0 c &&& Arena.grMask))
    (hs : (B.size c).toNat = K.length) (hk : ∀ k (hk : k < K.length), B.lit c k = K[k]) :
    B.Layout ∧ B.chain 0 B.sizeWards = A.chain 0 A.sizeWards ∧
    (∀ x ∈ A.chain 0 A.sizeWards, x ≠ c → B.word0 x = A.word0 x ∧ B.size x = A.size x ∧ B.litsL x = A.litsL x) ∧
    B.garbage c = A.garbage c ∧ B.redundant c = A.redundant c ∧ B.litsL c = K ∧ B.reason c = A.reason c := by
  obtain ⟨L1, -, L3, L4⟩ := Arena.shrink_layout hl hc hsz hout hext hterm
  obtain ⟨f1, f2⟩ := Arena.gr_flags (a := A) (b := B) (x := c) hgr
  have f3 := Arena.gr_reason (a := A) (b := B) (x := c) hgr
  refine ⟨L1, L3, fun x hx hne => ⟨(L4 x hx hne).1, (L4 x hx hne).2.1, (L4 x hx hne).2.2.1⟩, f1, f2, ?_, f3⟩
  apply List.ext_getElem
  · rw [Arena.length_litsL, hs]
  · intro k h1 h2
    rw [Arena.getElem_litsL]
    exact hk k h2

theorem sshA_spec {A : Arena} (hl : A.Layout) {c : Ref} (hc : c ∈ A.chain 0 A.sizeWards) {K : Array Lit}
    (hK : K.size ≤ (A.size c).toNat) (hvalid : ∀ k, k < (A.size c).toNat → A.lit c k ≠ INVALID_LIT) :
    (sshA A c K).Layout ∧ (sshA A c K).chain 0 (sshA A c K).sizeWards = A.chain 0 A.sizeWards ∧
    (∀ x ∈ A.chain 0 A.sizeWards, x ≠ c → (sshA A c K).word0 x = A.word0 x ∧
      (sshA A c K).size x = A.size x ∧ (sshA A c K).litsL x = A.litsL x) ∧
    (sshA A c K).garbage c = A.garbage c ∧ (sshA A c K).redundant c = A.redundant c ∧
    (sshA A c K).litsL c = K.toList ∧ (sshA A c K).reason c = A.reason c := by
  have hb := hl.mem_bounds hc
  have hm4 := hl.mult4
  have hfe := Arena.fits_ext' A c
  have hnE := Arena.size_le_ext A c
  have hT := hl.termOK hc
  generalize hn : (A.size c).toNat = n at hK hvalid hnE
  generalize hE : A.ext c = E at hb hfe hnE hT
  have hwsz := wcl_size A c K 0
  have hw0 := wcl_word0 A c K
  have hwsz' := wcl_sz A c K
  have hwout : ∀ j, (∀ k, k < K.size → j ≠ Arena.litPos c k) → (writeClauseLits A c K 0).words.get! j = A.words.get! j :=
    fun j hj => wcl_out _ _ _ _ _ (fun k _ h2 => hj k h2)
  have hwlit : ∀ k (h : k < K.size), (writeClauseLits A c K 0).lit c k = K[k] := fun k h =>
    wcl_lit _ _ _ _ _ (Nat.zero_le _) h (by unfold Arena.litPos Arena.base; omega)
  have hwlit' : ∀ k, K.size ≤ k → (writeClauseLits A c K 0).lit c k = A.lit c k := fun k hk =>
    hwout _ (fun k' hk' e => by unfold Arena.litPos at e; omega)
  have hKl : K.size < 2 ^ 32 := by have := UInt32.toNat_lt (A.size c); omega
  have hgk : ∀ k (h : k < K.toList.length), K[k]'(by simpa using h) = K.toList[k] := fun k h => by simp
  unfold sshA
  rw [hn]
  by_cases h1 : K.size < n
  · rw [ite_eq_left h1]
    generalize hA2 : ((writeClauseLits A c K 0).setSize c (UInt32.ofNat K.size)).setSearched c 2 = A2
    have h2sz : A2.words.size = A.words.size := by
      rw [← hA2]; unfold Arena.setSearched Arena.setSize; simp only [U32Vec.size_set!]; exact hwsz
    have h2w0 : A2.word0 c = A.word0 c := by rw [← hA2, Arena.word0_setSearched, Arena.word0_setSize, hw0]
    have h2size : A2.size c = UInt32.ofNat K.size := by
      rw [← hA2, Arena.size_setSearched, Arena.size_setSize _ _ _ (by rw [hwsz]; unfold Arena.base; omega)]
    have h2sN : (A2.size c).toNat = K.size := by rw [h2size, UInt32.toNat_ofNat_of_lt' hKl]
    have h2lit : ∀ k, A2.lit c k = (writeClauseLits A c K 0).lit c k := fun k => by
      rw [← hA2, Arena.lit_setSearched, Arena.lit_setSize]
    have h2out : ∀ j, (j < Arena.base c ∨ Arena.litPos c n ≤ j) → A2.words.get! j = A.words.get! j := by
      intro j hj
      rw [← hA2]; unfold Arena.setSearched Arena.setSize; dsimp only
      rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold Arena.litPos Arena.base at *; omega),
        U32Vec.get!_set!_ne _ _ _ _ (by unfold Arena.litPos Arena.base at *; omega)]
      exact hwout j (fun k hk e => by unfold Arena.litPos Arena.base at *; omega)
    have h2sh : A2.shrunken c = A.shrunken c := by unfold Arena.shrunken Arena.flag; rw [h2w0]
    cases hs0 : A.shrunken c
    · rw [h2sh, hs0]
      simp only [Bool.not_false, ite_true]
      have hEn : E = n := by rw [← hE, Arena.ext_of_not_shrunken _ _ hs0, hn]
      subst hEn
      have hpos : Arena.litPos c (E - 1) < A2.words.size := by rw [h2sz]; unfold Arena.litPos Arena.base; omega
      have hbase : Arena.base c < A2.words.size := by rw [h2sz]; unfold Arena.base; omega
      have hBsz := hdr1_size A2 c (E - 1)
      have hBw := hdr1_word0 A2 c (E - 1) hbase
      have hBs : (((A2.setShrunken c true).setLit c (E - 1) INVALID_LIT).size c).toNat = K.size := by
        rw [hdr1_sz, h2sN]
      have hBl := hdr1_lit A2 c (E - 1)
      have hBsh : ((A2.setShrunken c true).setLit c (E - 1) INVALID_LIT).shrunken c = true := by
        unfold Arena.shrunken Arena.flag; rw [hBw]; exact Arena.shrunken_or _
      obtain ⟨hext, hterm⟩ := Arena.ext_shrunk hBsh (E := E) (by rw [hBs]; exact h1)
        (by rw [hBsz, h2sz]; unfold Arena.litPos Arena.base; omega)
        (fun k hk1 hk2 => by
          rw [hBl k hpos, ite_eq_right (by omega), h2lit, hwlit' k (by rw [hBs] at hk1; exact hk1)]
          exact hvalid k (by omega))
        (by rw [hBl _ hpos, ite_eq_left rfl])
      refine ssh_core hl hc (by rw [hBsz, h2sz]) (fun j hj => ?_) (by rw [hext, hE]) hterm ?_ (by simpa using hBs)
        (fun k hk => ?_)
      · rw [hE] at hj
        rw [hdr1_get _ _ _ _ (by unfold Arena.litPos Arena.base at *; omega) (by unfold Arena.litPos Arena.base at *; omega)]
        exact h2out j hj
      · rw [hBw, Arena.gr_setShrunken, h2w0]
      · have hk' : k < K.size := by simpa using hk
        rw [hBl k hpos, ite_eq_right (by omega), h2lit, hwlit k hk', hgk k hk]
    · rw [h2sh, hs0]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      obtain ⟨t1, t2, t3⟩ := hT hs0
      rw [hn, hE] at t1; rw [hE] at t2 t3
      have hA2sh : A2.shrunken c = true := by rw [h2sh, hs0]
      obtain ⟨hext, hterm⟩ := Arena.ext_shrunk hA2sh (E := E) (by rw [h2sN]; omega)
        (by rw [h2sz]; exact t2)
        (fun k hk1 hk2 => by
          rw [h2lit, hwlit' k (by rw [h2sN] at hk1; exact hk1)]
          by_cases hk : k < n
          · exact hvalid k hk
          · rw [← hE] at hk2; exact Arena.tail_valid A c hs0 k (by omega) (by omega))
        (by rw [h2lit, hwlit' _ (by omega)]; exact t3)
      refine ssh_core hl hc h2sz (fun j hj => ?_) (by rw [hext, hE]) hterm (by rw [h2w0]) (by simpa using h2sN)
        (fun k hk => ?_)
      · rw [hE] at hj
        exact h2out j (by unfold Arena.litPos Arena.base at *; omega)
      · have hk' : k < K.size := by simpa using hk
        rw [h2lit, hwlit k hk', hgk k hk]
  · rw [ite_eq_right h1]
    have hKn : K.size = n := by omega
    have hsh : (writeClauseLits A c K 0).shrunken c = A.shrunken c := by
      unfold Arena.shrunken Arena.flag; rw [hw0]
    obtain ⟨hext, hterm⟩ := Arena.ext_congr (a := A) (b := writeClauseLits A c K 0) (x := c) hsh hwsz' hT
      (fun j hj1 hj2 => hwout _ (fun k hk e => by unfold Arena.litPos at e; omega))
    refine ssh_core hl hc hwsz (fun j hj => ?_) hext hterm (by rw [hw0]) (by rw [hwsz', hn]; simp [hKn])
      (fun k hk => ?_)
    · rw [hE] at hj
      exact hwout j (fun k hk e => by unfold Arena.litPos Arena.base at *; omega)
    · have hk' : k < K.size := by simpa using hk
      rw [hwlit k hk', hgk k hk]

end ShrinkArena

/-! ### The literals of a substituted clause -/

section Lits

/-- The literals that `substClauseLits` keeps for a literal `y` of the clause. -/
def sclF (s : Solver) (lit repr : Lit) (y : Lit) : List Lit :=
  if y = lit then [repr] else if y = repr then [] else if vNeg (s.value y) = true then [] else [y]

theorem drop_clauseL_cons (s : Solver) (c : Ref) {i : Nat} (hi : i < (s.arena.size c).toNat) :
    (s.clauseL c).drop i = s.arena.lit c i :: (s.clauseL c).drop (i + 1) := by
  have hi' : i < (s.clauseL c).length := by rw [clauseL_length]; exact hi
  rw [List.drop_eq_getElem_cons hi', clauseL_getElem]

theorem drop_clauseL_nil (s : Solver) (c : Ref) {i : Nat} (hi : ¬ i < (s.arena.size c).toNat) :
    (s.clauseL c).drop i = [] := by
  apply List.drop_eq_nil_of_le; rw [clauseL_length]; omega

theorem substClauseLits_none (s : Solver) (c : Ref) (lit repr : Lit) (i : Nat) (clause : Array Lit) (already : Bool)
    (h : substClauseLits s c lit repr i clause already = none) :
    ∃ y ∈ (s.clauseL c).drop i, y ≠ lit ∧ y ≠ repr ∧ (y = NOT repr ∨ vPos (s.value y) = true) := by
  fun_induction substClauseLits s c lit repr i clause already with
  | case1 i clause already hi other hl ih =>
    obtain ⟨y, hy, hy'⟩ := ih h
    exact ⟨y, by rw [drop_clauseL_cons s c hi]; exact List.mem_cons_of_mem _ hy, hy'⟩
  | case2 i clause already hi other hl hr ih =>
    obtain ⟨y, hy, hy'⟩ := ih h
    exact ⟨y, by rw [drop_clauseL_cons s c hi]; exact List.mem_cons_of_mem _ hy, hy'⟩
  | case3 i clause already hi other hl hr hn =>
    simp only [beq_iff_eq] at hl hr hn
    exact ⟨other, by rw [drop_clauseL_cons s c hi]; exact List.mem_cons_self, hl, hr, Or.inl hn⟩
  | case4 i clause already hi other hl hr hn tmp hf ih =>
    obtain ⟨y, hy, hy'⟩ := ih h
    exact ⟨y, by rw [drop_clauseL_cons s c hi]; exact List.mem_cons_of_mem _ hy, hy'⟩
  | case5 i clause already hi other hl hr hn tmp hf ht =>
    simp only [beq_iff_eq] at hl hr
    exact ⟨other, by rw [drop_clauseL_cons s c hi]; exact List.mem_cons_self, hl, hr, Or.inr ht⟩
  | case6 i clause already hi other hl hr hn tmp hf ht ih =>
    obtain ⟨y, hy, hy'⟩ := ih h
    exact ⟨y, by rw [drop_clauseL_cons s c hi]; exact List.mem_cons_of_mem _ hy, hy'⟩
  | case7 i clause already hi => cases h

theorem ss_vneg_vpos : ∀ v : UInt8, vNeg v = true → vPos v = false := by decide

theorem substClauseLits_some (s : Solver) (c : Ref) (lit repr : Lit) (hne : lit ≠ repr) (i : Nat) (clause : Array Lit)
    (already : Bool) {K : Array Lit} {b : Bool} (h : substClauseLits s c lit repr i clause already = some (K, b)) :
    K.toList = clause.toList ++ ((s.clauseL c).drop i).flatMap (sclF s lit repr) ∧
    (b = true ↔ (already = true ∨ repr ∈ (s.clauseL c).drop i)) ∧
    ∀ y ∈ (s.clauseL c).drop i, y ≠ lit → y ≠ repr → y ≠ NOT repr ∧ vPos (s.value y) = false := by
  fun_induction substClauseLits s c lit repr i clause already with
  | case1 i clause already hi other hl ih =>
    obtain ⟨e1, e2, e3⟩ := ih h
    simp only [beq_iff_eq] at hl
    have hl : s.arena.lit c i = lit := hl
    rw [drop_clauseL_cons s c hi]
    refine ⟨by rw [e1, List.flatMap_cons]; simp [sclF, hl], ?_, fun y hy => ?_⟩
    · rw [e2]; constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · rintro (h1 | h1)
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with h1 | h1
          · exact absurd (h1.trans hl) (Ne.symm hne)
          · exact Or.inr h1
    · rcases List.mem_cons.mp hy with rfl | hy
      · intro e; exact absurd hl e
      · exact e3 y hy
  | case2 i clause already hi other hl hr ih =>
    obtain ⟨e1, e2, e3⟩ := ih h
    simp only [beq_iff_eq] at hl hr
    have hl : s.arena.lit c i ≠ lit := hl
    have hr : s.arena.lit c i = repr := hr
    rw [drop_clauseL_cons s c hi]
    refine ⟨by rw [e1, List.flatMap_cons]; simp [sclF, hr, Ne.symm hne], ?_, fun y hy => ?_⟩
    · rw [e2]; exact ⟨fun _ => Or.inr (by rw [← hr]; exact List.mem_cons_self), fun _ => Or.inl rfl⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · intro _ e; exact absurd hr e
      · exact e3 y hy
  | case3 i clause already hi other hl hr hn => cases h
  | case4 i clause already hi other hl hr hn tmp hf ih =>
    obtain ⟨e1, e2, e3⟩ := ih h
    simp only [beq_iff_eq] at hl hr hn
    have hl : s.arena.lit c i ≠ lit := hl
    have hr : s.arena.lit c i ≠ repr := hr
    have hn : s.arena.lit c i ≠ NOT repr := hn
    rw [drop_clauseL_cons s c hi]
    refine ⟨by rw [e1, List.flatMap_cons]; simp [sclF, hl, hr, show vNeg (s.value (s.arena.lit c i)) = true from hf], ?_, fun y hy => ?_⟩
    · rw [e2]; constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · rintro (h1 | h1)
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with h1 | h1
          · exact absurd h1.symm hr
          · exact Or.inr h1
    · rcases List.mem_cons.mp hy with rfl | hy
      · intro _ _; exact ⟨hn, ss_vneg_vpos _ hf⟩
      · exact e3 y hy
  | case5 i clause already hi other hl hr hn tmp hf ht => cases h
  | case6 i clause already hi other hl hr hn tmp hf ht ih =>
    obtain ⟨e1, e2, e3⟩ := ih h
    simp only [beq_iff_eq] at hl hr hn
    have hl : s.arena.lit c i ≠ lit := hl
    have hr : s.arena.lit c i ≠ repr := hr
    have hn : s.arena.lit c i ≠ NOT repr := hn
    rw [drop_clauseL_cons s c hi]
    refine ⟨by rw [e1, List.flatMap_cons]; simp [sclF, hl, hr, show ¬ vNeg (s.value (s.arena.lit c i)) = true from hf]; rfl, ?_, fun y hy => ?_⟩
    · rw [e2]; constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · rintro (h1 | h1)
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with h1 | h1
          · exact absurd h1.symm hr
          · exact Or.inr h1
    · rcases List.mem_cons.mp hy with rfl | hy
      · intro _ _; exact ⟨hn, by simpa using ht⟩
      · exact e3 y hy
  | case7 i clause already hi =>
    cases h
    rw [drop_clauseL_nil s c hi]
    exact ⟨by simp, by simp, fun y hy => by simp at hy⟩

end Lits

/-! ### Substituting a watch -/

theorem substituteLargeWatch_gen (ws : WVec) (src dst : UInt32) (i : Nat) :
    (∃ A B, ws.data.toList.drop i = A ++ src :: B ∧ src ∉ A ∧
      (substituteLargeWatch ws src dst i).data.toList = ws.data.toList.take i ++ A ++ dst :: B) ∨
    (src ∉ ws.data.toList.drop i ∧ substituteLargeWatch ws src dst i = ws) := by
  fun_induction substituteLargeWatch ws src dst i with
  | case1 i hi hne ih =>
    have hi' : i < ws.data.toList.length := by rw [Array.length_toList]; exact hi
    have hg : ws.data.toList[i] = ws[i] := by show ws.data.toList[i] = ws.data[i]; simp
    have hne' : ws[i] ≠ src := bne_iff_ne.mp hne
    rcases ih with ⟨A, B, e1, e2, e3⟩ | ⟨e1, e2⟩
    · refine Or.inl ⟨ws[i] :: A, B, ?_, ?_, ?_⟩
      · rw [List.drop_eq_getElem_cons hi', hg, e1]; rfl
      · simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hne', e2⟩
      · rw [e3, List.take_add_one, List.getElem?_eq_getElem hi', hg]; simp
    · refine Or.inr ⟨?_, e2⟩
      rw [List.drop_eq_getElem_cons hi', hg]
      simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hne', e1⟩
  | case2 i hi he =>
    have hi' : i < ws.data.toList.length := by rw [Array.length_toList]; exact hi
    have hg : ws.data.toList[i] = ws[i] := by show ws.data.toList[i] = ws.data[i]; simp
    have he' : ws[i] = src := Decidable.byContradiction (fun h' => he (bne_iff_ne.mpr h'))
    refine Or.inl ⟨[], ws.data.toList.drop (i + 1), ?_, by simp, ?_⟩
    · rw [List.drop_eq_getElem_cons hi', hg, he']; rfl
    · show (ws.data.set! i dst).toList = _
      rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.set_eq_take_append_cons_drop,
        ite_eq_left hi']
      simp
  | case3 i hi =>
    exact Or.inr ⟨by rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; unfold WVec.size at hi; omega)]; simp, rfl⟩

theorem substituteLargeWatch_spec (ws : WVec) (src dst : UInt32) :
    (∃ A B, ws.data.toList = A ++ src :: B ∧ src ∉ A ∧
      (substituteLargeWatch ws src dst 0).data.toList = A ++ dst :: B) ∨
    (src ∉ ws.data.toList ∧ substituteLargeWatch ws src dst 0 = ws) := by
  rcases substituteLargeWatch_gen ws src dst 0 with ⟨A, B, e1, e2, e3⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨A, B, by simpa using e1, e2, by simpa using e3⟩
  · exact Or.inr ⟨by simpa using e1, e2⟩

/-! ### Variables -/

theorem ss_var_NOT (x : Lit) : (NOT x).toNat / 2 = x.toNat / 2 := by
  rw [← sw_IDX_toNat, ← sw_IDX_toNat, IDX_NOT]

theorem ss_ne_of_var {x y : Lit} (h : x.toNat / 2 ≠ y.toNat / 2) : x ≠ y ∧ x ≠ NOT y :=
  ⟨fun e => h (by rw [e]), fun e => h (by rw [e, ss_var_NOT])⟩

theorem ss_var_of_ne {x y : Lit} (h1 : x ≠ y) (h2 : x ≠ NOT y) : x.toNat / 2 ≠ y.toNat / 2 := by
  intro e
  have e' : IDX x = IDX y := by apply UInt32.toNat_inj.mp; rw [sw_IDX_toNat, sw_IDX_toNat, e]
  rcases (IDX_eq_iff x y).mp e' with e'' | e''
  · exact h1 e''
  · exact h2 e''

theorem ss_div_iff (x y : Lit) : x / 2 ≠ y / 2 ↔ x.toNat / 2 ≠ y.toNat / 2 := by
  constructor
  · intro h e; apply h; apply UInt32.toNat_inj.mp; rw [sw_div2_toNat, sw_div2_toNat, e]
  · intro h e; apply h; rw [← sw_div2_toNat, ← sw_div2_toNat, e]

/-! ### The virtual state -/

/-- The state `t` with the watch list `L` for `lit` and the delayed watches `dl` pushed to the list of
  `repr`. -/
def VSt (t : Solver) (lit repr : Lit) (L : List UInt32) (dl : Array UInt32) : Solver :=
  (t.modifyWatches lit (fun _ => ⟨L.toArray⟩)).modifyWatches repr (fun x => ⟨x.data ++ dl⟩)

theorem VS_shape (t : Solver) (lit repr : Lit) (L : List UInt32) (dl : Array UInt32) :
    VSt t lit repr L dl = { t with watches := (VSt t lit repr L dl).watches } := rfl

theorem VS_size (t : Solver) (lit repr : Lit) (L : List UInt32) (dl : Array UInt32) :
    (VSt t lit repr L dl).watches.size = t.watches.size := by
  unfold VSt; rw [modifyWatches_size, modifyWatches_size]

theorem VS_wo (t : Solver) {lit repr : Lit} (L : List UInt32) (dl : Array UInt32) (hl : lit.toNat < t.watches.size)
    (hr : repr.toNat < t.watches.size) (hne : lit ≠ repr) (x : Lit) :
    ((VSt t lit repr L dl).watchesOf x).data.toList =
      if x = lit then L else if x = repr then (t.watchesOf repr).data.toList ++ dl.toList else (t.watchesOf x).data.toList := by
  unfold VSt
  rw [modifyWatches_watchesOf _ _ _ (by rw [modifyWatches_size]; exact hr), modifyWatches_watchesOf _ _ _ hl,
    modifyWatches_watchesOf _ _ _ hl]
  by_cases e1 : x = lit
  · subst e1; simp [hne]
  · by_cases e2 : x = repr
    · subst e2; simp [e1]
    · simp [e1, e2]

/-! ### Large watches and their transfer -/

/-- The live large watches of a list. -/
def ss_lf (V : Solver) (l : Lit) : List UInt32 :=
  (V.watchesOf l).data.toList.filter (fun w => !watchIsBinary w && !V.arena.garbage (watchRef w))

/-- `Stale` for a state whose live large watches were live large watches before (with the same
  clause membership) or satisfy `Stale` directly. -/
theorem Stale.transfer {V V' : Solver} {N : Lit → Prop} (h : Stale V N) (hv : V'.vars = V.vars)
    (hF : ∀ l, V.IsFalse l → V'.IsFalse l)
    (hw : ∀ (l : Lit), l.toNat < 2 * V.vars.toNat → ∀ w ∈ (V'.watchesOf l).data.toList, watchIsBinary w = false →
      V'.arena.garbage (watchRef w) = false →
      (w ∈ (V.watchesOf l).data.toList ∧ V.arena.garbage (watchRef w) = false ∧
        (l ∈ V.clauseL (watchRef w) → l ∈ V'.clauseL (watchRef w) ∨ V'.IsFalse l ∨ N l)) ∨
      l ∈ V'.clauseL (watchRef w) ∨ V'.IsFalse l ∨ N l) : Stale V' N := by
  intro l hl w hw' hb hg
  rw [hv] at hl
  rcases hw l hl w hw' hb hg with ⟨h1, h2, h3⟩ | h1
  · rcases h l hl w h1 hb h2 with e | e | e
    · exact h3 e
    · exact Or.inr (Or.inl (hF l e))
    · exact Or.inr (Or.inr e)
  · exact h1

/-- `Uniq` for a state whose live large watches of each list are a sublist of those before, or
  pairwise distinct. -/
theorem Uniq.transfer {V V' : Solver} {N : Lit → Prop} (h : Uniq V N) (hv : V'.vars = V.vars)
    (hF : ∀ l, V.IsFalse l → V'.IsFalse l)
    (hs : ∀ (l : Lit), l.toNat < 2 * V.vars.toNat → ¬ V'.IsFalse l → ¬ N l → (ss_lf V' l).Nodup ∨ (ss_lf V' l).Sublist (ss_lf V l)) :
    Uniq V' N := by
  intro l hl hf hn
  rw [hv] at hl
  rcases hs l hl hf hn with e | e
  · exact e
  · exact e.nodup (h l hl (fun e' => hf (hF l e')) hn)

/-- `EnvOK` for a state whose watched clauses were watched, whose new binary watches are fine, and
  whose clauses other than `c0` are unchanged. -/
theorem EnvOK.transfer {V V' : Solver} (h : EnvOK V) (hv : V'.vars = V.vars)
    (hW : ∀ c, EnvWatched V' c → EnvWatched V c)
    (hbin : ∀ (l : Lit), l.toNat < 2 * V.vars.toNat → ∀ w ∈ (V'.watchesOf l).data.toList, watchIsBinary w = true →
      w ∈ (V.watchesOf l).data.toList ∨ ((watchLit w).toNat < 2 * V.vars.toNat ∧ watchLit w / 2 ≠ l / 2))
    (c0 : Ref)
    (hoth : ∀ c, EnvWatched V c → c ≠ c0 → V'.arena.size c = V.arena.size c ∧
      ∀ i, i < (V.arena.size c).toNat → V'.arena.lit c i = V.arena.lit c i)
    (hc0 : EnvWatched V c0 → (V'.arena.size c0).toNat ≤ (V.arena.size c0).toNat ∧
      (∀ i, i < (V'.arena.size c0).toNat → (V'.arena.lit c0 i).toNat < 2 * V.vars.toNat) ∧
      ((List.range (V'.arena.size c0).toNat).map (V'.arena.lit c0)).Pairwise (fun a b => a / 2 ≠ b / 2)) :
    EnvOK V' := by
  refine ⟨hv ▸ h.vars, fun l hl w hw hb => ?_, fun c hc i hi => ?_, fun c hc => ?_, fun c r hc hr i hi => ?_⟩
  · rw [hv] at hl ⊢
    rcases hbin l hl w hw hb with e | e
    · exact h.bin l hl w e hb
    · exact e
  · have hc' := hW c hc
    rw [hv]
    by_cases e : c = c0
    · subst e; exact (hc0 hc').2.1 i hi
    · obtain ⟨e1, e2⟩ := hoth c hc' e
      rw [e1] at hi; rw [e2 i hi]; exact h.lits c hc' i hi
  · have hc' := hW c hc
    by_cases e : c = c0
    · subst e; exact (hc0 hc').2.2
    · obtain ⟨e1, e2⟩ := hoth c hc' e
      rw [e1]
      have : (List.range (V.arena.size c).toNat).map (V'.arena.lit c) =
          (List.range (V.arena.size c).toNat).map (V.arena.lit c) :=
        List.map_congr_left (fun i hi => e2 i (List.mem_range.mp hi))
      rw [this]; exact h.dist c hc'
  · have hc' := hW c hc
    have hle : (V'.arena.size c).toNat ≤ (V.arena.size c).toNat := by
      by_cases e : c = c0
      · subst e; exact (hc0 hc').1
      · rw [(hoth c hc' e).1]; exact Nat.le_refl _
    exact h.sep c r hc' (hW r hr) i (by omega)

/-! ### Coverage -/

section Cov
variable {Φ : (Nat → Bool) → Prop}

theorem tau_large {V : Solver} {τ : Lit → Bool} (h : TauOK (bv V) τ) {r : Ref} (hr : V.LiveRef r)
    (hred : V.arena.redundant r = false) : ∃ x ∈ V.clauseL r, τ x = true :=
  h.irr _ (Or.inl ⟨r, hr, hred, rfl⟩)

theorem tau_bin {V : Solver} {τ : Lit → Bool} (h : TauOK (bv V) τ) {a b : Lit} (hab : DBin V a b) :
    τ a = true ∨ τ b = true := by
  obtain ⟨x, hx, hv⟩ := h.irr [a, b] (Or.inr ⟨a, b, (bv_bin V a b).mpr hab, rfl⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inl hv
  · exact Or.inr hv

theorem tau_eqv {V : Solver} {τ : Lit → Bool} (h : TauOK (bv V) τ) {a b : Lit} (h1 : DBin V a (NOT b))
    (h2 : DBin V (NOT a) b) : τ a = τ b := by
  have n1 := h.neg a; have n2 := h.neg b
  rcases tau_bin h h1 with e1 | e1 <;> rcases tau_bin h h2 with e2 | e2
  · rw [n1, e1] at e2; simp at e2
  · rw [e1, e2]
  · rw [n2] at e1; rw [n1] at e2
    cases ha : τ a <;> cases hb : τ b <;> simp_all
  · rw [n2, e2] at e1; simp at e1

/-- Coverage for a state with the same assignment, import maps and extension stack, whose models
  satisfy the irredundant clauses of the state before. -/
theorem trel_bv {V V' : Solver} (ha : V'.asg = V.asg) (hi : V'.importLit = V.importLit)
    (hb : V'.importBits = V.importBits) (he : V'.extend = V.extend)
    (hsat : ∀ τ, TauOK (bv V') τ → (∀ r, V.LiveRef r → V.arena.redundant r = false → ∃ x ∈ V.clauseL r, τ x = true) ∧
      (∀ a b, DBin V a b → τ a = true ∨ τ b = true)) : TRel (bv V) (bv V') := by
  refine TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y ?_⟩) hi hb he
  · obtain ⟨h1, h2⟩ := hsat τ hτ
    rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact h1 r hr hred
    · rcases h2 a b ((bv_bin V a b).mp hab) with e | e
      · exact ⟨a, by simp, e⟩
      · exact ⟨b, by simp, e⟩
  · have e : (bv V').asg = (bv V).asg := ha
    unfold RootTrue IsTrue lvl at hy ⊢
    rw [e]; exact hy

theorem implied_subst {C K : List Lit} {lit repr : Lit} (hC : Implied Φ C) (hb : Implied Φ [NOT lit, repr])
    (hK : ∀ y ∈ C, y = lit ∨ y ∈ K ∨ Implied Φ [NOT y]) (hl : lit ∈ C → repr ∈ K) : Implied Φ K := by
  intro β hβ
  obtain ⟨x, hx, hv⟩ := hC β hβ
  rcases hK x hx with rfl | e | e
  · obtain ⟨z, hz, hz'⟩ := hb β hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · rw [litVal_NOT, hv] at hz'; simp at hz'
    · exact ⟨z, hl hx, hz'⟩
  · exact ⟨x, e, hv⟩
  · obtain ⟨z, hz, hz'⟩ := e β hβ
    simp at hz; subst hz; rw [litVal_NOT, hv] at hz'; simp at hz'

theorem tau_subst {τ : Lit → Bool} {lit repr : Lit} (heq : τ lit = τ repr) {C K : List Lit}
    (hK : ∀ y ∈ K, y ∈ C ∨ y = repr) (hl : lit ∈ C) (hs : ∃ x ∈ K, τ x = true) : ∃ x ∈ C, τ x = true := by
  obtain ⟨x, hx, hv⟩ := hs
  rcases hK x hx with e | rfl
  · exact ⟨x, e, hv⟩
  · exact ⟨lit, hl, by rw [heq]; exact hv⟩

end Cov

/-! ### The states of the substitution loop -/

/-- The state `s` with another arena, watch lists, flags and statistics. -/
def mkS (s : Solver) (A : Arena) (W : Array WVec) (F : U32Vec) (St : Counters) : Solver :=
  { s with arena := A, watches := W, flags := F, stats := St }

/-- The virtual watch lists: `L` for `lit`, and the delayed watches `dl` pushed to the list of
  `repr`. -/
def VW (W : Array WVec) (lit repr : Lit) (L : List UInt32) (dl : Array UInt32) : Array WVec :=
  (W.modify lit.toNat (fun _ => ⟨L.toArray⟩)).modify repr.toNat (fun x => ⟨x.data ++ dl⟩)

theorem VSt_eq (t : Solver) (lit repr : Lit) (L : List UInt32) (dl : Array UInt32) :
    VSt t lit repr L dl = { t with watches := VW t.watches lit repr L dl } := rfl

theorem VSt_mk (s : Solver) (A : Arena) (W : Array WVec) (F : U32Vec) (St : Counters) (lit repr : Lit)
    (L : List UInt32) (dl : Array UInt32) : VSt (mkS s A W F St) lit repr L dl = mkS s A (VW W lit repr L dl) F St := rfl

theorem ss_modify_eq_self {α : Type} (a : Array α) (i : Nat) (f : α → α) (h : ∀ (hi : i < a.size), f a[i] = a[i]) :
    a.modify i f = a := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.getElem_modify]
    split
    · rename_i e; subst e; exact h h2
    · rfl

theorem ss_modify_modify {α : Type} (a : Array α) (i : Nat) (f g : α → α) :
    (a.modify i f).modify i g = a.modify i (fun x => g (f x)) := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.getElem_modify]
    by_cases e : i = j <;> simp [e]

theorem VW_self (W : Array WVec) (lit repr : Lit) :
    VW W lit repr (W[lit.toNat]!).data.toList #[] = W := by
  unfold VW
  rw [ss_modify_eq_self _ lit.toNat _ (fun hi => by simp [getElem!_pos W lit.toNat hi]),
    ss_modify_eq_self _ repr.toNat _ (fun hi => by simp)]

/-! ### Units -/

theorem ss_markFixed_kitten (s : Solver) (x : Lit) : (s.markFixedLiteral x).kitten = s.kitten := by
  simp [markFixedLiteral, deactivateVariable, setVarFlag]
  split <;> rfl

theorem ss_learnedUnit_kitten (s : Solver) (x : Lit) : (s.learnedUnit x).kitten = s.kitten := by
  unfold learnedUnit assignUnit Solver.assign
  split <;> simp [ss_markFixed_kitten]

theorem ss_learnedUnit_watches (t : Solver) (x : Lit) (W : Array WVec) :
    ({ t with watches := W } : Solver).learnedUnit x = { t.learnedUnit x with watches := W } := by
  obtain ⟨f1, -, f3, f4⟩ := learnedUnit_fields t x
  have f5 := learnedUnit_marksEq t x
  calc ({ t with watches := W } : Solver).learnedUnit x
      = ({ t with arena := t.arena, watches := W, watching := t.watching, propagate := t.propagate, marks := t.marks } : Solver).learnedUnit x := rfl
    _ = { t.learnedUnit x with arena := t.arena, watches := W, watching := t.watching, propagate := t.propagate, marks := t.marks } :=
        learnedUnit_aww t x _ _ _ _ _
    _ = { t.learnedUnit x with watches := W } := by rw [← f1, ← f3, ← f4, ← f5]

theorem VSt_unit (t : Solver) (lit repr x : Lit) (L : List UInt32) (dl : Array UInt32) (st : Counters) :
    VSt { t.learnedUnit x with stats := st } lit repr L dl =
      { (VSt t lit repr L dl).learnedUnit x with stats := st } := by
  have f2 := (learnedUnit_fields t x).2.1
  have e3 := ss_learnedUnit_watches t x (VW t.watches lit repr L dl)
  calc VSt { t.learnedUnit x with stats := st } lit repr L dl
      = { t.learnedUnit x with stats := st, watches := VW (t.learnedUnit x).watches lit repr L dl } := rfl
    _ = { t.learnedUnit x with stats := st, watches := VW t.watches lit repr L dl } := by rw [f2]
    _ = { ({ t.learnedUnit x with watches := VW t.watches lit repr L dl } : Solver) with stats := st } := rfl
    _ = { ({ t with watches := VW t.watches lit repr L dl } : Solver).learnedUnit x with stats := st } := by rw [e3]
    _ = _ := rfl

/-! ### The invariant of the loop -/

/-- The hypotheses of the main case of `substituteConnectedClauses_spec`. -/
structure SubSC (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (N : Lit → Prop) (s : Solver) (lit repr : Lit) :
    Prop where
  D : DI Φ S s.propagate true s false
  env : EnvOK s
  nv : NV s
  marks : ∀ j, s.marks.get! j = 0
  stale : Stale s N
  uniq : Uniq s N
  hN : ¬ N lit
  hNr : ¬ N repr
  hv : lit.toNat / 2 ≠ repr.toNat / 2
  b1 : DBin s lit (NOT repr)
  b2 : DBin s (NOT lit) repr
  zl : s.value lit = 0
  zr : s.value repr = 0

section Ctx
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

theorem ss_un {t : Solver} {x : Lit} (hz : t.value x = 0) : ¬ t.IsTrue x ∧ ¬ t.IsFalse x := by
  unfold IsTrue IsFalse; unfold value at hz; rw [hz]; exact ⟨by decide, by decide⟩

theorem SubSC.vl (C : SubSC Φ S N s lit repr) : s.ValidLit lit := (C.D.dbin C.b1).2.1
theorem SubSC.vr (C : SubSC Φ S N s lit repr) : s.ValidLit repr := (C.D.dbin C.b2).2.2.1
theorem SubSC.ll (C : SubSC Φ S N s lit repr) : lit.toNat < 2 * s.vars.toNat := validLit_lt C.vl
theorem SubSC.rl (C : SubSC Φ S N s lit repr) : repr.toNat < 2 * s.vars.toNat := validLit_lt C.vr
theorem SubSC.nll (C : SubSC Φ S N s lit repr) : (NOT lit).toNat < 2 * s.vars.toNat := validLit_lt (validLit_not C.vl)
theorem SubSC.lw (C : SubSC Φ S N s lit repr) : lit.toNat < s.watches.size := by
  have := C.D.watchesSize; have := C.ll; omega
theorem SubSC.rw (C : SubSC Φ S N s lit repr) : repr.toNat < s.watches.size := by
  have := C.D.watchesSize; have := C.rl; omega
theorem SubSC.nlw (C : SubSC Φ S N s lit repr) : (NOT lit).toNat < s.watches.size := by
  have := C.D.watchesSize; have := C.nll; omega
theorem SubSC.ne (C : SubSC Φ S N s lit repr) : lit ≠ repr := (ss_ne_of_var C.hv).1
theorem SubSC.nen (C : SubSC Φ S N s lit repr) : lit ≠ NOT repr := (ss_ne_of_var C.hv).2
theorem SubSC.nne (C : SubSC Φ S N s lit repr) : NOT lit ≠ repr := fun e => C.nen (by rw [← e, NOT_NOT])
theorem SubSC.nvl (C : SubSC Φ S N s lit repr) : nvF s.flags s.asg (IDX lit).toNat = false :=
  (C.D.dbin C.b1).2.2.2.2.2.1
theorem SubSC.nvr (C : SubSC Φ S N s lit repr) : nvF s.flags s.asg (IDX repr).toNat = false :=
  (C.D.dbin C.b2).2.2.2.2.2.2
theorem SubSC.ul (C : SubSC Φ S N s lit repr) : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit := ss_un C.zl
theorem SubSC.ur (C : SubSC Φ S N s lit repr) : ¬ s.IsTrue repr ∧ ¬ s.IsFalse repr := ss_un C.zr
theorem SubSC.v31 (C : SubSC Φ S N s lit repr) : 2 * s.vars.toNat < 2 ^ 31 := by have := C.env.vars; omega
theorem SubSC.pvl (C : SubSC Φ S N s lit repr) : PV s (lit.toNat / 2) := by
  have h1 := C.vl; have h2 := C.nvl; unfold ValidLit at h1; rw [IDX_toNat] at h1 h2; exact ⟨h1, h2⟩
theorem SubSC.pvr (C : SubSC Φ S N s lit repr) : PV s (repr.toNat / 2) := by
  have h1 := C.vr; have h2 := C.nvr; unfold ValidLit at h1; rw [IDX_toNat] at h1 h2; exact ⟨h1, h2⟩

end Ctx

/-- The facts on the virtual state. -/
structure SubVG (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (N : Lit → Prop) (s : Solver) (lit repr : Lit)
    (V : Solver) : Prop where
  di : DI Φ S s.propagate true V false
  env : EnvOK V
  nv : NV V
  stale : Stale V (fun l => N l ∨ l = lit)
  uniq : Uniq V (fun l => N l ∨ l = lit)
  dbin : ∀ a b, a ≠ lit → b ≠ lit → DBin s a b → DBin V a b
  b1 : DBin V lit (NOT repr)
  refs : V.refsL = s.refsL

/-- `t` is `s` with another arena, watch lists, flags (with the same `active`, `fixed` and
  `eliminated` bits) and statistics, and the same lists of `lit`, `repr` and `NOT lit`. -/
def SubSh (s : Solver) (lit repr : Lit) (t : Solver) : Prop :=
  ∃ A W F St, t = mkS s A W F St ∧ W.size = s.watches.size ∧ W[lit.toNat]! = s.watchesOf lit ∧
    W[repr.toNat]! = s.watchesOf repr ∧ W[(NOT lit).toNat]! = s.watchesOf (NOT lit) ∧
    actF F = actF s.flags ∧ fxS F = fxS s.flags

/-- The invariant of the watch loop at position `p` with the kept watches `out` and the delayed
  watches `dl`: the virtual state, and the remaining live large watches, distinct, of clauses
  with `lit`. -/
structure SubLI (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (N : Lit → Prop) (s : Solver) (lit repr : Lit) (p : Nat)
    (out dl : Array UInt32) (t : Solver) : Prop where
  sh : SubSh s lit repr t
  hp : p ≤ (s.watchesOf lit).size
  g : SubVG Φ S N s lit repr (VSt t lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl)
  rem : ∀ q (hq : q < (s.watchesOf lit).size), p ≤ q → watchIsBinary (s.watchesOf lit)[q] = false →
    t.arena.garbage (watchRef (s.watchesOf lit)[q]) = false → lit ∈ t.clauseL (watchRef (s.watchesOf lit)[q])
  nd : (((s.watchesOf lit).data.toList.drop p).filter
    (fun w => !watchIsBinary w && !t.arena.garbage (watchRef w))).Nodup

/-- The facts on the final (virtual) state. -/
structure SubFin (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (N : Lit → Prop) (s : Solver) (lit repr : Lit)
    (V : Solver) : Prop where
  incons : V.inconsistent = false
  ri : SwRI Φ S s (fun l => N l ∨ l = lit) V
  dbin : ∀ a b, a ≠ lit → b ≠ lit → DBin s a b → DBin V a b
  b1 : DBin V lit (NOT repr)
  refs : V.refsL = s.refsL
  oor : V.outOfResources = s.outOfResources
  kit : V.kitten = s.kitten

section Loop0
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

theorem ss_nvF_congr {F F' : U32Vec} (a : Asg) (h : actF F' = actF F) (v : Nat) : nvF F' a v = nvF F a v := by
  unfold nvF; rw [h]

theorem ss_drop_cons (ws : WVec) {p : Nat} (hp : p < ws.size) :
    ws.data.toList.drop p = ws[p] :: ws.data.toList.drop (p + 1) := by
  have h : p < ws.data.toList.length := by rw [Array.length_toList]; exact hp
  rw [List.drop_eq_getElem_cons h]
  rfl

theorem ss_list_keep (ws : WVec) (out : Array UInt32) {p : Nat} (hp : p < ws.size) :
    (out.push ws[p]).toList ++ ws.data.toList.drop (p + 1) = out.toList ++ ws.data.toList.drop p := by
  rw [ss_drop_cons ws hp, Array.toList_push, List.append_assoc, List.singleton_append]

theorem ss_stop_list (ws : WVec) (out : Array UInt32) {p : Nat} (hp : p < ws.size) :
    (out.push ws[p] ++ ws.data.extract (p + 1) ws.size).toList = out.toList ++ ws.data.toList.drop p := by
  have h : (ws.data.toList.drop (p + 1)).length ≤ ws.size - (p + 1) := by
    rw [List.length_drop, Array.length_toList]; exact Nat.le_refl _
  rw [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le h,
    ss_list_keep ws out hp]

/-- The final facts without assignment. -/
theorem ss_fin_of_vg (C : SubSC Φ S N s lit repr) {A : Arena} {W : Array WVec} {F : U32Vec} {St : Counters}
    (hF : actF F = actF s.flags) (G : SubVG Φ S N s lit repr (mkS s A W F St)) :
    SubFin Φ S N s lit repr (mkS s A W F St) :=
  ⟨C.D.incons, ⟨G.di, G.env, G.nv, C.marks, G.stale, G.uniq, rfl, ⟨[], (List.append_nil _).symm⟩,
    fun _ hx => Or.inl hx, fun _ hx => hx, fun v _ => ss_nvF_congr _ hF v, rfl⟩, G.dbin, G.b1, G.refs, rfl, rfl⟩

theorem SubLI.fin (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) {L : List UInt32}
    (hL : L = out.toList ++ (s.watchesOf lit).data.toList.drop p) :
    SubFin Φ S N s lit repr (VSt t lit repr L dl) := by
  obtain ⟨A, W, F, St, rfl, -, -, -, -, hF, -⟩ := H.sh
  have G := H.g
  rw [← hL, VSt_mk] at G
  rw [VSt_mk]
  exact ss_fin_of_vg C hF G

/-- A unit learned on the final state. -/
theorem SubFin.unit {V : Solver} (H : SubFin Φ S N s lit repr V) {x : Lit}
    (hp : PV s (x.toNat / 2)) (hz : V.value x = 0) (hi : Implied Φ [x]) (st : Counters) :
    SubFin Φ S N s lit repr { V.learnedUnit x with stats := st } := by
  obtain ⟨f1, f2, -, -⟩ := learnedUnit_fields V x
  obtain ⟨-, -, g3, g4⟩ := learnedUnit_frame (s := V) x
  have hd : ∀ a b, DBin V a b → DBin ({ V.learnedUnit x with stats := st } : Solver) a b := fun a b h => by
    unfold DBin watchesOf at h ⊢
    rw [show ({ V.learnedUnit x with stats := st } : Solver).watches = V.watches from f2]; exact h
  refine ⟨?_, (H.ri.unit hp hz hi).stats st, fun a b ha hb h => hd a b (H.dbin a b ha hb h), hd _ _ H.b1,
    ?_, ?_, ?_⟩
  · show (V.learnedUnit x).inconsistent = false
    rw [g4]; exact H.incons
  · show (V.learnedUnit x).arena.chain 0 (V.learnedUnit x).arena.sizeWards = s.refsL
    rw [f1]; exact H.refs
  · show (V.learnedUnit x).outOfResources = s.outOfResources
    rw [g3]; exact H.oor
  · show (V.learnedUnit x).kitten = s.kitten
    rw [ss_learnedUnit_kitten]; exact H.kit

/-- A unit of `substWatch` (`INC (sweep_units)`), which then stops. -/
theorem ss_fin_unit {t : Solver} {L : List UInt32} {dl : Array UInt32}
    (H : SubFin Φ S N s lit repr (VSt t lit repr L dl)) {x : Lit} (hp : PV s (x.toNat / 2)) (hz : t.value x = 0)
    (hi : Implied Φ [x]) : SubFin Φ S N s lit repr (VSt (INC! (t.assignUnit x) sweep_units) lit repr L dl) := by
  have e : (INC! (t.assignUnit x) sweep_units) =
      { t.learnedUnit x with stats := (t.learnedUnit x).stats.add Counters.idx_sweep_units 1 } := rfl
  rw [e, VSt_unit]
  exact H.unit hp hz hi _

theorem SubLI.init (C : SubSC Φ S N s lit repr) : SubLI Φ S N s lit repr 0 #[] #[] s := by
  have hV : VSt s lit repr (#[].toList ++ (s.watchesOf lit).data.toList.drop 0) #[] = s := by
    show ({ s with watches := VW s.watches lit repr ((s.watches[lit.toNat]!).data.toList) #[] } : Solver) = s
    rw [VW_self]
  refine ⟨⟨s.arena, s.watches, s.flags, s.stats, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Nat.zero_le _, ?_,
    fun q hq _ hb hg => ?_, ?_⟩
  · rw [hV]
    exact ⟨C.D, C.env, C.nv, C.stale.mono (fun l h => Or.inl h), C.uniq.mono (fun l h => Or.inl h),
      fun a b _ _ h => h, C.b1, rfl⟩
  · rcases C.stale lit C.ll _ (wvec_mem hq) hb hg with e | e | e
    · exact e
    · exact absurd e C.ul.2
    · exact absurd e C.hN
  · rw [List.drop_zero]; exact C.uniq lit C.ll C.ul.2 C.hN

/-- A watch kept without change (binary or garbage). -/
theorem SubLI.keep {p : Nat} {out dl : Array UInt32} {t : Solver} (H : SubLI Φ S N s lit repr p out dl t)
    (hp : p < (s.watchesOf lit).size)
    (hk : watchIsBinary (s.watchesOf lit)[p] = true ∨ t.arena.garbage (watchRef (s.watchesOf lit)[p]) = true) :
    SubLI Φ S N s lit repr (p + 1) (out.push (s.watchesOf lit)[p]) dl t := by
  refine ⟨H.sh, hp, ?_, fun q hq hpq hb hg => H.rem q hq (by omega) hb hg, ?_⟩
  · rw [ss_list_keep _ _ hp]; exact H.g
  · have e := H.nd
    rw [ss_drop_cons _ hp] at e
    rcases hk with hk | hk
    · rw [List.filter_cons_of_neg (by simp [hk])] at e; exact e
    · rw [List.filter_cons_of_neg (by simp [hk])] at e; exact e

end Loop0

/-! ### The loop -/

/-- The result of one watch: the invariant at the next position, or the final facts. -/
def SubSR (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (N : Lit → Prop) (s : Solver) (lit repr : Lit) (p : Nat)
    (out : Array UInt32) (head : UInt32) : Solver × Array UInt32 × SubstW → Prop
  | (t, dl, .keep) => SubLI Φ S N s lit repr (p + 1) (out.push head) dl t
  | (t, dl, .drop) => SubLI Φ S N s lit repr (p + 1) out dl t
  | (t, dl, .stop) => SubFin Φ S N s lit repr (VSt t lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl)

section Loop
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

theorem ss_loop_spec (C : SubSC Φ S N s lit repr)
    (hstep : ∀ p out dl t, SubLI Φ S N s lit repr p out dl t → (hp : p < (s.watchesOf lit).size) →
      SubSR Φ S N s lit repr p out (s.watchesOf lit)[p] (substWatch t lit repr (s.watchesOf lit)[p] dl))
    (p : Nat) (out dl : Array UInt32) (t : Solver) (H : SubLI Φ S N s lit repr p out dl t)
    (r : Solver × Array UInt32 × Array UInt32) (hr : substLoop lit repr (s.watchesOf lit) p out dl t = r) :
    SubFin Φ S N s lit repr (VSt r.1 lit repr r.2.1.toList r.2.2) := by
  rw [substLoop] at hr
  split at hr
  · rename_i hp
    have hs := hstep p out dl t H hp
    dsimp only at hr
    generalize substWatch t lit repr (s.watchesOf lit)[p] dl = r0 at hs hr
    obtain ⟨t', dl', k⟩ := r0
    cases k with
    | keep => exact ss_loop_spec C hstep (p + 1) _ _ _ hs r hr
    | drop => exact ss_loop_spec C hstep (p + 1) _ _ _ hs r hr
    | stop =>
      subst hr
      show SubFin Φ S N s lit repr (VSt t' lit repr (out.push (s.watchesOf lit)[p] ++
        (s.watchesOf lit).data.extract (p + 1) (s.watchesOf lit).size).toList dl')
      rw [ss_stop_list _ _ hp]; exact hs
  · rename_i hp
    subst hr
    have h1 := H.hp
    refine H.fin C ?_
    rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; unfold WVec.size at hp h1; omega), List.append_nil]
termination_by (s.watchesOf lit).size - p

end Loop

/-! ### The result -/

theorem ss_fold_push (repr : Lit) : ∀ (L : List UInt32) (T : Solver),
    L.foldl (fun s w => s.modifyWatches repr (·.push w)) T =
      { T with watches := T.watches.modify repr.toNat (fun x => ⟨x.data ++ L.toArray⟩) } := by
  intro L
  induction L with
  | nil =>
    intro T
    rw [ss_modify_eq_self _ _ _ (fun _ => by simp)]
    rfl
  | cons w L ih =>
    intro T
    rw [List.foldl_cons, ih]
    show ({ T with watches := (T.watches.modify repr.toNat (·.push w)).modify repr.toNat (fun x => ⟨x.data ++ L.toArray⟩) } : Solver) = _
    rw [ss_modify_modify]
    have e : (fun x : WVec => (⟨(x.push w).data ++ L.toArray⟩ : WVec)) = (fun x => ⟨x.data ++ (w :: L).toArray⟩) := by
      funext x; congr 1; apply Array.ext'; simp [WVec.push]
    rw [e]

theorem ss_final (s1 : Solver) (lit repr : Lit) (out dl : Array UInt32) :
    dl.foldl (fun s w => s.modifyWatches repr (·.push w)) (s1.modifyWatches lit (fun _ => ⟨out⟩)) =
      VSt s1 lit repr out.toList dl := by
  rw [← Array.foldl_toList, ss_fold_push, Array.toArray_toList, VSt_eq]
  unfold VW
  rw [Array.toArray_toList]
  rfl


/-! ### Watch-list helpers -/

section Helpers

theorem ss_gm (s : Solver) (W : Array WVec) (o x : Lit) (f : WVec → WVec) (ho : o.toNat < W.size) :
    (W.modify o.toNat f)[x.toNat]! = if x = o then f W[o.toNat]! else W[x.toNat]! :=
  modifyWatches_watchesOf ({ s with watches := W } : Solver) o f ho x

theorem ss_bcnt_large {w : UInt32} (hw : watchIsBinary w = false) (y : Lit) : bcnt [w] y = 0 := by
  unfold bcnt; rw [List.filter_cons_of_neg (by simp [hw])]; rfl

theorem ss_bcnt_head {w : UInt32} (hw : watchIsBinary w = true) (h31 : (watchLit w).toNat < 2 ^ 31) (y : Lit) :
    bcnt [w] y = if watchLit w = y then 1 else 0 := by
  have h := bcnt_bw h31 y
  rw [← ss_bin_eq hw] at h
  exact h

/-- `1` if `{a, b} = {x, y}`. -/
def sub_ind (a b x y : Lit) : Nat := if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then 1 else 0

theorem sub_ind_comm (a b x y : Lit) : sub_ind a b x y = sub_ind b a x y := by
  unfold sub_ind
  have e : ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) ↔ ((b = x ∧ a = y) ∨ (b = y ∧ a = x)) :=
    ⟨fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩),
     fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  simp only [e]

theorem sub_ind_l {a y z : Lit} (h : a ≠ z) : sub_ind a y a z = if z = y then 1 else 0 := by
  unfold sub_ind
  by_cases e : z = y
  · subst e; simp
  · simp [e, Ne.symm e, h]

theorem sub_ind_r {a y x : Lit} (h : a ≠ x) : sub_ind a y x a = if x = y then 1 else 0 := by
  unfold sub_ind
  by_cases e : x = y
  · subst e; simp
  · simp [e, Ne.symm e, h]

theorem sub_ind_z {a y x z : Lit} (h1 : a ≠ x) (h2 : a ≠ z) : sub_ind a y x z = 0 := by
  unfold sub_ind; simp [h1, h2]

theorem ss_cnt_symm {f g : Lit → Lit → Nat} (hg : ∀ a b, g a b = g b a) (d1 d2 : Lit → Lit → Nat)
    (hd1 : ∀ a b, d1 a b = d1 b a) (hd2 : ∀ a b, d2 a b = d2 b a)
    (hf : ∀ a b, f a b + d1 a b = g a b + d2 a b) : ∀ a b, f a b = f b a := by
  intro a b
  have h1 := hf a b; have h2 := hf b a; rw [hg b a, hd1 b a, hd2 b a] at h2; omega

/-- The large words of a list. -/
def ss_nbf (L : List UInt32) : List UInt32 := L.filter (fun w => !watchIsBinary w)

theorem ss_mem_nbf {L : List UInt32} {w : UInt32} (hw : watchIsBinary w = false) : w ∈ ss_nbf L ↔ w ∈ L := by
  unfold ss_nbf; rw [List.mem_filter]; simp [hw]

theorem ss_nbf_append (L M : List UInt32) : ss_nbf (L ++ M) = ss_nbf L ++ ss_nbf M := List.filter_append ..

theorem ss_nbf_bin {w : UInt32} (hw : watchIsBinary w = true) (L : List UInt32) : ss_nbf (w :: L) = ss_nbf L := by
  unfold ss_nbf; rw [List.filter_cons_of_neg (by simp [hw])]

theorem ss_nbf_large {w : UInt32} (hw : watchIsBinary w = false) (L : List UInt32) : ss_nbf (w :: L) = w :: ss_nbf L := by
  unfold ss_nbf; rw [List.filter_cons_of_pos (by simp [hw])]

theorem ss_lf_nbf (V : Solver) (l : Lit) :
    ss_lf V l = (ss_nbf (V.watchesOf l).data.toList).filter (fun w => !V.arena.garbage (watchRef w)) := by
  unfold ss_lf ss_nbf; rw [List.filter_filter]; congr 1; funext w; exact Bool.and_comm _ _

theorem ss_nf {t : Solver} {y : Lit} (h : vNeg (t.value y) = false) : ¬ t.IsFalse y := fun e => by
  unfold IsFalse at e; unfold value at h; rw [e] at h; exact absurd h (by decide)

theorem ss_nt {t : Solver} {y : Lit} (h : vPos (t.value y) = false) : ¬ t.IsTrue y := fun e => by
  unfold IsTrue at e; unfold value at h; rw [e] at h; exact absurd h (by decide)

theorem ss_vneg {t : Solver} {y : Lit} (h : t.IsFalse y) : vNeg (t.value y) = true := by
  unfold IsFalse at h; unfold value; rw [h]; decide

theorem ss_vpos {t : Solver} {y : Lit} (h : t.IsTrue y) : vPos (t.value y) = true := by
  unfold IsTrue at h; unfold value; rw [h]; decide

theorem ss_lt31 {V : Solver} (hE : EnvOK V) {x : Lit} (hx : V.ValidLit x) : x.toNat < 2 ^ 31 := by
  have := validLit_lt hx; have := hE.vars; omega

end Helpers

section Ctx2
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

/-- The lists of the virtual state. -/
theorem ss_vwo (C : SubSC Φ S N s lit repr) {A : Arena} {W : Array WVec} {F : U32Vec} {St : Counters}
    (hWs : W.size = s.watches.size) (hWr : W[repr.toNat]! = s.watchesOf repr) (L : List UInt32)
    (dl : Array UInt32) (x : Lit) :
    ((VSt (mkS s A W F St) lit repr L dl).watchesOf x).data.toList =
      if x = lit then L else if x = repr then (s.watchesOf repr).data.toList ++ dl.toList
      else (W[x.toNat]!).data.toList := by
  have e := VS_wo (mkS s A W F St) L dl (by show lit.toNat < W.size; rw [hWs]; exact C.lw)
    (by show repr.toNat < W.size; rw [hWs]; exact C.rw) C.ne x
  rw [show (mkS s A W F St).watchesOf repr = W[repr.toNat]! from rfl, hWr] at e
  exact e

theorem SubLI.hmem (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) (hp : p < (s.watchesOf lit).size) :
    (s.watchesOf lit)[p] ∈
      ((VSt t lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl).watchesOf lit).data.toList := by
  obtain ⟨A, W, F, St, rfl, hWs, -, hWr, -, -, -⟩ := H.sh
  rw [ss_vwo C hWs hWr, ite_eq_left rfl, ss_drop_cons _ hp]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- The second binary clause in the virtual state. -/
theorem SubVG.b2 (C : SubSC Φ S N s lit repr) {V : Solver} (G : SubVG Φ S N s lit repr V) : DBin V (NOT lit) repr :=
  G.dbin _ _ (NOT_ne lit) (Ne.symm C.ne) C.b2

end Ctx2

/-! ### Binary watches -/

section Bin
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

/-- Moving the binary clause `lit ∨ o` (watch `head`) to `repr ∨ o`. -/
theorem ss_vg_brepl (C : SubSC Φ S N s lit repr) {V : Solver} (G : SubVG Φ S N s lit repr V) (W' : Array WVec)
    (hsz : W'.size = V.watches.size) {head : UInt32} {o : Lit} (hb : watchIsBinary head = true)
    (hho : watchLit head = o) (h1 : o ≠ NOT repr) (h4 : o ≠ repr) (hnf : ¬ V.IsFalse o) (hnr : ¬ V.IsFalse repr)
    {P Q Aw Bw : List UInt32}
    (hl : (V.watchesOf lit).data.toList = P ++ head :: Q) (hl' : (W'[lit.toNat]!).data.toList = P ++ Q)
    (hr' : (W'[repr.toNat]!).data.toList = (V.watchesOf repr).data.toList ++ [head])
    (ho : (V.watchesOf o).data.toList = Aw ++ binaryWatch lit :: Bw)
    (ho' : (W'[o.toNat]!).data.toList = Aw ++ binaryWatch repr :: Bw)
    (hx : ∀ x : Lit, x ≠ lit → x ≠ repr → x ≠ o → (W'[x.toNat]!).data.toList = (V.watchesOf x).data.toList) :
    SubVG Φ S N s lit repr { V with watches := W' } := by
  have D := G.di
  have hlo : DBin V lit o := ⟨head, by rw [hl]; simp, hb, hho⟩
  obtain ⟨k1, k2, k3, k4, k5, -, k7⟩ := D.dbin hlo
  have k8 : o ≠ NOT lit := D.btaut lit o hlo
  have hb2 := G.b2 C
  obtain ⟨-, -, kr, -, kr5, -, kr7⟩ := D.dbin hb2
  have hl31 := ss_lt31 G.env k2
  have ho31 := ss_lt31 G.env k3
  have hr31 := ss_lt31 G.env kr
  have hne := C.ne
  have hol : o ≠ lit := Ne.symm k4
  -- the lists of the new state
  have hwo : ∀ x, (({ V with watches := W' } : Solver).watchesOf x).data.toList = (W'[x.toNat]!).data.toList :=
    fun _ => rfl
  -- membership
  have M1 : ∀ x w, w ∈ (W'[x.toNat]!).data.toList → w ∈ (V.watchesOf x).data.toList ∨
      (x = repr ∧ w = head) ∨ (x = o ∧ w = binaryWatch repr) := by
    intro x w hw
    by_cases e1 : x = lit
    · rw [e1, hl'] at hw; rw [e1, hl]
      left; rcases List.mem_append.mp hw with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · by_cases e2 : x = repr
      · rw [e2, hr'] at hw; rw [e2]
        rcases List.mem_append.mp hw with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨rfl, List.mem_singleton.mp h⟩)
      · by_cases e3 : x = o
        · rw [e3, ho'] at hw; rw [e3, ho]
          rcases List.mem_append.mp hw with h | h
          · exact Or.inl (List.mem_append_left _ h)
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inr (Or.inr ⟨rfl, h⟩)
            · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        · rw [hx x e1 e2 e3] at hw; exact Or.inl hw
  have M2 : ∀ x w, w ∈ (V.watchesOf x).data.toList → w ∈ (W'[x.toNat]!).data.toList ∨
      (x = lit ∧ w = head) ∨ (x = o ∧ w = binaryWatch lit) := by
    intro x w hw
    by_cases e1 : x = lit
    · rw [e1, hl] at hw; rw [e1, hl']
      rcases List.mem_append.mp hw with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
        · exact Or.inl (List.mem_append_right _ h)
    · by_cases e2 : x = repr
      · rw [e2] at hw; rw [e2, hr']; exact Or.inl (List.mem_append_left _ hw)
      · by_cases e3 : x = o
        · rw [e3, ho] at hw; rw [e3, ho']
          rcases List.mem_append.mp hw with h | h
          · exact Or.inl (List.mem_append_left _ h)
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inr (Or.inr ⟨rfl, h⟩)
            · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        · rw [hx x e1 e2 e3]; exact Or.inl hw
  have hbl := binary_is_binary lit hl31
  have hbr := binary_is_binary repr hr31
  -- the large words are the same
  have hnb : ∀ x, ss_nbf (W'[x.toNat]!).data.toList = ss_nbf (V.watchesOf x).data.toList := by
    intro x
    by_cases e1 : x = lit
    · rw [e1, hl', hl, ss_nbf_append, ss_nbf_append, ss_nbf_bin hb]
    · by_cases e2 : x = repr
      · rw [e2, hr', ss_nbf_append]; unfold ss_nbf; simp [hb]
      · by_cases e3 : x = o
        · rw [e3, ho', ho, ss_nbf_append, ss_nbf_append, ss_nbf_bin hbl, ss_nbf_bin hbr]
        · rw [hx x e1 e2 e3]
  have LG : ∀ x w, watchIsBinary w = false → (w ∈ (W'[x.toNat]!).data.toList ↔ w ∈ (V.watchesOf x).data.toList) := by
    intro x w hw
    rw [← ss_mem_nbf hw, ← ss_mem_nbf (L := (V.watchesOf x).data.toList) hw, hnb]
  -- binary clauses
  have B1 : ∀ a b, DBin { V with watches := W' } a b → DBin V a b ∨ (a = repr ∧ b = o) ∨ (a = o ∧ b = repr) := by
    intro a b ⟨w, hw, hwb, hwl⟩
    rcases M1 a w hw with h | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨w, h, hwb, hwl⟩
    · exact Or.inr (Or.inl ⟨e1, by rw [← hwl, e2, hho]⟩)
    · exact Or.inr (Or.inr ⟨e1, by rw [← hwl, e2, watchLit_binary repr hr31]⟩)
  have B2 : ∀ a b, DBin V a b → DBin { V with watches := W' } a b ∨ (a = lit ∧ b = o) ∨ (a = o ∧ b = lit) := by
    intro a b ⟨w, hw, hwb, hwl⟩
    rcases M2 a w hw with h | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨w, h, hwb, hwl⟩
    · exact Or.inr (Or.inl ⟨e1, by rw [← hwl, e2, hho]⟩)
    · exact Or.inr (Or.inr ⟨e1, by rw [← hwl, e2, watchLit_binary lit hl31]⟩)
  have hro : DBin { V with watches := W' } repr o :=
    ⟨head, by rw [hwo, hr']; simp, hb, hho⟩
  have hor : DBin { V with watches := W' } o repr :=
    ⟨binaryWatch repr, by rw [hwo, ho']; simp, hbr, watchLit_binary repr hr31⟩
  have nb1 : DBin { V with watches := W' } lit (NOT repr) := by
    rcases B2 _ _ G.b1 with h | ⟨-, e⟩ | ⟨e, -⟩
    · exact h
    · exact absurd e.symm h1
    · exact absurd e.symm hol
  have nb2 : DBin { V with watches := W' } (NOT lit) repr := by
    rcases B2 _ _ hb2 with h | ⟨e, -⟩ | ⟨e, -⟩
    · exact h
    · exact absurd e (NOT_ne lit)
    · exact absurd e.symm k8
  -- counts
  have hF : ∀ x y, bcnt (W'[x.toNat]!).data.toList y + sub_ind x y lit o =
      bcnt (V.watchesOf x).data.toList y + sub_ind x y repr o := by
    intro x y
    by_cases e1 : x = lit
    · rw [e1, hl', hl, bcnt_append, bcnt_append, show head :: Q = [head] ++ Q from rfl, bcnt_append,
        ss_bcnt_head hb (by rw [hho]; exact ho31), hho, sub_ind_l k4, sub_ind_z hne k4]
      omega
    · by_cases e2 : x = repr
      · rw [e2, hr', bcnt_append, ss_bcnt_head hb (by rw [hho]; exact ho31), hho, sub_ind_l (Ne.symm h4),
          sub_ind_z (Ne.symm hne) (Ne.symm h4)]
        omega
      · by_cases e3 : x = o
        · rw [e3, ho', ho, bcnt_append, bcnt_append, show binaryWatch repr :: Bw = [binaryWatch repr] ++ Bw from rfl,
            show binaryWatch lit :: Bw = [binaryWatch lit] ++ Bw from rfl, bcnt_append, bcnt_append,
            bcnt_bw hr31, bcnt_bw hl31, sub_ind_r hol, sub_ind_r h4]
          omega
        · rw [hx x e1 e2 e3, sub_ind_z e1 e3, sub_ind_z e2 e3]
  have hcnt : ∀ a b : Lit, bcnt (W'[a.toNat]!).data.toList b = bcnt (W'[b.toNat]!).data.toList a :=
    ss_cnt_symm (g := fun a b => bcnt (V.watchesOf a).data.toList b) (fun a b => D.bcnt_symm a b)
      (fun a b => sub_ind a b lit o) (fun a b => sub_ind a b repr o) (fun a b => sub_ind_comm a b lit o)
      (fun a b => sub_ind_comm a b repr o) hF
  -- the new binary clause
  have himp : Implied Φ [repr, o] := by
    have e := Implied.resolve2 (x := o) (o := lit) (r := repr) (k5.perm (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)) kr5
    exact e.perm (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
  have hnew : ∀ a b, DBin { V with watches := W' } a b → DBin V a b ∨ NewBin Φ V a b := by
    intro a b h
    have NB : NewBin Φ V repr o := ⟨kr, k3, Ne.symm h4, h1, himp, hnr, hnf, kr7, k7⟩
    rcases B1 a b h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr NB
    · exact Or.inr NB.symm
  -- coverage
  have hcov : CovP S (bv { V with watches := W' }) := by
    refine D.cov.trans (trel_bv rfl rfl rfl rfl fun τ hτ => ⟨fun r hr hred => tau_large hτ hr hred, fun a b hab => ?_⟩)
    have heq := tau_eqv hτ nb1 nb2
    rcases B2 a b hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact tau_bin hτ h
    · rcases tau_bin hτ hro with e | e
      · exact Or.inl (by rw [heq]; exact e)
      · exact Or.inr e
    · rcases tau_bin hτ hor with e | e
      · exact Or.inl e
      · exact Or.inr (by rw [heq]; exact e)
  have hiw : ∀ (l : Lit), 2 * V.vars.toNat ≤ l.toNat → (W'[l.toNat]!).data.toList = [] := by
    intro l hl
    have := validLit_lt k2; have := validLit_lt k3; have := validLit_lt kr
    rw [hx l (by intro e; subst e; omega) (by intro e; subst e; omega) (by intro e; subst e; omega)]
    exact D.hiw l hl
  refine ⟨D.rewatch W' hsz hcnt hnew (fun l hl w hw hwb => ?_) hiw
    (fun hc r hr hred x hx' => (LG x _ (largeWatch_not_binary r)).mpr (D.conn hc r hr hred x hx')) hcov,
    ?_, G.nv, ?_, ?_, ?_, nb1, G.refs⟩
  · exact ⟨(D.occ l hl w ((LG l w hwb).mp hw) hwb).1, (D.occ l hl w ((LG l w hwb).mp hw) hwb).2.1⟩
  · refine G.env.transfer rfl (fun c ⟨l, hl, w, hw, hwb, hwr⟩ => ⟨l, hl, w, (LG l w hwb).mp hw, hwb, hwr⟩)
      (fun l hl w hw hwb => ?_) 0 (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩)
      (fun hc => ⟨Nat.le_refl _, G.env.lits 0 hc, G.env.dist 0 hc⟩)
    rcases M1 l w hw with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · refine Or.inr ⟨by rw [hho]; exact validLit_lt k3, ?_⟩
      rw [hho, ss_div_iff]; exact ss_var_of_ne h4 h1
    · refine Or.inr ⟨by rw [watchLit_binary repr hr31]; exact validLit_lt kr, ?_⟩
      rw [watchLit_binary repr hr31, ss_div_iff]
      exact ss_var_of_ne (Ne.symm h4) (fun e => h1 (by rw [e, NOT_NOT]))
  · exact G.stale.transfer rfl (fun _ h => h) (fun l _ w hw hwb hg =>
      Or.inl ⟨(LG l w hwb).mp hw, hg, fun h => Or.inl h⟩)
  · refine G.uniq.transfer rfl (fun _ h => h) (fun l _ _ _ => Or.inr ?_)
    rw [ss_lf_nbf, ss_lf_nbf]
    show ((ss_nbf (W'[l.toNat]!).data.toList).filter _).Sublist _
    rw [hnb]
    exact List.Sublist.refl _
  · intro a b ha hb' h
    rcases B2 a b (G.dbin a b ha hb' h) with e | ⟨e, -⟩ | ⟨-, e⟩
    · exact e
    · exact absurd e ha
    · exact absurd e hb'

end Bin

section BinCases
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

/-- The binary watch of `lit ∨ o` is moved to `repr ∨ o`. -/
theorem ss_case_brepl (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) (hp : p < (s.watchesOf lit).size)
    (hb : watchIsBinary (s.watchesOf lit)[p] = true)
    (h1 : watchLit (s.watchesOf lit)[p] ≠ NOT repr) (h2 : vNeg (t.value (watchLit (s.watchesOf lit)[p])) = false)
    (h4 : watchLit (s.watchesOf lit)[p] ≠ repr) :
    SubLI Φ S N s lit repr (p + 1) out (dl.push (s.watchesOf lit)[p])
      (t.modifyWatches (watchLit (s.watchesOf lit)[p])
        (fun ws => substituteLargeWatch ws (binaryWatch lit) (binaryWatch repr) 0)) := by
  have hmem := H.hmem C hp
  have G := H.g
  have hrem := H.rem
  have hnd := H.nd
  obtain ⟨A, W, F, St, rfl, hWs, hWl, hWr, hWn, hFa, hFx⟩ := H.sh
  have hdc := ss_drop_cons _ hp
  generalize (s.watchesOf lit)[p] = head at hb h1 h2 h4 hmem hdc ⊢
  generalize ho : watchLit head = o at h1 h2 h4 ⊢
  have hlo : DBin (VSt (mkS s A W F St) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl) lit o :=
    ⟨head, hmem, hb, ho⟩
  obtain ⟨k1, -, k3, k4, -, -, -⟩ := G.di.dbin hlo
  have k8 : o ≠ NOT lit := G.di.btaut lit o hlo
  have hol : o ≠ lit := Ne.symm k4
  have hoW : o.toNat < W.size := by
    rw [hWs]; exact Nat.lt_of_lt_of_le (validLit_lt k3) C.D.watchesSize
  have hWs2 : (W.modify o.toNat (fun ws => substituteLargeWatch ws (binaryWatch lit) (binaryWatch repr) 0)).size =
      s.watches.size := by simp [hWs]
  have hW2 : ∀ x : Lit, x ≠ o →
      (W.modify o.toNat (fun ws => substituteLargeWatch ws (binaryWatch lit) (binaryWatch repr) 0))[x.toNat]! =
        W[x.toNat]! := fun x hx => by rw [ss_gm s W o x _ hoW, ite_eq_right hx]
  have hWr2 := (hW2 repr (Ne.symm h4)).trans hWr
  show SubLI Φ S N s lit repr (p + 1) out (dl.push head)
    (mkS s A (W.modify o.toNat (fun ws => substituteLargeWatch ws (binaryWatch lit) (binaryWatch repr) 0)) F St)
  refine ⟨⟨A, _, F, St, rfl, hWs2, (hW2 lit (Ne.symm hol)).trans hWl, hWr2,
    (hW2 (NOT lit) (fun e => k8 e.symm)).trans hWn, hFa, hFx⟩, hp, ?_,
    fun q hq hpq hb' hg' => hrem q hq (by omega) hb' hg', ?_⟩
  · have hV := ss_vwo (A := A) (F := F) (St := St) C hWs hWr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl
    have hV' := ss_vwo (A := A) (F := F) (St := St) C hWs2 hWr2 (out.toList ++ (s.watchesOf lit).data.toList.drop (p + 1))
      (dl.push head)
    have hoV : ((VSt (mkS s A W F St) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl).watchesOf o).data.toList =
        (W[o.toNat]!).data.toList := by rw [hV, ite_eq_right hol, ite_eq_right h4]
    rcases substituteLargeWatch_spec W[o.toNat]! (binaryWatch lit) (binaryWatch repr) with ⟨Aw, Bw, e1, -, e3⟩ | ⟨e1, -⟩
    · have hsz : (VSt (mkS s A (W.modify o.toNat (fun ws => substituteLargeWatch ws (binaryWatch lit) (binaryWatch repr) 0))
          F St) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop (p + 1)) (dl.push head)).watches.size =
          (VSt (mkS s A W F St) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl).watches.size := by
        rw [VS_size, VS_size]; exact hWs2.trans hWs.symm
      refine ss_vg_brepl C G _ hsz hb ho h1 h4 (ss_nf h2) C.ur.2 (P := out.toList)
        (Q := (s.watchesOf lit).data.toList.drop (p + 1)) (Aw := Aw) (Bw := Bw) ?_ ?_ ?_ (hoV.trans e1) ?_ ?_
      · rw [hV, ite_eq_left rfl, hdc]
      · have e := hV' lit; rw [ite_eq_left rfl] at e; exact e
      · have e := hV' repr; rw [ite_eq_right (Ne.symm C.ne), ite_eq_left rfl] at e
        rw [hV, ite_eq_right (Ne.symm C.ne), ite_eq_left rfl, List.append_assoc, ← Array.toList_push]; exact e
      · have e := hV' o; rw [ite_eq_right hol, ite_eq_right h4, ss_gm s W o o _ hoW, ite_eq_left rfl] at e
        exact e.trans e3
      · intro x hx1 hx2 hx3
        have e := hV' x; rw [ite_eq_right hx1, ite_eq_right hx2, hW2 x hx3] at e
        rw [hV, ite_eq_right hx1, ite_eq_right hx2]; exact e
    · exfalso
      obtain ⟨w, hw, hwb, hwl⟩ := k1
      rw [hoV] at hw
      exact e1 (by rw [ss_bin_eq hwb, hwl] at hw; exact hw)
  · rw [hdc, List.filter_cons_of_neg (by simp [hb])] at hnd; exact hnd

/-- The binary clause `lit ∨ repr` with `lit ∨ ¬repr`: the unit `lit`. -/
theorem ss_case_bunit (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) (hp : p < (s.watchesOf lit).size)
    (hb : watchIsBinary (s.watchesOf lit)[p] = true) (h4 : watchLit (s.watchesOf lit)[p] = repr) :
    SubFin Φ S N s lit repr (VSt (INC! (t.assignUnit lit) sweep_units) lit repr
      (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl) := by
  have F0 := H.fin C rfl
  have G := H.g
  have hlr := (G.di.dbin ⟨_, H.hmem C hp, hb, h4⟩).2.2.2.2.1
  have hln := (G.di.dbin G.b1).2.2.2.2.1
  have i3 : Implied Φ [lit] :=
    (Implied.resolve2 (x := lit) (o := repr) (r := lit) hlr
      (hln.perm (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp))).perm (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl; rfl)
  obtain ⟨A, W, F, St, rfl, -⟩ := H.sh
  exact ss_fin_unit F0 C.pvl C.zl i3

end BinCases

/-! ### Large watches -/

section LargeH

theorem ss_isF {t : Solver} (hc : t.Core) {y : Lit} (h : vNeg (t.value y) = true) : t.IsFalse y := by
  unfold IsFalse; unfold value at h
  rcases hc.domain y.toNat with e | e | e
  · rw [e] at h; exact absurd h (by decide)
  · rw [e] at h; exact absurd h (by decide)
  · exact e

theorem ss_isT {t : Solver} (hc : t.Core) {y : Lit} (h : vPos (t.value y) = true) : t.IsTrue y := by
  unfold IsTrue; unfold value at h
  rcases hc.domain y.toNat with e | e | e
  · rw [e] at h; exact absurd h (by decide)
  · exact e
  · rw [e] at h; exact absurd h (by decide)

theorem ss_mem_drop (ws : WVec) (k : Nat) : ∀ p q, q = p + k → ∀ (hq : q < ws.size), ws[q] ∈ ws.data.toList.drop p := by
  induction k with
  | zero =>
    intro p q e hq
    have e' : q = p := by omega
    subst e'
    rw [ss_drop_cons ws hq]; exact List.mem_cons_self ..
  | succ k ih =>
    intro p q e hq
    rw [ss_drop_cons ws (by omega)]
    exact List.mem_cons_of_mem _ (ih (p + 1) q (by omega) hq)

theorem ss_filter_mono {α : Type} {p q : α → Bool} : ∀ {L : List α}, (∀ x ∈ L, p x = true → q x = true) →
    (L.filter p).Sublist (L.filter q)
  | [], _ => List.Sublist.slnil
  | x :: L, h => by
    have ih := ss_filter_mono (L := L) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hp : p x = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (h x (List.mem_cons_self ..) hp)]
      exact ih.cons_cons x
    · rw [List.filter_cons_of_neg hp]
      by_cases hq : q x = true
      · rw [List.filter_cons_of_pos hq]; exact ih.cons x
      · rw [List.filter_cons_of_neg hq]; exact ih

/-- `setGarbage` on a clause of the chain. -/
theorem ss_sg {A : Arena} (hl : A.Layout) {c : Ref} (hc : c ∈ A.chain 0 A.sizeWards) :
    (A.setGarbage c true).Layout ∧
    (A.setGarbage c true).chain 0 (A.setGarbage c true).sizeWards = A.chain 0 A.sizeWards ∧
    (∀ x ∈ A.chain 0 A.sizeWards, (A.setGarbage c true).litsL x = A.litsL x ∧
      (A.setGarbage c true).size x = A.size x ∧ (A.setGarbage c true).redundant x = A.redundant x) ∧
    (A.setGarbage c true).garbage c = true ∧
    (∀ x ∈ A.chain 0 A.sizeWards, x ≠ c → (A.setGarbage c true).garbage x = A.garbage x) := by
  obtain ⟨G, hg, hother⟩ := setGarbage_gset hl hc
  exact ⟨G.layout hl, G.chain hl, fun x hx => ⟨(G.size hl hx).2.2, (G.size hl hx).1, (G.flags hx).1⟩, hg,
    fun x hx hne => garbage_of_word0 (hother x hx hne)⟩

theorem sclF_mem {t : Solver} {lit repr a x : Lit} (h : x ∈ sclF t lit repr a) :
    (a = lit ∧ x = repr) ∨ (a ≠ lit ∧ a ≠ repr ∧ vNeg (t.value a) = false ∧ x = a) := by
  unfold sclF at h
  by_cases e1 : a = lit
  · rw [ite_eq_left e1] at h; exact Or.inl ⟨e1, List.mem_singleton.mp h⟩
  · rw [ite_eq_right e1] at h
    by_cases e2 : a = repr
    · rw [ite_eq_left e2] at h; simp at h
    · rw [ite_eq_right e2] at h
      by_cases e3 : vNeg (t.value a) = true
      · rw [ite_eq_left e3] at h; simp at h
      · rw [ite_eq_right e3] at h
        exact Or.inr ⟨e1, e2, by simpa using e3, List.mem_singleton.mp h⟩

theorem ss_nodup_flatMap {α β : Type} (f : α → List β) (hf : ∀ a, (f a).Nodup)
    (hd : ∀ a b, a ≠ b → ∀ x ∈ f a, x ∉ f b) : ∀ {L : List α}, L.Nodup → (L.flatMap f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: L, h => by
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a, ss_nodup_flatMap f hf hd h.2, fun x hx y hy e => ?_⟩
    subst e
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
    exact hd a b (fun e => h.1 (e ▸ hb)) x hx hxb

theorem sclF_len (t : Solver) (lit repr : Lit) : ∀ L : List Lit, (L.flatMap (sclF t lit repr)).length ≤ L.length
  | [] => by simp
  | a :: L => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := sclF_len t lit repr L
    have : (sclF t lit repr a).length ≤ 1 := by unfold sclF; split <;> (try split) <;> (try split) <;> simp
    omega

end LargeH

/-- The facts on the new literals of a live large clause `c` with `lit`. -/
structure SubKF (Φ : (Nat → Bool) → Prop) (t : Solver) (lit repr : Lit) (c : Ref) (K : Array Lit) (already : Bool) :
    Prop where
  live : t.LiveRef c
  irr : t.arena.redundant c = false
  hK : K.toList = (t.clauseL c).flatMap (sclF t lit repr)
  al : already = true ↔ repr ∈ t.clauseL c
  lin : lit ∈ t.clauseL c
  rin : repr ∈ K.toList
  kin : ∀ y ∈ K.toList, y = repr ∨
    (y ∈ t.clauseL c ∧ y ≠ lit ∧ y ≠ repr ∧ y ≠ NOT repr ∧ ¬ t.IsFalse y ∧ ¬ t.IsTrue y)
  cin : ∀ y ∈ t.clauseL c, y = lit ∨ y ∈ K.toList ∨ t.IsFalse y
  nd : K.toList.Nodup
  taut : NoTaut K.toList
  imp : Implied Φ K.toList
  val : ∀ y ∈ K.toList, t.ValidLit y ∧ nvF t.flags t.asg (IDX y).toNat = false
  sz : K.size ≤ (t.arena.size c).toNat

section Large
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

/-- The remaining watches are in the list of `lit` of the virtual state. -/
theorem SubLI.qmem (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) {q : Nat} (hq : q < (s.watchesOf lit).size) (hpq : p ≤ q) :
    (s.watchesOf lit)[q] ∈
      ((VSt t lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl).watchesOf lit).data.toList := by
  obtain ⟨A, W, F, St, rfl, hWs, -, hWr, -, -, -⟩ := H.sh
  rw [ss_vwo C hWs hWr, ite_eq_left rfl]
  exact List.mem_append_right _ (ss_mem_drop _ (q - p) p q (by omega) hq)

/-- The remaining large watches are irredundant clauses of the arena. -/
theorem SubLI.qocc (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) {q : Nat} (hq : q < (s.watchesOf lit).size) (hpq : p ≤ q)
    (hb : watchIsBinary (s.watchesOf lit)[q] = false) :
    watchRef (s.watchesOf lit)[q] ∈ t.refsL ∧ t.arena.redundant (watchRef (s.watchesOf lit)[q]) = false := by
  have h := H.g.di.occ lit ?_ _ (H.qmem C hq hpq) hb
  · obtain ⟨A, W, F, St, rfl, -⟩ := H.sh
    exact ⟨h.1, h.2.1⟩
  · obtain ⟨A, W, F, St, rfl, -⟩ := H.sh
    exact C.ll

theorem ss_kfacts (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) (hp : p < (s.watchesOf lit).size)
    (hb : watchIsBinary (s.watchesOf lit)[p] = false)
    (hg : t.arena.garbage (watchRef (s.watchesOf lit)[p]) = false) {K : Array Lit} {already : Bool}
    (hK : substClauseLits t (watchRef (s.watchesOf lit)[p]) lit repr 0 #[] false = some (K, already)) :
    SubKF Φ t lit repr (watchRef (s.watchesOf lit)[p]) K already := by
  have G := H.g
  have hoc := H.qocc C hp (Nat.le_refl _) hb
  have hlin := H.rem p hp (Nat.le_refl _) hb hg
  obtain ⟨e1, e2, e3⟩ := substClauseLits_some t _ lit repr C.ne 0 #[] false hK
  simp only [List.drop_zero, List.nil_append, Bool.false_eq_true, false_or] at e1 e2 e3
  obtain ⟨A, W, F, St, rfl, -, -, -, -, hFa, -⟩ := H.sh
  generalize watchRef (s.watchesOf lit)[p] = c at hoc hlin hg hK e1 e2 e3 ⊢
  have hlive : (mkS s A W F St).LiveRef c := ⟨hoc.1, hg⟩
  obtain ⟨-, hcnd, hcval⟩ := G.di.live c hlive
  have hcore : (mkS s A W F St).Core :=
    core_congr (v := VSt (mkS s A W F St) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl) rfl rfl
      G.di.core
  have hrin : repr ∈ K.toList := by rw [e1]; exact List.mem_flatMap.mpr ⟨lit, hlin, by simp [sclF]⟩
  have hkin : ∀ y ∈ K.toList, y = repr ∨ (y ∈ (mkS s A W F St).clauseL c ∧ y ≠ lit ∧ y ≠ repr ∧ y ≠ NOT repr ∧
      ¬ (mkS s A W F St).IsFalse y ∧ ¬ (mkS s A W F St).IsTrue y) := by
    intro y hy
    rw [e1] at hy
    obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.mp hy
    rcases sclF_mem hyz with ⟨-, rfl⟩ | ⟨h1, h2, h3, rfl⟩
    · exact Or.inl rfl
    · obtain ⟨h4, h5⟩ := e3 y hz h1 h2
      exact Or.inr ⟨hz, h1, h2, h4, ss_nf h3, ss_nt h5⟩
  have hcin : ∀ y ∈ (mkS s A W F St).clauseL c, y = lit ∨ y ∈ K.toList ∨ (mkS s A W F St).IsFalse y := by
    intro y hy
    by_cases h1 : y = lit
    · exact Or.inl h1
    · by_cases h2 : y = repr
      · exact Or.inr (Or.inl (h2 ▸ hrin))
      · by_cases h3 : vNeg ((mkS s A W F St).value y) = true
        · exact Or.inr (Or.inr (ss_isF hcore h3))
        · refine Or.inr (Or.inl ?_)
          rw [e1]; refine List.mem_flatMap.mpr ⟨y, hy, ?_⟩
          unfold sclF; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; simp
  have hnd : K.toList.Nodup := by
    rw [e1]
    refine ss_nodup_flatMap _ (fun z => by unfold sclF; split <;> (try split) <;> (try split) <;> simp)
      (fun a b hab x hxa hxb => ?_) hcnd
    rcases sclF_mem hxa with ⟨ha1, ha2⟩ | ⟨ha1, ha2, -, ha4⟩ <;>
      rcases sclF_mem hxb with ⟨hb1, hb2⟩ | ⟨hb1, hb2, -, hb4⟩
    · exact hab (ha1.trans hb1.symm)
    · exact hb2 (hb4 ▸ ha2)
    · exact ha2 (ha4 ▸ hb2)
    · exact hab (ha4.symm.trans hb4)
  have htaut : NoTaut K.toList := by
    intro x hx hnx
    have hT := G.di.taut c hlive
    rcases hkin x hx with rfl | ⟨hx1, -, -, hx4, -⟩
    · rcases hkin _ hnx with e | ⟨-, -, -, e, -⟩
      · exact NOT_ne _ e
      · exact e rfl
    · rcases hkin _ hnx with e | ⟨hn1, -⟩
      · exact hx4 (by rw [← e, NOT_NOT])
      · exact hT x hx1 hn1
  have himp : Implied Φ K.toList := by
    refine implied_subst (G.di.db c hlive) (G.di.dbin (G.b2 C)).2.2.2.2.1 (fun y hy => ?_) (fun _ => hrin)
    rcases hcin y hy with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (G.di.notImplied e))
  have hval : ∀ y ∈ K.toList, (mkS s A W F St).ValidLit y ∧
      nvF (mkS s A W F St).flags (mkS s A W F St).asg (IDX y).toNat = false := by
    intro y hy
    rcases hkin y hy with rfl | ⟨hy1, -⟩
    · exact ⟨C.vr, by show nvF F s.asg _ = false; rw [ss_nvF_congr _ hFa]; exact C.nvr⟩
    · exact ⟨hcval y hy1, G.di.act c hlive hoc.2 y hy1⟩
  have hsz : K.size ≤ ((mkS s A W F St).arena.size c).toNat := by
    rw [← Array.length_toList, e1, ← clauseL_length]; exact sclF_len _ _ _ _
  exact ⟨hlive, hoc.2, e1, e2, hlin, hrin, hkin, hcin, hnd, htaut, himp, hval, hsz⟩

/-- A clause with a single new literal: the unit `repr`. -/
theorem ss_case_unit (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) {c : Ref} {K : Array Lit} {already : Bool}
    (KF : SubKF Φ t lit repr c K already) (h1 : K.size = 1) :
    SubFin Φ S N s lit repr (VSt (INC! (t.assignUnit K[0]!) sweep_units) lit repr
      (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl) := by
  have e : K.toList = [repr] := by
    have hl : K.toList.length = 1 := by rw [Array.length_toList]; exact h1
    match hK : K.toList, hl with
    | [y], _ =>
      have := KF.rin; rw [hK] at this; rw [List.mem_singleton.mp this]
  have e0 : K[0]! = repr := by
    rw [getElem!_pos K 0 (by omega), ← Array.getElem_toList]; simp [e]
  rw [e0]
  have F0 := H.fin C rfl
  obtain ⟨A, W, F, St, rfl, -⟩ := H.sh
  have hi := KF.imp; rw [e] at hi
  exact ss_fin_unit F0 C.pvr C.zr hi

end Large

section LargeCases
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

/-- The remaining large watches are irredundant clauses of the arena. -/
theorem SubLI.docc (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) {w : UInt32} (hw : w ∈ (s.watchesOf lit).data.toList.drop p)
    (hb : watchIsBinary w = false) : watchRef w ∈ t.refsL ∧ t.arena.redundant (watchRef w) = false := by
  have G := H.g
  obtain ⟨A, W, F, St, rfl, hWs, -, hWr, -, -, -⟩ := H.sh
  have hm : w ∈ ((VSt (mkS s A W F St) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl).watchesOf
      lit).data.toList := by
    rw [ss_vwo C hWs hWr, ite_eq_left rfl]; exact List.mem_append_right _ hw
  have h := G.di.occ lit C.ll w hm hb
  exact ⟨h.1, h.2.1⟩

theorem ss_sg_mono {A : Arena} {c x : Ref} (hgc : (A.setGarbage c true).garbage c = true)
    (hgo : x ≠ c → (A.setGarbage c true).garbage x = A.garbage x) (h : (A.setGarbage c true).garbage x = false) :
    A.garbage x = false ∧ x ≠ c := by
  have hne : x ≠ c := fun e => by rw [e, hgc] at h; exact Bool.noConfusion h
  exact ⟨(hgo hne).symm.trans h, hne⟩

/-- Coverage when the garbage clause is satisfied by the models of the new state. -/
theorem ss_trel_mcg {V : Solver} (hlay : V.arena.Layout) {c : Ref} (hc : c ∈ V.refsL)
    (hsat : ∀ τ, TauOK (bv (V.markClauseAsGarbage c)) τ → ∃ x ∈ V.clauseL c, τ x = true) :
    TRel (bv V) (bv (V.markClauseAsGarbage c)) := by
  have hsh := markClauseAsGarbage_shape V c
  obtain ⟨-, m2, m3, -⟩ := markClauseAsGarbage_lf V c
  obtain ⟨-, sch, sfx, sgc, sgo⟩ := ss_sg hlay hc
  refine trel_bv (by rw [hsh]) (by rw [hsh]) (by rw [hsh]) (by rw [hsh]) fun τ hτ => ⟨fun r hr hred => ?_, fun a b hab => ?_⟩
  · by_cases e : r = c
    · subst e; exact hsat τ hτ
    · have hl' : (V.markClauseAsGarbage c).LiveRef r := by
        refine ⟨?_, ?_⟩
        · show r ∈ (V.markClauseAsGarbage c).arena.chain 0 (V.markClauseAsGarbage c).arena.sizeWards
          rw [m2, sch]; exact hr.1
        · rw [m2, sgo r hr.1 e]; exact hr.2
      have hred' : (V.markClauseAsGarbage c).arena.redundant r = false := by rw [m2, (sfx r hr.1).2.2]; exact hred
      obtain ⟨x, hx, hv⟩ := tau_large hτ hl' hred'
      refine ⟨x, ?_, hv⟩
      rw [clauseL_eq_litsL, m2, (sfx r hr.1).1] at hx; exact hx
  · have hab' : DBin (V.markClauseAsGarbage c) a b := by unfold DBin watchesOf; rw [m3]; exact hab
    exact tau_bin hτ hab'

/-- The virtual state with a watched live clause marked as garbage (with other flags and
  statistics). -/
theorem SubVG.garb {V : Solver} (G : SubVG Φ S N s lit repr V) {c : Ref}
    (hr : c ∈ V.refsL) (hEW : EnvWatched V c) (hcov : CovP S (bv (V.markClauseAsGarbage c)))
    (Fg : U32Vec) (Sg : Counters) (ha : actF Fg = actF V.flags) (hx : fxS Fg = fxS V.flags) :
    SubVG Φ S N s lit repr { V with arena := V.arena.setGarbage c true, flags := Fg, stats := Sg } := by
  have hlay := G.di.lay
  obtain ⟨-, sch, sfx, sgc, sgo⟩ := ss_sg hlay hr
  obtain ⟨-, -, -, n4⟩ := markClauseAsGarbage_lf V c
  have n5 := markClauseAsGarbage_fxS V c
  obtain ⟨e1, e2, e3⟩ := mcg_fields V c
  have D1 := G.di.garbage hr hcov
  rw [markClauseAsGarbage_shape] at D1
  generalize (V.markClauseAsGarbage c).flags = Fm at D1 n4 n5
  generalize (V.markClauseAsGarbage c).stats = Sm at D1
  have D2 := D1.flagsStats Fg Sg (ha.trans n4.symm) (hx.trans n5.symm)
  have hocc : ∀ (l : Lit), l.toNat < 2 * V.vars.toNat → ∀ w ∈ (V.watchesOf l).data.toList, watchIsBinary w = false →
      watchRef w ∈ V.arena.chain 0 V.arena.sizeWards := fun l hl w hw hb => (G.di.occ l hl w hw hb).1
  have hmono : ∀ x ∈ V.arena.chain 0 V.arena.sizeWards, (V.arena.setGarbage c true).garbage x = false →
      V.arena.garbage x = false := fun x hx h => (ss_sg_mono sgc (sgo x hx) h).1
  have hcl : ∀ x ∈ V.arena.chain 0 V.arena.sizeWards,
      ({ V with arena := V.arena.setGarbage c true, flags := Fg, stats := Sg } : Solver).clauseL x = V.clauseL x :=
    fun x hx => by rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (sfx x hx).1
  refine ⟨D2, ?_, ?_, ?_, ?_, fun a b ha hb h => G.dbin a b ha hb h, G.b1, ?_⟩
  · exact (G.env.garbage hEW).frame e1.symm e2.symm (fun c' _ => by rw [e3]) (fun c' _ i _ => by rw [e3])
  · intro r hl x hx
    have hr' : r ∈ V.arena.chain 0 V.arena.sizeWards := by have := hl.1; unfold refsL at this; rw [sch] at this; exact this
    have h := G.nv r ⟨hr', hmono r hr' hl.2⟩ x (by rw [← hcl r hr']; exact hx)
    show nvF Fg V.asg _ = false
    rw [ss_nvF_congr _ ha]; exact h
  · refine Stale.transfer G.stale rfl (fun l h => h) (fun l hl w hw hb hg => Or.inl ⟨hw, hmono _ (hocc l hl w hw hb) hg,
      fun h => Or.inl ?_⟩)
    rw [hcl _ (hocc l hl w hw hb)]; exact h
  · refine Uniq.transfer G.uniq rfl (fun l h => h) (fun l hl _ _ => Or.inr ?_)
    unfold ss_lf
    refine ss_filter_mono (fun w hw h => ?_)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨h.1, hmono _ (hocc l hl w hw h.1) h.2⟩
  · show (V.arena.setGarbage c true).chain 0 (V.arena.setGarbage c true).sizeWards = s.refsL
    rw [sch]; exact G.refs

/-- A satisfied large clause is marked as garbage. -/
theorem ss_case_none (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) (hp : p < (s.watchesOf lit).size)
    (hb : watchIsBinary (s.watchesOf lit)[p] = false)
    (hg : t.arena.garbage (watchRef (s.watchesOf lit)[p]) = false)
    (hK : substClauseLits t (watchRef (s.watchesOf lit)[p]) lit repr 0 #[] false = none) :
    SubLI Φ S N s lit repr (p + 1) (out.push (s.watchesOf lit)[p]) dl
      (t.markClauseAsGarbage (watchRef (s.watchesOf lit)[p])) := by
  have G := H.g
  have hoc := H.qocc C hp (Nat.le_refl _) hb
  have hlin := H.rem p hp (Nat.le_refl _) hb hg
  have hmem := H.hmem C hp
  have hrem := H.rem
  have hnd := H.nd
  have hdocc : ∀ w, w ∈ (s.watchesOf lit).data.toList.drop p → watchIsBinary w = false → watchRef w ∈ t.refsL :=
    fun w hw hwb => (H.docc C hw hwb).1
  obtain ⟨y, hy, hy1, hy2, hy3⟩ := substClauseLits_none t _ lit repr 0 #[] false hK
  rw [List.drop_zero] at hy
  obtain ⟨A, W, F, St, rfl, hWs, hWl, hWr, hWn, hFa, hFx⟩ := H.sh
  have hEW : EnvWatched (VSt (mkS s A W F St) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl)
      (watchRef (s.watchesOf lit)[p]) := ⟨lit, C.ll, _, hmem, hb, rfl⟩
  generalize watchRef (s.watchesOf lit)[p] = c at hoc hlin hg hy hy1 hy2 hy3 hEW ⊢
  have hlay : A.Layout := G.di.lay
  obtain ⟨-, sch, sfx, sgc, sgo⟩ := ss_sg hlay hoc.1
  have hsh := markClauseAsGarbage_shape (mkS s A W F St) c
  obtain ⟨-, -, -, m4⟩ := markClauseAsGarbage_lf (mkS s A W F St) c
  have m5 := markClauseAsGarbage_fxS (mkS s A W F St) c
  generalize ((mkS s A W F St).markClauseAsGarbage c).flags = Fg at hsh m4 m5
  generalize ((mkS s A W F St).markClauseAsGarbage c).stats = Sg at hsh
  rw [hsh]
  show SubLI Φ S N s lit repr (p + 1) (out.push (s.watchesOf lit)[p]) dl (mkS s (A.setGarbage c true) W Fg Sg)
  have hmono : ∀ x ∈ A.chain 0 A.sizeWards, (A.setGarbage c true).garbage x = false → A.garbage x = false ∧ x ≠ c :=
    fun x hx h => ss_sg_mono sgc (sgo x hx) h
  refine ⟨⟨A.setGarbage c true, W, Fg, Sg, rfl, hWs, hWl, hWr, hWn, m4.trans hFa, m5.trans hFx⟩, hp, ?_,
    fun q hq hpq hb' hg' => ?_, ?_⟩
  · rw [ss_list_keep _ _ hp]
    generalize hV : VSt (mkS s A W F St) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl = V at G hEW
    have hVa : V.arena = A := by rw [← hV]; rfl
    obtain ⟨-, -, n3, -⟩ := markClauseAsGarbage_lf V c
    have hr : c ∈ V.refsL := by unfold refsL; rw [hVa]; exact hoc.1
    have hcore : V.Core := G.di.core
    have hcov : CovP S (bv (V.markClauseAsGarbage c)) := by
      rcases hy3 with rfl | hy3
      · refine G.di.cov.trans (ss_trel_mcg G.di.lay hr fun τ hτ => ?_)
        have hb1 : DBin (V.markClauseAsGarbage c) lit (NOT repr) := by unfold DBin watchesOf; rw [n3]; exact G.b1
        have hcl : ∀ x, x ∈ (mkS s A W F St).clauseL c → x ∈ V.clauseL c := fun x hx => by
          rw [clauseL_eq_litsL, hVa]; exact hx
        rcases tau_bin hτ hb1 with e | e
        · exact ⟨lit, hcl _ hlin, e⟩
        · exact ⟨_, hcl _ hy, e⟩
      · refine G.di.cov_sat hr ⟨y, ?_, ss_isT hcore ?_⟩
        · rw [clauseL_eq_litsL, hVa]; exact hy
        · rw [← hV]; exact hy3
    subst hV
    exact G.garb hr hEW hcov Fg Sg m4 m5
  · have hw : watchRef (s.watchesOf lit)[q] ∈ A.chain 0 A.sizeWards :=
      hdocc _ (ss_mem_drop _ (q - p) p q (by omega) hq) hb'
    have h := hrem q hq (by omega) hb' (hmono _ hw hg').1
    rw [clauseL_eq_litsL] at h ⊢
    show lit ∈ (A.setGarbage c true).litsL _
    rw [(sfx _ hw).1]; exact h
  · rw [ss_drop_cons _ hp] at hnd
    refine ((ss_filter_mono fun w hw h => ?_).trans ((List.sublist_cons_self _ _).filter _)).nodup hnd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨h.1, (hmono _ (hdocc w (by rw [ss_drop_cons _ hp]; exact List.mem_cons_of_mem _ hw) h.1) h.2).1⟩

end LargeCases

section Two
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

/-- The state `V` with the clause `c` marked as garbage, and other flags and statistics. -/
def ssG (V : Solver) (c : Ref) (Fg : U32Vec) (Sg : Counters) : Solver :=
  { V with arena := V.arena.setGarbage c true, flags := Fg, stats := Sg }

/-- The virtual state with the live irredundant large clause of `head` (with `lit` and `o`)
  replaced by the binary clause `repr ∨ o`: the clause is garbage, its watch by `lit` is removed,
  its watch by `o` becomes a binary watch of `repr`, and `repr` gets a binary watch of `o`. -/
theorem ss_vg_lrepl (C : SubSC Φ S N s lit repr) {V : Solver} (G : SubVG Φ S N s lit repr V) (W' : Array WVec)
    (hsz : W'.size = V.watches.size) {head : UInt32} {o : Lit} (hb : watchIsBinary head = false)
    (hc : V.LiveRef (watchRef head)) (hred : V.arena.redundant (watchRef head) = false)
    (hlc : lit ∈ V.clauseL (watchRef head)) (hoc : o ∈ V.clauseL (watchRef head))
    (h1 : o ≠ NOT repr) (h4 : o ≠ repr) (hol : o ≠ lit) (hnf : ¬ V.IsFalse o) (hnr : ¬ V.IsFalse repr)
    (hnv : nvF V.flags V.asg (IDX o).toNat = false) (himp : Implied Φ [repr, o])
    {P Q Aw Bw : List UInt32}
    (hl : (V.watchesOf lit).data.toList = P ++ head :: Q) (hl' : (W'[lit.toNat]!).data.toList = P ++ Q)
    (hr' : (W'[repr.toNat]!).data.toList = (V.watchesOf repr).data.toList ++ [binaryWatch o])
    (ho : (V.watchesOf o).data.toList = Aw ++ head :: Bw)
    (ho' : (W'[o.toNat]!).data.toList = Aw ++ binaryWatch repr :: Bw)
    (hx : ∀ x : Lit, x ≠ lit → x ≠ repr → x ≠ o → (W'[x.toNat]!).data.toList = (V.watchesOf x).data.toList)
    (Fg : U32Vec) (Sg : Counters) (ha : actF Fg = actF V.flags) (hfx : fxS Fg = fxS V.flags) :
    SubVG Φ S N s lit repr { ssG V (watchRef head) Fg Sg with watches := W' } := by
  have D := G.di
  generalize hcd : watchRef head = c at hc hred hlc hoc ⊢
  have hlay := D.lay
  obtain ⟨-, sch, sfx, sgc, sgo⟩ := ss_sg hlay hc.1
  obtain ⟨-, kl, -, -, -, -, -⟩ := D.dbin G.b1
  have hb2 := G.b2 C
  obtain ⟨-, -, kr, -, -, -, kr7⟩ := D.dbin hb2
  have ko : V.ValidLit o := (D.live c hc).2.2 o hoc
  have hl31 := ss_lt31 G.env kl
  have ho31 := ss_lt31 G.env ko
  have hr31 := ss_lt31 G.env kr
  have hne := C.ne
  have hEW : EnvWatched V c := ⟨lit, validLit_lt kl, head, by rw [hl]; simp, hb, hcd⟩
  have G0 : SubVG Φ (fun _ => True) N s lit repr V :=
    ⟨D.withCov (CovP.of trivial), G.env, G.nv, G.stale, G.uniq, G.dbin, G.b1, G.refs⟩
  have G1 : SubVG Φ (fun _ => True) N s lit repr (ssG V c Fg Sg) := G0.garb hc.1 hEW (CovP.of trivial) Fg Sg ha hfx
  have D1 := G1.di
  have hwo : ∀ x, (({ ssG V c Fg Sg with watches := W' } : Solver).watchesOf x).data.toList =
      (W'[x.toNat]!).data.toList := fun _ => rfl
  -- membership
  have M1 : ∀ x w, w ∈ (W'[x.toNat]!).data.toList → w ∈ (V.watchesOf x).data.toList ∨
      (x = repr ∧ w = binaryWatch o) ∨ (x = o ∧ w = binaryWatch repr) := by
    intro x w hw
    by_cases e1 : x = lit
    · rw [e1, hl'] at hw; rw [e1, hl]
      left; rcases List.mem_append.mp hw with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · by_cases e2 : x = repr
      · rw [e2, hr'] at hw; rw [e2]
        rcases List.mem_append.mp hw with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨rfl, List.mem_singleton.mp h⟩)
      · by_cases e3 : x = o
        · rw [e3, ho'] at hw; rw [e3, ho]
          rcases List.mem_append.mp hw with h | h
          · exact Or.inl (List.mem_append_left _ h)
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inr (Or.inr ⟨rfl, h⟩)
            · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        · rw [hx x e1 e2 e3] at hw; exact Or.inl hw
  have M2 : ∀ x w, w ∈ (V.watchesOf x).data.toList → w ∈ (W'[x.toNat]!).data.toList ∨ w = head := by
    intro x w hw
    by_cases e1 : x = lit
    · rw [e1, hl] at hw; rw [e1, hl']
      rcases List.mem_append.mp hw with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr h
        · exact Or.inl (List.mem_append_right _ h)
    · by_cases e2 : x = repr
      · rw [e2] at hw; rw [e2, hr']; exact Or.inl (List.mem_append_left _ hw)
      · by_cases e3 : x = o
        · rw [e3, ho] at hw; rw [e3, ho']
          rcases List.mem_append.mp hw with h | h
          · exact Or.inl (List.mem_append_left _ h)
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inr h
            · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        · rw [hx x e1 e2 e3]; exact Or.inl hw
  have hbo := binary_is_binary o ho31
  have hbr := binary_is_binary repr hr31
  -- the large words
  have hnb : ∀ x, (ss_nbf (W'[x.toNat]!).data.toList).Sublist (ss_nbf (V.watchesOf x).data.toList) := by
    intro x
    by_cases e1 : x = lit
    · rw [e1, hl', hl, ss_nbf_append, ss_nbf_append, ss_nbf_large hb]
      exact (List.Sublist.refl _).append (List.sublist_cons_self _ _)
    · by_cases e2 : x = repr
      · have e : ss_nbf [binaryWatch o] = [] := by unfold ss_nbf; simp [hbo]
        rw [e2, hr', ss_nbf_append, e, List.append_nil]; exact List.Sublist.refl _
      · by_cases e3 : x = o
        · rw [e3, ho', ho, ss_nbf_append, ss_nbf_append, ss_nbf_bin hbr, ss_nbf_large hb]
          exact (List.Sublist.refl _).append (List.sublist_cons_self _ _)
        · rw [hx x e1 e2 e3]; exact List.Sublist.refl _
  have LG1 : ∀ x w, watchIsBinary w = false → w ∈ (W'[x.toNat]!).data.toList → w ∈ (V.watchesOf x).data.toList :=
    fun x w hwb hw => (ss_mem_nbf hwb).mp ((hnb x).subset ((ss_mem_nbf hwb).mpr hw))
  -- binary clauses
  have B1 : ∀ a b, DBin { ssG V c Fg Sg with watches := W' } a b → DBin V a b ∨ (a = repr ∧ b = o) ∨
      (a = o ∧ b = repr) := by
    intro a b ⟨w, hw, hwb, hwl⟩
    rcases M1 a w hw with h | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨w, h, hwb, hwl⟩
    · exact Or.inr (Or.inl ⟨e1, by rw [← hwl, e2, watchLit_binary o ho31]⟩)
    · exact Or.inr (Or.inr ⟨e1, by rw [← hwl, e2, watchLit_binary repr hr31]⟩)
  have B2 : ∀ a b, DBin V a b → DBin { ssG V c Fg Sg with watches := W' } a b := by
    intro a b ⟨w, hw, hwb, hwl⟩
    rcases M2 a w hw with h | e
    · exact ⟨w, h, hwb, hwl⟩
    · rw [e, hb] at hwb; exact absurd hwb (by decide)
  have hro : DBin { ssG V c Fg Sg with watches := W' } repr o :=
    ⟨binaryWatch o, by rw [hwo, hr']; simp, hbo, watchLit_binary o ho31⟩
  -- counts
  have hF : ∀ x y, bcnt (W'[x.toNat]!).data.toList y + 0 =
      bcnt (V.watchesOf x).data.toList y + sub_ind x y repr o := by
    intro x y
    by_cases e1 : x = lit
    · rw [e1, hl', hl, bcnt_append, bcnt_append, show head :: Q = [head] ++ Q from rfl, bcnt_append,
        ss_bcnt_large hb, sub_ind_z hne (Ne.symm hol)]
      omega
    · by_cases e2 : x = repr
      · rw [e2, hr', bcnt_append, bcnt_bw ho31, sub_ind_l (Ne.symm h4)]
        omega
      · by_cases e3 : x = o
        · rw [e3, ho', ho, bcnt_append, bcnt_append, show binaryWatch repr :: Bw = [binaryWatch repr] ++ Bw from rfl,
            show head :: Bw = [head] ++ Bw from rfl, bcnt_append, bcnt_append, bcnt_bw hr31, ss_bcnt_large hb,
            sub_ind_r h4]
          omega
        · rw [hx x e1 e2 e3, sub_ind_z e2 e3]
  have hcnt : ∀ a b : Lit, bcnt (W'[a.toNat]!).data.toList b = bcnt (W'[b.toNat]!).data.toList a :=
    ss_cnt_symm (g := fun a b => bcnt (V.watchesOf a).data.toList b) (fun a b => D.bcnt_symm a b)
      (fun _ _ => 0) (fun a b => sub_ind a b repr o) (fun _ _ => rfl) (fun a b => sub_ind_comm a b repr o) hF
  -- the new binary clause
  have hnew : ∀ a b, DBin { ssG V c Fg Sg with watches := W' } a b → DBin (ssG V c Fg Sg) a b ∨
      NewBin Φ (ssG V c Fg Sg) a b := by
    intro a b h
    have NB : NewBin Φ (ssG V c Fg Sg) repr o := ⟨kr, ko, Ne.symm h4, h1, himp, hnr, hnf,
      by show nvF Fg V.asg _ = false; rw [ss_nvF_congr _ ha]; exact kr7,
      by show nvF Fg V.asg _ = false; rw [ss_nvF_congr _ ha]; exact hnv⟩
    rcases B1 a b h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr NB
    · exact Or.inr NB.symm
  have hiw : ∀ (l : Lit), 2 * (ssG V c Fg Sg).vars.toNat ≤ l.toNat → (W'[l.toNat]!).data.toList = [] := by
    intro l hl
    change 2 * V.vars.toNat ≤ l.toNat at hl
    have := validLit_lt kl; have := validLit_lt ko; have := validLit_lt kr
    rw [hx l (by intro e; subst e; omega) (by intro e; subst e; omega) (by intro e; subst e; omega)]
    exact D.hiw l hl
  have hconn : true = true → ∀ r, (ssG V c Fg Sg).LiveRef r → (ssG V c Fg Sg).arena.redundant r = false →
      ∀ x ∈ (ssG V c Fg Sg).clauseL r, largeWatch r ∈ (W'[x.toNat]!).data.toList := by
    intro hT r hr hrd x hx'
    rcases M2 x _ (D1.conn hT r hr hrd x hx') with h | e
    · exact h
    · exfalso
      have e2 : r = c := by
        rw [← watchRef_largeWatch r (ref_lt_of_mem D1.lay hr.1), e, hcd]
      have h2 := hr.2
      rw [e2] at h2
      exact absurd (sgc.symm.trans h2) (by decide)
  have D2 := D1.rewatch W' hsz hcnt hnew
    (fun l hl w hw hwb => ⟨(D1.occ l hl w (LG1 l w hwb hw) hwb).1, (D1.occ l hl w (LG1 l w hwb hw) hwb).2.1⟩)
    hiw hconn (CovP.of trivial)
  -- coverage
  have hcov : CovP S (bv { ssG V c Fg Sg with watches := W' }) := by
    refine D.cov.trans (trel_bv rfl rfl rfl rfl fun τ hτ => ⟨fun r hr hrd => ?_, fun a b hab => tau_bin hτ (B2 a b hab)⟩)
    by_cases e : r = c
    · subst e
      refine tau_subst (tau_eqv hτ (B2 _ _ G.b1) (B2 _ _ hb2)) (K := [repr, o]) (fun y hy => ?_) hlc ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl hoc
      · rcases tau_bin hτ hro with e | e
        · exact ⟨repr, by simp, e⟩
        · exact ⟨o, by simp, e⟩
    · have hl2 : ({ ssG V c Fg Sg with watches := W' } : Solver).LiveRef r := by
        refine ⟨?_, ?_⟩
        · show r ∈ (V.arena.setGarbage c true).chain 0 (V.arena.setGarbage c true).sizeWards
          rw [sch]; exact hr.1
        · show (V.arena.setGarbage c true).garbage r = false
          rw [sgo r hr.1 e]; exact hr.2
      have hrd2 : ({ ssG V c Fg Sg with watches := W' } : Solver).arena.redundant r = false := by
        show (V.arena.setGarbage c true).redundant r = false
        rw [(sfx r hr.1).2.2]; exact hrd
      obtain ⟨x, hx2, hv⟩ := tau_large hτ hl2 hrd2
      refine ⟨x, ?_, hv⟩
      rw [clauseL_eq_litsL] at hx2 ⊢
      have e2 : (V.arena.setGarbage c true).litsL r = V.arena.litsL r := (sfx r hr.1).1
      rw [← e2]; exact hx2
  refine ⟨D2.withCov hcov, ?_, G1.nv, ?_, ?_, fun a b ha hb h => B2 a b (G.dbin a b ha hb h), B2 _ _ G.b1, G1.refs⟩
  · refine G1.env.transfer rfl (fun c' ⟨l, hl, w, hw, hwb, hwr⟩ => ⟨l, hl, w, LG1 l w hwb hw, hwb, hwr⟩)
      (fun l hl w hw hwb => ?_) 0 (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩)
      (fun hc => ⟨Nat.le_refl _, G1.env.lits 0 hc, G1.env.dist 0 hc⟩)
    rcases M1 l w hw with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · refine Or.inr ⟨by rw [watchLit_binary o ho31]; exact validLit_lt ko, ?_⟩
      rw [watchLit_binary o ho31, ss_div_iff]; exact ss_var_of_ne h4 h1
    · refine Or.inr ⟨by rw [watchLit_binary repr hr31]; exact validLit_lt kr, ?_⟩
      rw [watchLit_binary repr hr31, ss_div_iff]
      exact ss_var_of_ne (Ne.symm h4) (fun e => h1 (by rw [e, NOT_NOT]))
  · exact G1.stale.transfer rfl (fun _ h => h) (fun l _ w hw hwb hg =>
      Or.inl ⟨LG1 l w hwb hw, hg, fun h => Or.inl h⟩)
  · refine G1.uniq.transfer rfl (fun _ h => h) (fun l _ _ _ => Or.inr ?_)
    rw [ss_lf_nbf, ss_lf_nbf]
    exact (hnb l).filter _

end Two

section TwoCase
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

theorem ss_xor (a b : Lit) : a ^^^ b ^^^ b = a := by rw [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero]

/-- The other literal of two new literals. -/
theorem ss_two {t : Solver} {c : Ref} {K : Array Lit} {already : Bool} (KF : SubKF Φ t lit repr c K already)
    (h2 : K.size = 2) {o : Lit} (eo : K[0]! ^^^ K[1]! ^^^ repr = o) :
    o ∈ K.toList ∧ o ≠ repr ∧ Implied Φ [repr, o] := by
  have hl : K.toList.length = 2 := by rw [Array.length_toList]; exact h2
  obtain ⟨a, b, hab⟩ : ∃ a b, K.toList = [a, b] := by
    match hK : K.toList, hl with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have e0 : K[0]! = a := by rw [getElem!_pos K 0 (by omega), ← Array.getElem_toList]; simp [hab]
  have e1 : K[1]! = b := by rw [getElem!_pos K 1 (by omega), ← Array.getElem_toList]; simp [hab]
  have hnd := KF.nd
  have hrin := KF.rin
  have himp := KF.imp
  rw [hab] at hnd hrin himp ⊢
  rw [e0, e1] at eo
  have hne : a ≠ b := by simpa using hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrin
  rcases hrin with e | e
  · have eb : o = b := by rw [← eo, ← e, UInt32.xor_comm repr b, ss_xor]
    rw [eb]
    refine ⟨by simp, fun h => hne (e.symm.trans h.symm), ?_⟩
    rw [e]; exact himp
  · have ea : o = a := by rw [← eo, ← e, ss_xor]
    rw [ea]
    refine ⟨by simp, fun h => hne (h.trans e), ?_⟩
    rw [e]; exact himp.perm (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)

theorem ss_mal_shape (s : Solver) (A : Arena) (W : Array WVec) (F : U32Vec) (St : Counters) (K : Array Lit) :
    (mkS s A W F St).markAddedLiterals K =
      mkS s A W ((mkS s A W F St).markAddedLiterals K).flags ((mkS s A W F St).markAddedLiterals K).stats := by
  have h1 := strip_markAddedLiterals (mkS s A W F St) K
  generalize (mkS s A W F St).markAddedLiterals K = u at h1 ⊢
  calc u = { strip u with flags := u.flags, stats := u.stats } := rfl
    _ = { strip (mkS s A W F St) with flags := u.flags, stats := u.stats } := by rw [h1]
    _ = _ := rfl

/-- A clause with two new literals `repr` and `o`: the binary clause `repr ∨ o` replaces it. -/
theorem ss_case_two (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) (hp : p < (s.watchesOf lit).size)
    (hb : watchIsBinary (s.watchesOf lit)[p] = false) {K : Array Lit} {already : Bool}
    (KF : SubKF Φ t lit repr (watchRef (s.watchesOf lit)[p]) K already) (h2 : K.size = 2) {o : Lit}
    (eo : K[0]! ^^^ K[1]! ^^^ repr = o) (St3 : Counters) :
    SubLI Φ S N s lit repr (p + 1) out (dl.push (binaryWatch o))
      { t.markAddedLiterals K with
        arena := (t.markAddedLiterals K).arena.setGarbage (watchRef (s.watchesOf lit)[p]) true,
        watches := (t.markAddedLiterals K).watches.modify o.toNat
          (fun ws => substituteLargeWatch ws (s.watchesOf lit)[p] (binaryWatch repr) 0),
        stats := St3 } := by
  obtain ⟨hoK, hor, himp⟩ := ss_two KF h2 eo
  obtain ⟨hoc, hol, -, hon, hnfo, -⟩ := (KF.kin o hoK).resolve_left hor
  have hvo := KF.val o hoK
  have hlive := KF.live
  have hirr := KF.irr
  have hlin := KF.lin
  have hmem := H.hmem C hp
  have G := H.g
  have hrem := H.rem
  have hnd := H.nd
  have hdocc : ∀ w, w ∈ (s.watchesOf lit).data.toList.drop p → watchIsBinary w = false → watchRef w ∈ t.refsL :=
    fun w hw hwb => (H.docc C hw hwb).1
  obtain ⟨A, W, F, St, rfl, hWs, hWl, hWr, hWn, hFa, hFx⟩ := H.sh
  rw [ss_mal_shape]
  obtain ⟨mf1, mf2, -⟩ := markAddedLiterals_flags (mkS s A W F St) K
  generalize ((mkS s A W F St).markAddedLiterals K).flags = F1 at mf1 mf2 ⊢
  have hdc := ss_drop_cons _ hp
  generalize (s.watchesOf lit)[p] = head at hb hmem hdc hlive hirr hlin hoc hnfo ⊢
  generalize hcd : watchRef head = c at hlive hirr hlin hoc ⊢
  have hlay : A.Layout := G.di.lay
  obtain ⟨-, sch, sfx, sgc, sgo⟩ := ss_sg hlay hlive.1
  have hmono : ∀ x ∈ A.chain 0 A.sizeWards, (A.setGarbage c true).garbage x = false → A.garbage x = false ∧ x ≠ c :=
    fun x hx h => ss_sg_mono sgc (sgo x hx) h
  have hon' : o ≠ NOT lit := fun e => G.di.taut c hlive lit hlin (by rw [← e]; exact hoc)
  have hoW : o.toNat < W.size := by
    rw [hWs]; exact Nat.lt_of_lt_of_le (validLit_lt hvo.1) C.D.watchesSize
  have hWs2 : (W.modify o.toNat (fun ws => substituteLargeWatch ws head (binaryWatch repr) 0)).size =
      s.watches.size := by simp [hWs]
  have hW2 : ∀ x : Lit, x ≠ o →
      (W.modify o.toNat (fun ws => substituteLargeWatch ws head (binaryWatch repr) 0))[x.toNat]! = W[x.toNat]! :=
    fun x hx => by rw [ss_gm s W o x _ hoW, ite_eq_right hx]
  have hWr2 := (hW2 repr (Ne.symm hor)).trans hWr
  show SubLI Φ S N s lit repr (p + 1) out (dl.push (binaryWatch o))
    (mkS s (A.setGarbage c true) (W.modify o.toNat (fun ws => substituteLargeWatch ws head (binaryWatch repr) 0)) F1 St3)
  refine ⟨⟨A.setGarbage c true, _, F1, St3, rfl, hWs2, (hW2 lit (Ne.symm hol)).trans hWl, hWr2,
    (hW2 (NOT lit) (fun e => hon' e.symm)).trans hWn, mf1.trans hFa, mf2.trans hFx⟩, hp, ?_,
    fun q hq hpq hb' hg' => ?_, ?_⟩
  · have hV := ss_vwo (A := A) (F := F) (St := St) C hWs hWr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl
    have hV' := ss_vwo (A := A.setGarbage c true) (F := F1) (St := St3) C hWs2 hWr2
      (out.toList ++ (s.watchesOf lit).data.toList.drop (p + 1)) (dl.push (binaryWatch o))
    have hoV : ((VSt (mkS s A W F St) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl).watchesOf o).data.toList =
        (W[o.toNat]!).data.toList := by rw [hV, ite_eq_right hol, ite_eq_right hor]
    rcases substituteLargeWatch_spec W[o.toNat]! head (binaryWatch repr) with ⟨Aw, Bw, e1, -, e3⟩ | ⟨e1, -⟩
    · have hsz : (VSt (mkS s (A.setGarbage c true) (W.modify o.toNat (fun ws => substituteLargeWatch ws head
          (binaryWatch repr) 0)) F1 St3) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop (p + 1))
          (dl.push (binaryWatch o))).watches.size =
          (VSt (mkS s A W F St) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl).watches.size := by
        rw [VS_size, VS_size]; exact hWs2.trans hWs.symm
      have R := ss_vg_lrepl C G _ hsz hb (by rw [hcd]; exact hlive) (by rw [hcd]; exact hirr)
        (by rw [hcd]; exact hlin) (by rw [hcd]; exact hoc) hon hor hol hnfo C.ur.2 hvo.2 himp
        (P := out.toList) (Q := (s.watchesOf lit).data.toList.drop (p + 1)) (Aw := Aw) (Bw := Bw) ?_ ?_ ?_
        (hoV.trans e1) ?_ ?_ F1 St3 mf1 mf2
      · rw [hcd] at R; exact R
      · rw [hV, ite_eq_left rfl, hdc]
      · have e := hV' lit; rw [ite_eq_left rfl] at e; exact e
      · have e := hV' repr; rw [ite_eq_right (Ne.symm C.ne), ite_eq_left rfl] at e
        rw [hV, ite_eq_right (Ne.symm C.ne), ite_eq_left rfl, List.append_assoc, ← Array.toList_push]; exact e
      · have e := hV' o; rw [ite_eq_right hol, ite_eq_right hor, ss_gm s W o o _ hoW, ite_eq_left rfl] at e
        exact e.trans e3
      · intro x hx1 hx2 hx3
        have e := hV' x; rw [ite_eq_right hx1, ite_eq_right hx2, hW2 x hx3] at e
        rw [hV, ite_eq_right hx1, ite_eq_right hx2]; exact e
    · exfalso
      have hw := G.di.conn rfl c hlive hirr o hoc
      rw [hoV] at hw
      exact e1 (by rw [ss_large_eq hb, hcd]; exact hw)
  · have hw : watchRef (s.watchesOf lit)[q] ∈ A.chain 0 A.sizeWards :=
      hdocc _ (ss_mem_drop _ (q - p) p q (by omega) hq) hb'
    have h := hrem q hq (by omega) hb' (hmono _ hw hg').1
    rw [clauseL_eq_litsL] at h ⊢
    show lit ∈ (A.setGarbage c true).litsL _
    rw [(sfx _ hw).1]; exact h
  · rw [ss_drop_cons _ hp] at hnd
    refine ((ss_filter_mono fun w hw h => ?_).trans ((List.sublist_cons_self _ _).filter _)).nodup hnd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨h.1, (hmono _ (hdocc w (by rw [ss_drop_cons _ hp]; exact List.mem_cons_of_mem _ hw) h.1) h.2).1⟩

end TwoCase

section Shrink
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

theorem ss_pw_mem {L : List Lit} (h : L.Pairwise (fun a b => a / 2 ≠ b / 2)) {a b : Lit} (ha : a ∈ L) (hb : b ∈ L)
    (hne : a ≠ b) : a / 2 ≠ b / 2 := by
  have h2 : L.Pairwise (fun a b => a ≠ b → a / 2 ≠ b / 2) :=
    List.Pairwise.imp (S := fun a b => a ≠ b → a / 2 ≠ b / 2) (fun h' _ => h') h
  have h3 : L.Pairwise (flip (fun a b : Lit => a ≠ b → a / 2 ≠ b / 2)) :=
    List.Pairwise.imp (S := flip (fun a b : Lit => a ≠ b → a / 2 ≠ b / 2)) (fun h' _ e => h' e.symm) h
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ h => absurd rfl h) h2 h3 ha hb hne

theorem ss_lit_of_litsL {A B : Arena} {c : Ref} (hs : B.size c = A.size c) (hl : B.litsL c = A.litsL c) (i : Nat)
    (hi : i < (A.size c).toNat) : B.lit c i = A.lit c i := by
  have h1 : i < (B.litsL c).length := by rw [Arena.length_litsL, hs]; exact hi
  rw [← Arena.getElem_litsL B c i h1, List.getElem_of_eq hl h1, Arena.getElem_litsL]

/-- The virtual state with the live irredundant large clause `c` (with `lit`) shrunken in place to
  the new literals `K`, watched by `repr` (a new watch unless `repr` was in the clause). -/
theorem ss_vg_shrink (C : SubSC Φ S N s lit repr) {V : Solver} (G : SubVG Φ S N s lit repr V) (W' : Array WVec)
    (hsz : W'.size = V.watches.size) {c : Ref} {K : Array Lit} {already : Bool}
    (KF : SubKF Φ V lit repr c K already) (h3 : 3 ≤ K.size) (hnr : ¬ V.IsFalse repr) {E : List UInt32}
    (hE : (E = [] ∧ already = true) ∨ (E = [largeWatch c] ∧ already = false))
    (hr' : (W'[repr.toNat]!).data.toList = (V.watchesOf repr).data.toList ++ E)
    (hx : ∀ x : Lit, x ≠ repr → (W'[x.toNat]!).data.toList = (V.watchesOf x).data.toList)
    (hEW : EnvWatched V c) (Fg : U32Vec) (Sg : Counters) (ha : actF Fg = actF V.flags) (hfx : fxS Fg = fxS V.flags) :
    SubVG Φ S N s lit repr { V with arena := sshA V.arena c K, watches := W', flags := Fg, stats := Sg } := by
  have D := G.di
  have hlay := D.lay
  have hc := KF.live
  obtain ⟨-, -, hcval⟩ := D.live c hc
  have hvalid : ∀ k, k < (V.arena.size c).toNat → V.arena.lit c k ≠ INVALID_LIT := by
    intro k hk e
    have hv := hcval _ (mem_litsL_iff.mpr ⟨k, hk, rfl⟩)
    rw [e] at hv
    have h1 := validLit_lt hv
    have h2 : V.vars.toNat < 2 ^ 30 := G.env.vars
    have h3 : INVALID_LIT.toNat = 4294967295 := rfl
    omega
  obtain ⟨A1, A2, A3, A4, A5, A6, A7⟩ := sshA_spec hlay hc.1 KF.sz hvalid
  have hc31 : c.toNat < 2 ^ 31 := ref_lt_of_mem hlay hc.1
  have hwc := watchRef_largeWatch c hc31
  have hlb := largeWatch_not_binary c
  have hb2 := G.b2 C
  have hrl := validLit_lt (D.dbin hb2).2.2.1
  -- the garbage bits of the watched clauses
  have hocc : ∀ (l : Lit), l.toNat < 2 * V.vars.toNat → ∀ w ∈ (V.watchesOf l).data.toList, watchIsBinary w = false →
      watchRef w ∈ V.arena.chain 0 V.arena.sizeWards := fun l hl w hw hb => (D.occ l hl w hw hb).1
  have hgar : ∀ x ∈ V.arena.chain 0 V.arena.sizeWards, (sshA V.arena c K).garbage x = V.arena.garbage x := by
    intro x hx
    by_cases e : x = c
    · rw [e]; exact A4
    · exact garbage_of_word0 (A3 x hx e).1
  -- membership
  have M1 : ∀ x w, w ∈ (W'[x.toNat]!).data.toList → w ∈ (V.watchesOf x).data.toList ∨
      (x = repr ∧ w = largeWatch c ∧ already = false) := by
    intro x w hw
    by_cases e : x = repr
    · rw [e, hr'] at hw; rw [e]
      rcases List.mem_append.mp hw with h | h
      · exact Or.inl h
      · rcases hE with ⟨rfl, -⟩ | ⟨rfl, h2⟩
        · simp at h
        · exact Or.inr ⟨rfl, List.mem_singleton.mp h, h2⟩
    · rw [hx x e] at hw; exact Or.inl hw
  have M2 : ∀ x w, w ∈ (V.watchesOf x).data.toList → w ∈ (W'[x.toNat]!).data.toList := by
    intro x w hw
    by_cases e : x = repr
    · rw [e] at hw; rw [e, hr']; exact List.mem_append_left _ hw
    · rw [hx x e]; exact hw
  have B1 : ∀ a b, DBin { V with watches := W' } a b → DBin V a b := by
    intro a b ⟨w, hw, hwb, hwl⟩
    rcases M1 a w hw with h | ⟨-, e, -⟩
    · exact ⟨w, h, hwb, hwl⟩
    · rw [e, hlb] at hwb; exact absurd hwb (by decide)
  have B2 : ∀ a b, DBin V a b → DBin { V with watches := W' } a b :=
    fun a b ⟨w, hw, hwb, hwl⟩ => ⟨w, M2 a w hw, hwb, hwl⟩
  have hbE : ∀ y, bcnt E y = 0 := by
    intro y; rcases hE with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rfl
    · exact ss_bcnt_large hlb y
  have hcnt0 : ∀ x y, bcnt (W'[x.toNat]!).data.toList y = bcnt (V.watchesOf x).data.toList y := by
    intro x y
    by_cases e : x = repr
    · rw [e, hr', bcnt_append, hbE, Nat.add_zero]
    · rw [hx x e]
  have hcnt : ∀ a b : Lit, bcnt (W'[a.toNat]!).data.toList b = bcnt (W'[b.toNat]!).data.toList a := by
    intro a b; rw [hcnt0, hcnt0]; exact D.bcnt_symm a b
  have hiw : ∀ (l : Lit), 2 * V.vars.toNat ≤ l.toNat → (W'[l.toNat]!).data.toList = [] := by
    intro l hl
    rw [hx l (by intro e; subst e; omega)]
    exact D.hiw l hl
  have hcov1 : CovP S (bv { V with watches := W' }) :=
    D.cov.trans (trel_bv rfl rfl rfl rfl fun τ hτ => ⟨fun r hr hrd => tau_large hτ hr hrd,
      fun a b hab => tau_bin hτ (B2 a b hab)⟩)
  have D1 := D.rewatch W' hsz hcnt (fun a b h => Or.inl (B1 a b h))
    (fun l hl w hw hwb => by
      rcases M1 l w hw with h | ⟨-, e, -⟩
      · exact ⟨(D.occ l hl w h hwb).1, (D.occ l hl w h hwb).2.1⟩
      · rw [e, hwc]; exact ⟨hc.1, KF.irr⟩)
    hiw (fun hT r hr hrd x hx' => M2 x _ (D.conn hT r hr hrd x hx')) hcov1
  have D2 := D1.flagsStats Fg Sg ha hfx
  -- the new clause
  have hkin := KF.kin
  have hnf : ∀ y ∈ K.toList, ¬ V.IsFalse y := by
    intro y hy
    rcases hkin y hy with rfl | ⟨-, -, -, -, h, -⟩
    · exact hnr
    · exact h
  have hnv : ∀ y ∈ K.toList, nvF Fg V.asg (IDX y).toNat = false := by
    intro y hy; rw [ss_nvF_congr _ ha]; exact (KF.val y hy).2
  have hcw : ∀ y ∈ K.toList, largeWatch c ∈ (W'[y.toNat]!).data.toList := by
    intro y hy
    rcases hkin y hy with rfl | ⟨hy1, -⟩
    · rcases hE with ⟨rfl, h2⟩ | ⟨rfl, -⟩
      · exact M2 _ _ (D.conn rfl c hc KF.irr _ (KF.al.mp h2))
      · rw [hr']; exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact M2 _ _ (D.conn rfl c hc KF.irr y hy1)
  -- the models
  have hcov : CovP S (bv { V with arena := sshA V.arena c K, watches := W', flags := Fg, stats := Sg }) := by
    refine D.cov.trans (trel_bv rfl rfl rfl rfl fun τ hτ => ⟨fun r hr hrd => ?_, fun a b hab => tau_bin hτ (B2 a b hab)⟩)
    have hlr : ({ V with arena := sshA V.arena c K, watches := W', flags := Fg, stats := Sg } : Solver).LiveRef r := by
      refine ⟨?_, ?_⟩
      · show r ∈ (sshA V.arena c K).chain 0 (sshA V.arena c K).sizeWards
        rw [A2]; exact hr.1
      · show (sshA V.arena c K).garbage r = false
        rw [hgar r hr.1]; exact hr.2
    have hrd2 : (sshA V.arena c K).redundant r = false := by
      by_cases e : r = c
      · rw [e, A5]; exact KF.irr
      · rw [redundant_of_word0 (A3 r hr.1 e).1]; exact hrd
    obtain ⟨x, hx2, hv⟩ := tau_large hτ hlr hrd2
    by_cases e : r = c
    · subst e
      have hxK : x ∈ K.toList := by
        have : x ∈ (sshA V.arena r K).litsL r := hx2
        rw [A6] at this; exact this
      refine tau_subst (tau_eqv hτ (B2 _ _ G.b1) (B2 _ _ hb2)) (K := K.toList) (fun y hy => ?_) KF.lin ⟨x, hxK, hv⟩
      rcases hkin y hy with h | ⟨h, -⟩
      · exact Or.inr h
      · exact Or.inl h
    · refine ⟨x, ?_, hv⟩
      have : x ∈ (sshA V.arena c K).litsL r := hx2
      rw [(A3 r hr.1 e).2.2] at this; exact this
  have D3 := D2.replaceW (c := c) hc KF.irr A1 A2 A3 (A4.trans hc.2) (A5.trans KF.irr) A7 A6
    (by rw [Array.length_toList]; exact h3) KF.nd (fun y hy => (KF.val y hy).1) KF.imp hnf hnv KF.taut hcw hcov
  -- the clause in the environment
  have hsz2 : (sshA V.arena c K).size c = UInt32.ofNat K.size ∨ ((sshA V.arena c K).size c).toNat = K.size := by
    right
    have := Arena.length_litsL (sshA V.arena c K) c
    rw [A6, Array.length_toList] at this; exact this.symm
  have hsz3 : ((sshA V.arena c K).size c).toNat = K.size := by
    rcases hsz2 with h | h
    · have := Arena.length_litsL (sshA V.arena c K) c
      rw [A6, Array.length_toList] at this; exact this.symm
    · exact h
  have hKl : ∀ i, i < ((sshA V.arena c K).size c).toNat → (sshA V.arena c K).lit c i ∈ K.toList := by
    intro i hi
    have hm : (sshA V.arena c K).lit c i ∈ (sshA V.arena c K).litsL c := mem_litsL_iff.mpr ⟨i, hi, rfl⟩
    rw [A6] at hm; exact hm
  refine ⟨D3, ?_, ?_, ?_, ?_, fun a b ha hb h => B2 a b (G.dbin a b ha hb h), B2 _ _ G.b1, ?_⟩
  · refine G.env.transfer rfl (fun c' ⟨l, hl, w, hw, hwb, hwr⟩ => ?_) (fun l hl w hw hwb => ?_) c
      (fun c' hc' hne => ?_) (fun _ => ⟨?_, fun i hi => ?_, ?_⟩)
    · rcases M1 l w hw with h | ⟨-, e, -⟩
      · exact ⟨l, hl, w, h, hwb, hwr⟩
      · rw [← hwr, e, hwc]; exact hEW
    · rcases M1 l w hw with h | ⟨-, e, -⟩
      · exact Or.inl h
      · rw [e, hlb] at hwb; exact absurd hwb (by decide)
    · obtain ⟨l, hl, w, hw, hwb, hwr⟩ := hc'
      have hcc : c' ∈ V.arena.chain 0 V.arena.sizeWards := by rw [← hwr]; exact hocc l hl w hw hwb
      exact ⟨(A3 c' hcc hne).2.1, ss_lit_of_litsL (A3 c' hcc hne).2.1 (A3 c' hcc hne).2.2⟩
    · rw [hsz3]; exact KF.sz
    · exact validLit_lt (KF.val _ (hKl i hi)).1
    · show ((sshA V.arena c K).litsL c).Pairwise _
      rw [A6]
      refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {a b} ha hb hne => ?_) KF.nd
      rcases hkin a ha with rfl | ⟨ha1, -, ha3, ha4, -⟩ <;> rcases hkin b hb with rfl | ⟨hb1, -, hb3, hb4, -⟩
      · exact absurd rfl hne
      · rw [ss_div_iff]; exact fun e => ss_var_of_ne hb3 hb4 e.symm
      · rw [ss_div_iff]; exact ss_var_of_ne ha3 ha4
      · exact ss_pw_mem (G.env.dist c hEW) ha1 hb1 hne
  · intro r hr x hx'
    have hr1 : r ∈ V.arena.chain 0 V.arena.sizeWards := by
      have := hr.1; unfold refsL at this; rw [A2] at this; exact this
    have hr2 : V.arena.garbage r = false := by have := hr.2; rw [hgar r hr1] at this; exact this
    show nvF Fg V.asg _ = false
    by_cases e : r = c
    · subst e
      have : x ∈ (sshA V.arena r K).litsL r := hx'
      rw [A6] at this
      exact hnv x this
    · have : x ∈ (sshA V.arena c K).litsL r := hx'
      rw [(A3 r hr1 e).2.2] at this
      rw [ss_nvF_congr _ ha]; exact G.nv r ⟨hr1, hr2⟩ x this
  · refine Stale.transfer G.stale rfl (fun _ h => h) (fun l hl w hw hwb hg => ?_)
    rcases M1 l w hw with h | ⟨e0, e, -⟩
    · have hcc := hocc l hl w h hwb
      refine Or.inl ⟨h, by rw [← hgar _ hcc]; exact hg, fun hl' => ?_⟩
      by_cases e : watchRef w = c
      · rw [e] at hl' ⊢
        rcases KF.cin l hl' with h1 | h1 | h1
        · exact Or.inr (Or.inr (Or.inr h1))
        · left; show l ∈ (sshA V.arena c K).litsL c; rw [A6]; exact h1
        · exact Or.inr (Or.inl h1)
      · left; show l ∈ (sshA V.arena c K).litsL _; rw [(A3 _ hcc e).2.2]; exact hl'
    · right; left; rw [e, hwc]; show l ∈ (sshA V.arena c K).litsL c; rw [A6, e0]; exact KF.rin
  · refine Uniq.transfer G.uniq rfl (fun _ h => h) (fun l hl hf hn => ?_)
    have hmono : ∀ L : List UInt32, (∀ w ∈ L, watchIsBinary w = false → watchRef w ∈ V.arena.chain 0 V.arena.sizeWards) →
        (L.filter (fun w => !watchIsBinary w && !(sshA V.arena c K).garbage (watchRef w))).Sublist
          (L.filter (fun w => !watchIsBinary w && !V.arena.garbage (watchRef w))) := by
      intro L hL
      refine ss_filter_mono (fun w hw h => ?_)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      exact ⟨h.1, by rw [← hgar _ (hL w hw h.1)]; exact h.2⟩
    by_cases e : l = repr ∧ already = false
    · obtain ⟨e1, hal⟩ := e
      subst l
      have hE' : E = [largeWatch c] := by
        rcases hE with ⟨-, h⟩ | ⟨h, -⟩
        · rw [hal] at h; exact absurd h (by decide)
        · exact h
      left
      unfold ss_lf
      show (List.filter _ (W'[repr.toNat]!).data.toList).Nodup
      rw [hr', hE', List.filter_append]
      have hlc : List.filter (fun w => !watchIsBinary w && !(sshA V.arena c K).garbage (watchRef w)) [largeWatch c] =
          [largeWatch c] := by
        rw [List.filter_cons_of_pos (by rw [hwc, A4, hc.2, hlb]; rfl)]; rfl
      rw [hlc, List.nodup_append]
      have hU := G.uniq repr hl hf hn
      refine ⟨(hmono _ (fun w hw hwb => hocc repr hl w hw hwb)).nodup hU, List.pairwise_singleton _ _,
        fun w hw w' hw' e => ?_⟩
      rw [List.mem_singleton] at hw'
      subst hw'; subst e
      have hw2 := (hmono _ (fun w hw hwb => hocc repr hl w hw hwb)).subset hw
      rw [List.mem_filter] at hw2
      rcases G.stale repr hl _ hw2.1 hlb (by rw [hwc]; exact hc.2) with h | h | h
      · rw [hwc] at h; rw [KF.al.mpr h] at hal; exact absurd hal (by decide)
      · exact hf h
      · exact hn h
    · right
      unfold ss_lf
      have hL : (W'[l.toNat]!).data.toList = (V.watchesOf l).data.toList := by
        by_cases e2 : l = repr
        · subst e2
          rcases hE with ⟨rfl, -⟩ | ⟨-, h⟩
          · rw [hr', List.append_nil]
          · exact absurd ⟨rfl, h⟩ e
        · exact hx l e2
      show (List.filter _ (W'[l.toNat]!).data.toList).Sublist _
      rw [hL]
      exact hmono _ (fun w hw hwb => hocc l hl w hw hwb)
  · show (sshA V.arena c K).chain 0 (sshA V.arena c K).sizeWards = s.refsL
    rw [A2]; exact G.refs

end Shrink

section ShrinkCase
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

theorem SubKF.ws {t : Solver} {c : Ref} {K : Array Lit} {already : Bool} (KF : SubKF Φ t lit repr c K already)
    (W : Array WVec) : SubKF Φ { t with watches := W } lit repr c K already :=
  ⟨KF.live, KF.irr, KF.hK, KF.al, KF.lin, KF.rin, KF.kin, KF.cin, KF.nd, KF.taut, KF.imp, KF.val, KF.sz⟩

/-- A clause with at least three new literals: shrunken in place and watched by `repr`. -/
theorem ss_case_shrink (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) (hp : p < (s.watchesOf lit).size)
    (hb : watchIsBinary (s.watchesOf lit)[p] = false) {K : Array Lit} {already : Bool}
    (KF : SubKF Φ t lit repr (watchRef (s.watchesOf lit)[p]) K already) (h3 : 3 ≤ K.size) :
    SubLI Φ S N s lit repr (p + 1) (out.push (s.watchesOf lit)[p])
      (if (!already) = true then dl.push (s.watchesOf lit)[p] else dl)
      ((t.markAddedLiterals K).substShrink (watchRef (s.watchesOf lit)[p]) K) := by
  have hmem := H.hmem C hp
  have G := H.g
  have hrem := H.rem
  have hnd := H.nd
  have hdocc : ∀ w, w ∈ (s.watchesOf lit).data.toList.drop p → watchIsBinary w = false → watchRef w ∈ t.refsL :=
    fun w hw hwb => (H.docc C hw hwb).1
  obtain ⟨E, hE, hdlE⟩ : ∃ E : List UInt32, ((E = [] ∧ already = true) ∨
      (E = [largeWatch (watchRef (s.watchesOf lit)[p])] ∧ already = false)) ∧
      (if (!already) = true then dl.push (s.watchesOf lit)[p] else dl).toList = dl.toList ++ E := by
    cases already
    · refine ⟨[largeWatch (watchRef (s.watchesOf lit)[p])], Or.inr ⟨rfl, rfl⟩, ?_⟩
      rw [← ss_large_eq hb]; simp
    · exact ⟨[], Or.inl ⟨rfl, rfl⟩, by simp⟩
  generalize (if (!already) = true then dl.push (s.watchesOf lit)[p] else dl) = dl' at hdlE ⊢
  obtain ⟨A, W, F, St, rfl, hWs, hWl, hWr, hWn, hFa, hFx⟩ := H.sh
  have hirr := KF.irr
  rw [ss_mal_shape]
  obtain ⟨mf1, mf2, -⟩ := markAddedLiterals_flags (mkS s A W F St) K
  generalize ((mkS s A W F St).markAddedLiterals K).flags = F1 at mf1 mf2 ⊢
  generalize ((mkS s A W F St).markAddedLiterals K).stats = St1
  rw [substShrink_eq (mkS s A W F1 St1) _ _ hirr]
  have hdc := ss_drop_cons _ hp
  generalize (s.watchesOf lit)[p] = head at hb hmem hdc KF hE hirr ⊢
  generalize hcd : watchRef head = c at KF hE hirr ⊢
  have hlay : A.Layout := G.di.lay
  have hlive := KF.live
  obtain ⟨-, -, hcval⟩ := G.di.live c hlive
  have hvalid : ∀ k, k < (A.size c).toNat → A.lit c k ≠ INVALID_LIT := by
    intro k hk e
    have h1 : (A.lit c k).toNat < 2 * s.vars.toNat := validLit_lt (hcval (A.lit c k) (mem_litsL_iff.mpr ⟨k, hk, rfl⟩))
    rw [e] at h1
    have h2 : s.vars.toNat < 2 ^ 30 := C.env.vars
    have h3 : INVALID_LIT.toNat = 4294967295 := rfl
    omega
  obtain ⟨-, -, A3, A4, -, -, -⟩ := sshA_spec hlay hlive.1 KF.sz hvalid
  have hgar : ∀ x ∈ A.chain 0 A.sizeWards, (sshA A c K).garbage x = A.garbage x := by
    intro x hx
    by_cases e : x = c
    · rw [e]; exact A4
    · exact garbage_of_word0 (A3 x hx e).1
  have hl2 : A.garbage c = false := hlive.2
  show SubLI Φ S N s lit repr (p + 1) (out.push head) dl' (mkS s (sshA A c K) W F1 St1)
  refine ⟨⟨sshA A c K, W, F1, St1, rfl, hWs, hWl, hWr, hWn, mf1.trans hFa, mf2.trans hFx⟩, hp, ?_,
    fun q hq hpq hb' hg' => ?_, ?_⟩
  · have hlk : (out.push head).toList ++ (s.watchesOf lit).data.toList.drop (p + 1) =
        out.toList ++ (s.watchesOf lit).data.toList.drop p := by
      rw [hdc, Array.toList_push, List.append_assoc, List.singleton_append]
    rw [hlk]
    have hV := ss_vwo (A := A) (F := F) (St := St) C hWs hWr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl
    have hV' := ss_vwo (A := sshA A c K) (F := F1) (St := St1) C hWs hWr
      (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl'
    have hsz : (VSt (mkS s (sshA A c K) W F1 St1) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p)
        dl').watches.size =
        (VSt (mkS s A W F St) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl).watches.size := by
      rw [VS_size, VS_size]; rfl
    have hEW : EnvWatched (VSt (mkS s A W F St) lit repr (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl) c :=
      ⟨lit, C.ll, head, hmem, hb, hcd⟩
    refine ss_vg_shrink C G _ hsz (KF.ws (VSt (mkS s A W F St) lit repr
      (out.toList ++ (s.watchesOf lit).data.toList.drop p) dl).watches) h3 C.ur.2 hE ?_ ?_ hEW F1 St1 mf1 mf2
    · have e := hV' repr; rw [ite_eq_right (Ne.symm C.ne), ite_eq_left rfl, hdlE] at e
      rw [hV, ite_eq_right (Ne.symm C.ne), ite_eq_left rfl, List.append_assoc]; exact e
    · intro x hx
      refine (hV' x).trans (Eq.trans ?_ (hV x).symm)
      by_cases e1 : x = lit
      · rw [ite_eq_left e1, ite_eq_left e1]
      · rw [ite_eq_right e1, ite_eq_right e1, ite_eq_right hx, ite_eq_right hx]
  · have hw : watchRef (s.watchesOf lit)[q] ∈ A.chain 0 A.sizeWards :=
      hdocc _ (ss_mem_drop _ (q - p) p q (by omega) hq) hb'
    by_cases e : watchRef (s.watchesOf lit)[q] = c
    · exfalso
      have heq : (s.watchesOf lit)[q] = head := ss_large_inj hb' hb (e.trans hcd.symm)
      rw [hdc, List.filter_cons_of_pos (by simp [hb, hcd, hlive.2])] at hnd
      have hin : (s.watchesOf lit)[q] ∈ ((s.watchesOf lit).data.toList.drop (p + 1)).filter
          (fun w => !watchIsBinary w && !A.garbage (watchRef w)) :=
        List.mem_filter.mpr ⟨ss_mem_drop _ (q - (p + 1)) (p + 1) q (by omega) hq, by simp [hb', e, hl2]⟩
      rw [heq] at hin
      exact (List.nodup_cons.mp hnd).1 hin
    · have hg2 : A.garbage (watchRef (s.watchesOf lit)[q]) = false := by rw [← hgar _ hw]; exact hg'
      have h := hrem q hq (by omega) hb' hg2
      rw [clauseL_eq_litsL] at h ⊢
      show lit ∈ (sshA A c K).litsL _
      rw [(A3 _ hw e).2.2]; exact h
  · rw [hdc] at hnd
    refine ((ss_filter_mono fun w hw h => ?_).trans ((List.sublist_cons_self _ _).filter _)).nodup hnd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    have hw2 := hdocc w (by rw [hdc]; exact List.mem_cons_of_mem _ hw) h.1
    refine ⟨h.1, ?_⟩
    show A.garbage (watchRef w) = false
    rw [← hgar _ hw2]; exact h.2

end ShrinkCase

section Step
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

/-- One watch of the loop. -/
theorem sub_step (C : SubSC Φ S N s lit repr) {p : Nat} {out dl : Array UInt32} {t : Solver}
    (H : SubLI Φ S N s lit repr p out dl t) (hp : p < (s.watchesOf lit).size) :
    SubSR Φ S N s lit repr p out (s.watchesOf lit)[p] (substWatch t lit repr (s.watchesOf lit)[p] dl) := by
  unfold substWatch
  split
  · rename_i hb
    dsimp only
    split
    · exact H.keep hp (Or.inl hb)
    · rename_i h1
      split
      · exact H.fin C rfl
      · rename_i h2
        split
        · exact H.keep hp (Or.inl hb)
        · split
          · rename_i h4
            exact ss_case_bunit C H hp hb (by simpa using h4)
          · rename_i h4
            exact ss_case_brepl C H hp hb (by simpa using h1) (by simpa using h2) (by simpa using h4)
  · rename_i hb
    dsimp only
    split
    · rename_i hg; exact H.keep hp (Or.inr hg)
    · rename_i hg
      have hb' : watchIsBinary (s.watchesOf lit)[p] = false := by simpa using hb
      have hg' : t.arena.garbage (watchRef (s.watchesOf lit)[p]) = false := by simpa using hg
      split
      · rename_i hK; exact ss_case_none C H hp hb' hg' hK
      · rename_i K already hK
        have KF := ss_kfacts C H hp hb' hg' hK
        split
        · rename_i h0
          refine absurd KF.rin ?_
          rw [List.eq_nil_of_length_eq_zero (l := K.toList) (by rw [Array.length_toList]; simpa using h0)]
          exact List.not_mem_nil
        · split
          · rename_i h1; exact ss_case_unit C H KF (by simpa using h1)
          · rename_i h0 h1
            have hc : (!t.arena.redundant (watchRef (s.watchesOf lit)[p])) = true := by rw [KF.irr]; rfl
            rw [ite_eq_left hc]
            split
            · rename_i h2
              exact ss_case_two C H hp hb' KF (by simpa using h2) rfl _
            · rename_i h2
              simp only [beq_iff_eq] at h0 h1 h2
              exact ss_case_shrink C H hp hb' KF (by omega)

end Step

/-! ### The result -/

section Final
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {N : Lit → Prop} {s : Solver} {lit repr : Lit}

theorem ss_fin_self (D : DI Φ S s.propagate true s false) (hE : EnvOK s) (hnv : NV s) (hm : ∀ j, s.marks.get! j = 0)
    (hst : Stale s N) (hu : Uniq s N) (hb1 : DBin s lit (NOT repr)) : SubFin Φ S N s lit repr s :=
  ⟨D.incons, ⟨D, hE, hnv, hm, hst.mono (fun _ h => Or.inl h), hu.mono (fun _ h => Or.inl h), rfl,
    ⟨[], (List.append_nil _).symm⟩, fun _ hx => Or.inl hx, fun _ hx => hx, fun _ _ => rfl, rfl⟩,
    fun _ _ _ _ h => h, hb1, rfl, rfl, rfl⟩

theorem ss_fin_concl {V : Solver} (H : SubFin Φ S N s lit repr V) :
    V.inconsistent = false ∧
    (DI Φ S V.propagate true V false ∧ EnvOK V ∧ NV V ∧ (∀ j, V.marks.get! j = 0) ∧
      Stale V (fun l => N l ∨ l = lit) ∧ Uniq V (fun l => N l ∨ l = lit) ∧
      (∀ a b, a ≠ lit → b ≠ lit → DBin s a b → DBin V a b) ∧ DBin V lit (NOT repr)) ∧
    V.propagate = s.propagate ∧ (∃ L, V.trailL = s.trailL ++ L) ∧
    NSame s.flags s.asg V.flags V.asg s.vars.toNat ∧ V.vars = s.vars ∧ V.outOfResources = s.outOfResources ∧
    V.kitten = s.kitten ∧ (∀ x, V.IsTrue x → s.IsTrue x ∨ x ∈ V.trailL) ∧ (∀ x, s.IsTrue x → V.IsTrue x) ∧
    V.refsL = s.refsL :=
  ⟨H.incons, ⟨H.ri.di, H.ri.env, H.ri.nv, H.ri.marks, H.ri.stale, H.ri.uniq, H.dbin, H.b1⟩, H.ri.prop, H.ri.trail,
    H.ri.nsame, H.ri.vars, H.oor, H.kit, H.ri.tnew, H.ri.tmono, H.refs⟩

end Final

/-- `substitute_connected_clauses (sweeper, lit, repr)` on a dense state at the root, with both
  literals unassigned, `lit` and `repr` representatives (`¬ N lit`, `¬ N repr`), and the binary
  clauses `lit ∨ ¬repr` and `¬lit ∨ repr` in the watch lists. -/
theorem substituteConnectedClauses_spec {S : Solver → Prop} {s : Solver} {N : Lit → Prop} (lit repr : Lit)
    (D : DI Φ S s.propagate true s false) (hE : EnvOK s) (hnv : NV s) (hm : ∀ j, s.marks.get! j = 0)
    (hst : Stale s N) (hu : Uniq s N) (hN : ¬ N lit) (hNr : ¬ N repr) (hv : lit.toNat / 2 ≠ repr.toNat / 2)
    (hb1 : DBin s lit (NOT repr)) (hb2 : DBin s (NOT lit) repr) :
    (substituteConnectedClauses s lit repr).inconsistent = false ∧
    (DI Φ S (substituteConnectedClauses s lit repr).propagate true (substituteConnectedClauses s lit repr) false ∧
      EnvOK (substituteConnectedClauses s lit repr) ∧ NV (substituteConnectedClauses s lit repr) ∧
      (∀ j, (substituteConnectedClauses s lit repr).marks.get! j = 0) ∧
      Stale (substituteConnectedClauses s lit repr) (fun l => N l ∨ l = lit) ∧
      Uniq (substituteConnectedClauses s lit repr) (fun l => N l ∨ l = lit) ∧
      (∀ a b, a ≠ lit → b ≠ lit → DBin s a b → DBin (substituteConnectedClauses s lit repr) a b) ∧
      DBin (substituteConnectedClauses s lit repr) lit (NOT repr)) ∧
    (substituteConnectedClauses s lit repr).propagate = s.propagate ∧
    (∃ L, (substituteConnectedClauses s lit repr).trailL = s.trailL ++ L) ∧
    NSame s.flags s.asg (substituteConnectedClauses s lit repr).flags (substituteConnectedClauses s lit repr).asg
      s.vars.toNat ∧
    (substituteConnectedClauses s lit repr).vars = s.vars ∧
    (substituteConnectedClauses s lit repr).outOfResources = s.outOfResources ∧
    (substituteConnectedClauses s lit repr).kitten = s.kitten ∧
    (∀ x, (substituteConnectedClauses s lit repr).IsTrue x → s.IsTrue x ∨
      x ∈ (substituteConnectedClauses s lit repr).trailL) ∧
    (∀ x, s.IsTrue x → (substituteConnectedClauses s lit repr).IsTrue x) ∧
    (substituteConnectedClauses s lit repr).refsL = s.refsL := by
  apply ss_fin_concl
  by_cases hz : s.value lit = 0 ∧ s.value repr = 0
  · obtain ⟨hzl, hzr⟩ := hz
    have C : SubSC Φ S N s lit repr := ⟨D, hE, hnv, hm, hst, hu, hN, hNr, hv, hb1, hb2, hzl, hzr⟩
    have e : substituteConnectedClauses s lit repr =
        VSt (substLoop lit repr (s.watchesOf lit) 0 #[] #[] s).1 lit repr
          (substLoop lit repr (s.watchesOf lit) 0 #[] #[] s).2.1.toList
          (substLoop lit repr (s.watchesOf lit) 0 #[] #[] s).2.2 := by
      unfold substituteConnectedClauses
      simp only [D.incons, hzl, hzr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      generalize substLoop lit repr (s.watchesOf lit) 0 #[] #[] s = R
      obtain ⟨s1, out, dl⟩ := R
      exact ss_final s1 lit repr out dl
    rw [e]
    exact ss_loop_spec C (fun p out dl t H hp => sub_step C H hp) 0 #[] #[] s (SubLI.init C) _ rfl
  · have e : substituteConnectedClauses s lit repr = s := by
      unfold substituteConnectedClauses
      by_cases h1 : s.value lit = 0
      · have h2 : ¬ s.value repr = 0 := fun h2 => hz ⟨h1, h2⟩
        simp [D.incons, h1, h2]
      · simp [D.incons, h1]
    rw [e]
    exact ss_fin_self D hE hnv hm hst hu hb1

end Solver
end LeanKissat
