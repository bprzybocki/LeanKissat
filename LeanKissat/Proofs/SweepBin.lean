import LeanKissat.Proofs.SweepInv
import LeanKissat.Proofs.ElimAdd

/-!
# Adding binary clauses during sweeping

`DI.addBinP`: a new binary clause keeps the invariant of dense mode when its literals are not
propagated false (`PropFalseAt` at the propagation position): a literal made false by a unit that
is still to be propagated is allowed. This is `DI.addBin` with the weaker hypothesis; sweeping adds
the binary clauses of an equivalence after the units of the cores are assigned.
-/

namespace LeanKissat
namespace Solver

section AddP
variable {Φ : (Nat → Bool) → Prop}

/-- A propagated-false literal of the shadow of a state with other watches is propagated false in
  the state. -/
theorem pfa_dsh {t T : Solver} (hshape : T = { t with watches := T.watches }) {a : Lit} {k : Nat}
    (f : (dsh T).PropFalseAt (dsh T).propagate a k) : t.PropFalseAt t.propagate a k := by
  rw [hshape] at f; exact f

/-- Watching a new binary clause `(a ∨ b)` whose literals are not propagated false keeps the
  invariant of dense mode. -/
theorem DI.watchBinP {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P conn t sb)
    {a b : Lit}
    (hva : t.ValidLit a) (hvb : t.ValidLit b) (hab : a ≠ b) (hnt : b ≠ NOT a) (himp : Implied Φ [a, b])
    (hfa : ∀ k, ¬ t.PropFalseAt t.propagate a k) (hfb : ∀ k, ¬ t.PropFalseAt t.propagate b k)
    (hna : nvF t.flags t.asg (IDX a).toNat = false) (hnb : nvF t.flags t.asg (IDX b).toNat = false) :
    DI Φ S P conn (t.watchBinary a b) sb ∧ (t.watchBinary a b) = { t with watches := (t.watchBinary a b).watches } ∧
    (∀ x y, DBin (t.watchBinary a b) x y ↔ DBin t x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
    (∀ l, l ≠ a → l ≠ b → (t.watchBinary a b).watchesOf l = t.watchesOf l) := by
  have hWs := h.watchesSize
  have hv30 : t.vars.toNat < 2 ^ 30 := h.shd.inv.ws.varsBound
  have ha31 : a.toNat < 2 ^ 31 := by have := validLit_lt hva; omega
  have hb31 : b.toNat < 2 ^ 31 := by have := validLit_lt hvb; omega
  have hal : a.toNat < t.watches.size := by have := validLit_lt hva; omega
  have hbl : b.toNat < t.watches.size := by have := validLit_lt hvb; omega
  have hL := watchBinary_lists hal hbl hab
  have hshape : t.watchBinary a b = { t with watches := (t.watchBinary a b).watches } := rfl
  generalize hT : t.watchBinary a b = T at hL hshape
  have hother : ∀ l, l ≠ a → l ≠ b → T.watchesOf l = t.watchesOf l := by
    intro l e1 e2
    have := hL l; simp only [e1, e2, ite_false, List.append_nil] at this
    have hs : T.watchesOf l = ⟨(T.watchesOf l).data⟩ := rfl
    rw [hs, show (T.watchesOf l).data = (t.watchesOf l).data from Array.ext' this]
  have hDB : ∀ x y, DBin T x y ↔ DBin t x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y
    unfold DBin
    rw [hL]
    simp only [List.mem_append]
    constructor
    · rintro ⟨w, (hw | hw) | hw, hb, he⟩
      · exact Or.inl ⟨w, hw, hb, he⟩
      · split at hw
        · rename_i e; simp at hw; subst hw; rw [watchLit_binary b hb31] at he; exact Or.inr (Or.inl ⟨e, he.symm⟩)
        · simp at hw
      · split at hw
        · rename_i e; simp at hw; subst hw; rw [watchLit_binary a ha31] at he; exact Or.inr (Or.inr ⟨e, he.symm⟩)
        · simp at hw
    · rintro (⟨w, hw, hb, he⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨w, Or.inl (Or.inl hw), hb, he⟩
      · exact ⟨binaryWatch y, Or.inl (Or.inr (by simp)), binary_is_binary y hb31, watchLit_binary y hb31⟩
      · exact ⟨binaryWatch y, Or.inr (by simp), binary_is_binary y ha31, watchLit_binary y ha31⟩
  have hsub : ∀ l w, watchIsBinary w = false → (w ∈ (T.watchesOf l).data.toList ↔ w ∈ (t.watchesOf l).data.toList) := by
    intro l w hw
    rw [hL]; simp only [List.mem_append]
    constructor
    · rintro ((h1 | h1) | h1)
      · exact h1
      · split at h1
        · simp at h1; subst h1; rw [binary_is_binary b hb31] at hw; simp at hw
        · simp at h1
      · split at h1
        · simp at h1; subst h1; rw [binary_is_binary a ha31] at hw; simp at hw
        · simp at h1
    · intro h1; exact Or.inl (Or.inl h1)
  have hcnt : ∀ x y : Lit, bcnt (T.watchesOf x).data.toList y =
      bcnt (t.watchesOf x).data.toList y + (if x = a ∧ y = b then 1 else 0) + (if x = b ∧ y = a then 1 else 0) := by
    intro x y
    rw [hL, bcnt_append, bcnt_append]
    congr 1
    · congr 1
      by_cases e : x = a
      · rw [ite_eq_left e, bcnt_bw hb31]; by_cases e' : b = y <;> simp [e, e', eq_comm]
      · simp [e, bcnt]
    · by_cases e : x = b
      · rw [ite_eq_left e, bcnt_bw ha31]; by_cases e' : a = y <;> simp [e, e', eq_comm]
      · simp [e, bcnt]
  have hsym : ∀ x y : Lit, bcnt (T.watchesOf x).data.toList y = bcnt (T.watchesOf y).data.toList x := by
    intro x y
    rw [hcnt, hcnt, h.bcnt_symm x y]
    by_cases e1 : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := e1; simp [hab, Ne.symm hab]
    · by_cases e2 : x = b ∧ y = a
      · obtain ⟨rfl, rfl⟩ := e2; simp [hab, Ne.symm hab]
      · have e1' : ¬ (y = b ∧ x = a) := fun h' => e1 ⟨h'.2, h'.1⟩
        have e2' : ¬ (y = a ∧ x = b) := fun h' => e2 ⟨h'.2, h'.1⟩
        simp only [e1, e2, e1', e2', ite_false]
  have eTa : T.arena = t.arena := by rw [hshape]
  have eTasg : T.asg = t.asg := by rw [hshape]
  have eTv : T.vars = t.vars := by rw [hshape]
  have eTf : T.flags = t.flags := by rw [hshape]
  -- the shadow
  have hshd : SearchInv Φ (dsh T) := by
    have hdT : ∀ x y, (dsh T).BinWatched x y ↔ (dsh t).BinWatched x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      intro x y; rw [dsh_bin, dsh_bin, hDB]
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
        rcases (hdT x y).mp hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hY.x.btaut x y h1
        · exact hnt
        · intro e; apply hnt; rw [e, NOT_NOT])
    · intro x y hxy
      rcases (hdT x y).mp hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨k1, k2, k3, k4⟩ := hY.inv.ws.bin x y h1
        exact ⟨(hdT y x).mpr (Or.inl k1), hVT _ k2, hVT _ k3, k4⟩
      · exact ⟨(hdT _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), hVT _ hva, hVT _ hvb, hab⟩
      · exact ⟨(hdT _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hVT _ hvb, hVT _ hva, Ne.symm hab⟩
    · show (t.watches.map binOnly).size ≤ (T.watches.map binOnly).size
      have : T.watches.size = t.watches.size := by
        rw [← hT]; unfold watchBinary watchOther; rw [modifyWatches_size, modifyWatches_size]
      exact Nat.le_of_eq (by rw [Array.size_map, Array.size_map, this])
    · intro x y
      rw [dsh_entries, dsh_entries, count_bin_map, count_bin_map]
      exact hsym x y
    · intro x y hxy
      rcases (hdT x y).mp hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hY.inv.db [x, y] (Or.inr ⟨x, y, h1, rfl⟩)
      · exact himp
      · exact himp.perm (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
    · intro x y hxy
      show nvF T.flags T.asg _ = false ∧ nvF T.flags T.asg _ = false
      rw [eTf, eTasg]
      rcases (hdT x y).mp hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hd := hY.act.db [x, y] (Or.inr ⟨x, y, h1, rfl⟩)
        obtain ⟨-, k2, k3, -⟩ := hY.inv.ws.bin x y h1
        exact ⟨hd x (by simp) k2, hd y (by simp) k3⟩
      · exact ⟨hna, hnb⟩
      · exact ⟨hnb, hna⟩
    · intro x y hxy
      rcases (hdT x y).mp hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hIT _ (hY.invS [x, y] (Or.inr ⟨x, y, h1, rfl⟩))
      · refine ⟨fun x' y' rest he k f => ?_, fun _ _ _ _ he => by simp at he⟩
        simp only [List.cons.injEq] at he; obtain ⟨-, e2, -⟩ := he; rw [← e2] at f
        exact absurd (pfa_dsh hshape f) (hfb k)
      · refine ⟨fun x' y' rest he k f => ?_, fun _ _ _ _ he => by simp at he⟩
        simp only [List.cons.injEq] at he; obtain ⟨-, e2, -⟩ := he; rw [← e2] at f
        exact absurd (pfa_dsh hshape f) (hfa k)
    · intro l hl
      have e1 : l ≠ a := by intro e; rw [e] at hl; have := validLit_lt hva; rw [show (dsh T).vars = t.vars from eTv] at hl; omega
      have e2 : l ≠ b := by intro e; rw [e] at hl; have := validLit_lt hvb; rw [show (dsh T).vars = t.vars from eTv] at hl; omega
      rw [dsh_entries, hother l e1 e2, ← dsh_entries]
      exact hY.inv.ws.high l (by rw [show (dsh T).vars = t.vars from eTv] at hl; exact hl)
  refine ⟨?_, hshape, hDB, hother⟩
  rw [hshape]
  refine ⟨by rw [← hshape]; exact hshd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, fun l hl w hw hb => ?_,
    fun l hl => ?_, h.live, h.db, h.act, h.ract, fun hc r hr hred x hx => ?_, h.good, h.red, ?_, h.li, h.fr, h.taut,
    fun x y hxy => ?_, h.rclr⟩
  · have hw' : w ∈ (T.watchesOf l).data.toList := hw
    exact h.occ l hl w ((hsub l w hb).mp hw') hb
  · have hl' : 2 * t.vars.toNat ≤ l.toNat := hl
    have e1 : l ≠ a := by intro e; rw [e] at hl'; have := validLit_lt hva; omega
    have e2 : l ≠ b := by intro e; rw [e] at hl'; have := validLit_lt hvb; omega
    show (T.watchesOf l).data.toList = []
    rw [hother l e1 e2]; exact h.hiw l hl'
  · show largeWatch r ∈ (T.watchesOf x).data.toList
    exact (hsub x _ (largeWatch_not_binary r)).mpr (h.conn hc r hr hred x hx)
  · refine h.cov.trans (TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => hτ.irr d ?_, fun y hy => hτ.roots y hy⟩) rfl rfl rfl)
    rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · exact Or.inl ⟨r, hr, hred, rfl⟩
    · refine Or.inr ⟨x, y, ?_, rfl⟩
      rw [bv_bin] at hxy ⊢
      exact (hDB x y).mpr (Or.inl hxy)
  · have hxy' : DBin T x y := hxy
    rcases (hDB x y).mp hxy' with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.btaut x y h1
    · exact hnt
    · intro e; apply hnt; rw [e, NOT_NOT]

theorem DI.addBinP {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P conn t sb)
    {a b : Lit}
    (hva : t.ValidLit a) (hvb : t.ValidLit b) (hab : a ≠ b) (hnt : b ≠ NOT a) (himp : Implied Φ [a, b])
    (hfa : ∀ k, ¬ t.PropFalseAt t.propagate a k) (hfb : ∀ k, ¬ t.PropFalseAt t.propagate b k)
    (hna : nvF t.flags t.asg (IDX a).toNat = false) (hnb : nvF t.flags t.asg (IDX b).toNat = false) :
    DI Φ S P conn (t.newBinaryClauseAux false true a b) sb ∧
    (∃ W F St, t.newBinaryClauseAux false true a b = { t with watches := W, flags := F, stats := St }) ∧
    (∀ x y, DBin (t.newBinaryClauseAux false true a b) x y ↔ DBin t x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
    (∀ l, l ≠ a → l ≠ b → (t.newBinaryClauseAux false true a b).watchesOf l = t.watchesOf l) := by
  obtain ⟨D1, hs1, hB, hO⟩ := h.watchBinP hva hvb hab hnt himp hfa hfb hna hnb
  have e : t.newBinaryClauseAux false true a b = { t.watchBinary a b with
      flags := (t.newBinaryClauseAux false true a b).flags, stats := (t.newBinaryClauseAux false true a b).stats } := by
    unfold newBinaryClauseAux; rfl
  have fa : actF (t.newBinaryClauseAux false true a b).flags = actF (t.watchBinary a b).flags := by
    rw [actF_newBinaryClauseAux]; rfl
  have fx : fxS (t.newBinaryClauseAux false true a b).flags = fxS (t.watchBinary a b).flags := by
    rw [fxS_newBinaryClauseAux]; rfl
  generalize t.newBinaryClauseAux false true a b = N at e fa fx ⊢
  generalize hwb : t.watchBinary a b = B at D1 hs1 hB hO e fa fx
  have D2 := D1.flagsStats N.flags N.stats fa fx
  rw [← e] at D2
  refine ⟨D2, ⟨B.watches, N.flags, N.stats, ?_⟩, fun x y => ?_, fun l h1 h2 => ?_⟩
  · rw [e]; conv => lhs; rw [hs1]
  · have : DBin N x y ↔ DBin B x y := by rw [e]; exact Iff.rfl
    rw [this, hB]
  · rw [e]; exact hO l h1 h2

end AddP

end Solver
end LeanKissat
