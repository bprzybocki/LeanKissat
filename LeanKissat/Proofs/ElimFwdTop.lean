import LeanKissat.Proofs.ElimFwdDup

/-!
# Forward subsumption during elimination (`kissat_forward_subsume_during_elimination`)
-/

namespace LeanKissat
namespace Solver

section Top
variable {Φ : (Nat → Bool) → Prop}

/-- Other flags with the same `active`, `fixed` and `eliminated` bits. -/
def FO (t' t : Solver) : Prop := ∃ F, t' = { t with flags := F } ∧ actF F = actF t.flags ∧ fxS F = fxS t.flags

theorem FO.refl (t : Solver) : FO t t := ⟨t.flags, rfl, rfl, rfl⟩

theorem FO.trans {a b c : Solver} (h1 : FO a b) (h2 : FO b c) : FO a c := by
  obtain ⟨F, rfl, e1, e2⟩ := h1
  obtain ⟨F', rfl, e1', e2'⟩ := h2
  exact ⟨F, rfl, e1.trans e1', e2.trans e2'⟩

theorem setVarFlag_subsume_fo (t : Solver) (idx : UInt32) (on : Bool) :
    FO (t.setVarFlag idx VarFlags.subsume on) t := by
  refine ⟨_, rfl, ?_, ?_⟩
  · cases on
    · exact actF_set_and _ _ _ (by decide)
    · exact actF_set_or _ _ _ (by decide)
  · cases on
    · exact fxS_set_and _ _ _ (by decide)
    · exact fxS_set_or _ _ _ (by decide)

theorem DI.fo {S : Solver → Prop} {P : Nat} {conn : Bool} {t t' : Solver} (h : DI Φ S P conn t) (hf : FO t' t) :
    DI Φ S P conn t' := by
  obtain ⟨F, rfl, e1, e2⟩ := hf
  exact h.flagsStats F t.stats e1 e2

theorem FO.fields {t t' : Solver} (hf : FO t' t) : FKey t' = FKey t ∧ t'.watches = t.watches ∧
    t'.inconsistent = t.inconsistent ∧ t'.arena = t.arena := by
  obtain ⟨F, rfl, -⟩ := hf; exact ⟨rfl, rfl, rfl, rfl⟩

theorem foldl_fo {α : Type} (f : Solver → α → Solver) (hf : ∀ t a, FO (f t a) t) :
    ∀ (L : List α) (t : Solver), FO (L.foldl f t) t := by
  intro L
  induction L with
  | nil => intro t; exact FO.refl t
  | cons a L ih => intro t; exact (ih (f t a)).trans (hf t a)

theorem reactivate_fo (q : Solver × Nat) (lit : Lit) : FO (reactivateSubsume q lit).1 q.1 := by
  obtain ⟨t, n⟩ := q
  unfold reactivateSubsume
  dsimp only
  split
  · exact FO.refl t
  · exact setVarFlag_subsume_fo t _ true

theorem foldl_react_fo : ∀ (L : List Lit) (q : Solver × Nat), FO (L.foldl reactivateSubsume q).1 q.1 := by
  intro L
  induction L with
  | nil => intro q; exact FO.refl q.1
  | cons a L ih => intro q; exact (ih (reactivateSubsume q a)).trans (reactivate_fo q a)

theorem foldr_react_fo : ∀ (L : List Lit) (q : Solver × Nat), FO (L.foldr (fun l q => reactivateSubsume q l) q).1 q.1 := by
  intro L
  induction L with
  | nil => intro q; exact FO.refl q.1
  | cons a L ih => intro q; exact (reactivate_fo _ a).trans (ih q)

theorem DI.overflowed {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) (b : Bool) :
    DI Φ S P conn { t with overflowed := b } := by
  have hf : SFr ({ dsh t with overflowed := b } : Solver) (dsh t) := by sf_rfl
  refine ⟨hf.searchInv h.shd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db, h.act,
    h.ract, h.conn, h.good, h.red, h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.li, h.fr, h.taut, h.btaut⟩

theorem foldl_fo_pair {α : Type} (g : Solver × Nat → α → Solver × Nat) (hg : ∀ q a, FO (g q a).1 q.1) :
    ∀ (L : List α) (q : Solver × Nat), FO (L.foldl g q).1 q.1 := by
  intro L
  induction L with
  | nil => intro q; exact FO.refl q.1
  | cons a L ih => intro q; exact (ih (g q a)).trans (hg q a)

/-- The outcome of forward subsumption. -/
structure FwdOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (s0 t : Solver) : Prop where
  unsat : t.inconsistent = true → ¬ ∃ β, Φ β
  di : t.inconsistent = false → DI Φ S P false t
  key : t.inconsistent = false → FKey t = FKey s0

theorem FwdOut.of_fo {S : Solver → Prop} {P : Nat} {s0 t t' : Solver} (h : FwdOut Φ S P s0 t) (hf : FO t' t) :
    FwdOut Φ S P s0 t' := by
  obtain ⟨k, -, hi, -⟩ := hf.fields
  exact ⟨fun e => h.unsat (by rw [← hi]; exact e), fun e => (h.di (by rw [← hi]; exact e)).fo hf,
    fun e => k.trans (h.key (by rw [← hi]; exact e))⟩

theorem forwardSubsumeAll_spec {S : Solver → Prop} {P : Nat} {s0 : Solver} (D0 : DI Φ S P false s0)
    (hB : AllBinW s0) (hm0 : ∀ j, s0.marks.get! j = 0) (hocc : s0.options.subsumeocclim < MAX_SIZE_T) :
    FwdOut Φ S P s0 s0.forwardSubsumeAllClauses.2 := by
  have hnw0 : ∀ r, ¬ Watched s0 r := fun r ⟨l, w, hw, hb, _⟩ => by rw [hB l w hw] at hb; simp at hb
  have CL := candLoop_spec (S := S) (P := P) s0.lastIrredundant s0.options.subsumeclslim
    (s0.arena.clauseRefsFrom 0).toList s0 #[] [] (by rw [Arena.clauseRefsFrom_eq]; simp; rfl) D0 hnw0 (by simp)
    (fun r hr => by simp at hr)
  have hfc : s0.findForwardCandidates = candLoop s0.lastIrredundant s0.options.subsumeclslim
    (s0.arena.clauseRefsFrom 0).toList s0 #[] := rfl
  unfold forwardSubsumeAllClauses
  rw [hfc]
  generalize candLoop s0.lastIrredundant s0.options.subsumeclslim (s0.arena.clauseRefsFrom 0).toList s0 #[] = R at CL ⊢
  obtain ⟨s1, cands⟩ := R
  obtain ⟨D1, nw1, k1, nd1, lv1⟩ := CL
  dsimp only at D1 nw1 k1 nd1 lv1 ⊢
  have hopt : s1.options = s0.options := by
    have := k1; simp only [FKey, Prod.mk.injEq] at this; exact this.2.2.2.1
  have hm1 : ∀ j, s1.marks.get! j = 0 := by
    have := k1; simp only [FKey, Prod.mk.injEq] at this; rw [this.2.2.2.2.1]; exact hm0
  generalize hcs : Radix.radixSortArray32 (fun c => s1.arena.size c) cands = cs
  have hndc : cs.toList.Nodup := by rw [← hcs]; exact Radix.radixSortArray32_nodup _ _ nd1
  have hmemc : ∀ r ∈ cs.toList, r ∈ cands.toList := fun r hr => by
    rw [← hcs] at hr; exact (Radix.radixSortArray32_perm _ cands).subset hr
  generalize s1.effortLimit s1.stats.forward_steps s1.options.forwardeffort = E
  obtain ⟨limit, o⟩ := E
  dsimp only
  generalize hs2 : (if o = true then ({ s1 with overflowed := true } : Solver) else s1) = s2
  have hs2' : s2 = { s1 with overflowed := s2.overflowed } := by rw [← hs2]; split <;> rfl
  have D2 : DI Φ S P false s2 := by rw [hs2']; exact D1.overflowed _
  have k2 : FKey s2 = FKey s1 := by rw [hs2']; rfl
  have hl2 : ∀ r, s2.LiveRef r ↔ s1.LiveRef r := fun r => by rw [hs2']; rfl
  have hr2 : ∀ r, s2.arena.redundant r = s1.arena.redundant r := fun r => by rw [hs2']
  have nw2 : ∀ r, ¬ Watched s2 r := fun r h => nw1 r (by rw [hs2'] at h; exact h)
  have hocc2 : s2.options.subsumeocclim < MAX_SIZE_T := by rw [hs2']; show s1.options.subsumeocclim < _; rw [hopt]; exact hocc
  have FI : FCI Φ S P s2 cs 0 s2 := ⟨fun e => by rw [D2.incons] at e; simp at e, fun _ => D2, fun _ => rfl,
    fun _ r hr => absurd hr (nw2 r), fun _ k hk _ => by
      have hm := hmemc cs[k] (by simp)
      obtain ⟨a1, a2⟩ := lv1 _ hm
      exact ⟨(hl2 _).mpr a1, by rw [hr2]; exact a2⟩⟩
  have hm2 : ∀ j, s2.marks.get! j = 0 := by
    have := k2; simp only [FKey, Prod.mk.injEq] at this; rw [this.2.2.2.2.1]; exact hm1
  have FC := fwdCandLoop_spec (Φ := Φ) (S := S) (P := P) (s0 := s2) hndc hm2 limit hocc2 0 #[] s2 D2.incons FI
  rw [show s2.options.subsumeocclim = s1.options.subsumeocclim by rw [hs2']] at FC
  generalize fwdCandLoop cs limit s1.options.subsumeocclim 0 #[] s2 = R2 at FC ⊢
  obtain ⟨p, nb, s3⟩ := R2
  dsimp only at FC ⊢
  have FO3 : FwdOut Φ S P s0 s3 := ⟨FC.unsat, FC.di, fun e => (FC.key e).trans (k2.trans k1)⟩
  -- the flag updates
  have F4 := foldl_fo (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.subsume false)
    (fun t i => setVarFlag_subsume_fo t _ false) (List.range s3.vars.toNat) s3
  generalize (List.range s3.vars.toNat).foldl (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.subsume false) s3 = s4
    at F4 ⊢
  have FO4 := FO3.of_fo F4
  have F5 := foldl_fo_pair (fun q k =>
      if q.fst.arena.garbage cs[k]! = true then q
      else if (Decidable.decide (k < p) && !q.fst.arena.subsume cs[k]!) = true then q
      else Array.foldl reactivateSubsume q (q.fst.arena.lits cs[k]!)) (fun q k => by
        split
        · exact FO.refl _
        split
        · exact FO.refl _
        · rw [← Array.foldl_toList]; exact foldl_react_fo _ q) (List.range cs.size) (s4, 0)
  generalize List.foldl (fun q k =>
      if q.fst.arena.garbage cs[k]! = true then q
      else if (Decidable.decide (k < p) && !q.fst.arena.subsume cs[k]!) = true then q
      else Array.foldl reactivateSubsume q (q.fst.arena.lits cs[k]!)) (s4, 0) (List.range cs.size) = q5 at F5 ⊢
  have F6 : FO (Array.foldr (fun lit q => reactivateSubsume q lit) (q5.fst, q5.snd) nb).fst q5.1 := by
    rw [← Array.foldr_toList]; exact foldr_react_fo _ _
  exact (FO4.of_fo F5).of_fo F6

/-- `kissat_forward_subsume_during_elimination` from a dense state with only binary watches. -/
theorem forwardSubsume_spec {S : Solver → Prop} {P : Nat} {s0 : Solver} (D0 : DI Φ S P false s0)
    (hB : AllBinW s0) (hm0 : ∀ j, s0.marks.get! j = 0) (hocc : s0.options.subsumeocclim < MAX_SIZE_T) :
    FwdOut Φ S P s0 s0.forwardSubsumeDuringElimination.2 := by
  have DO := removeAllDup_spec D0 hB hm0
  unfold forwardSubsumeDuringElimination
  dsimp only
  generalize s0.removeAllDuplicatedBinaryClauses = s1 at DO ⊢
  split
  · rename_i hc
    exact ⟨fun _ => DO.unsat hc, fun e => by simp only at e; rw [hc] at e; simp at e,
      fun e => by simp only at e; rw [hc] at e; simp at e⟩
  · rename_i hc
    have hc' : s1.inconsistent = false := by simpa using hc
    have k1 := DO.key hc'
    have hk := k1; simp only [FKey, Prod.mk.injEq] at hk
    have F := forwardSubsumeAll_spec (DO.di hc') (DO.bin hc') (by rw [hk.2.2.2.2.1]; exact hm0)
      (by rw [hk.2.2.2.1]; exact hocc)
    exact ⟨F.unsat, F.di, fun e => (F.key e).trans k1⟩

end Top

end Solver
end LeanKissat
