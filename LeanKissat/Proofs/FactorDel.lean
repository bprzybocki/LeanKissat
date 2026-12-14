import LeanKissat.Proofs.FactorInv

/-!
# The deletion loops of `apply_factoring`

`del_hooks`: the invariant `DK` of the deletion loops is kept by `delete_unfactored` (factor.c):
removing a binary clause of the matrix (`eagerly_remove_watch` on both watch lists and
`kissat_delete_binary`) or a large clause (`eagerly_remove_watch` on the lists of its literals and
`kissat_mark_clause_as_garbage`). Every assignment of the state after the step satisfies the deleted
clause by the divider of its factor and the factored quotient clause of its position, so the
coverage carries over. `deleteDown_K`: the invariant of some hooks holds after the loops.
-/

namespace LeanKissat
namespace Solver

/-! ### Removing the first occurrence of a watch -/

/-- `findWatch` from `j` finds the first occurrence when the words before `j` differ from `needle`. -/
theorem findWatch_idxOf (ws : WVec) (needle : UInt32) :
    ∀ j, (∀ m < j, m < ws.size → ws.get! m ≠ needle) → findWatch ws needle j < ws.size →
      ws.data.toList.idxOf? needle = some (findWatch ws needle j) := by
  intro j
  fun_induction findWatch ws needle j with
  | case1 j hj he =>
    intro hm _
    have hlen : ws.size = ws.data.toList.length := by simp [WVec.size]
    rw [List.idxOf?_eq_some_iff]
    refine ⟨by omega, ?_, fun m hmj => ?_⟩
    · rw [← wvec_get!_eq ws j (by omega)]; simpa using he
    · rw [← wvec_get!_eq ws m (by omega)]; exact hm m hmj (by omega)
  | case2 j hj hne ih =>
    intro hm hlt
    refine ih (fun m hmj hms => ?_) hlt
    by_cases e : m = j
    · subst e; simpa using hne
    · exact hm m (by omega) hms
  | case3 j hj => intro _ hlt; omega

/-- Erasing at the position found by `findWatch` erases the first occurrence. -/
theorem eraseIdx_findWatch (ws : WVec) (needle : UInt32) (h : needle ∈ ws.data.toList) :
    (ws.data.eraseIdx (findWatch ws needle 0) (findWatch_lt_of_mem h)).toList = ws.data.toList.erase needle := by
  have hlt := findWatch_lt_of_mem h
  refine (@Array.toList_eraseIdx _ ws.data (findWatch ws needle 0) (findWatch_lt_of_mem h)).trans ?_
  rw [List.erase_eq_eraseIdx, findWatch_idxOf ws needle 0 (fun m hm => absurd hm (Nat.not_lt_zero _)) hlt]

theorem watches_lt_of_mem {s : Solver} {l : Lit} {w : UInt32} (h : w ∈ (s.watchesOf l).data.toList) :
    l.toNat < s.watches.size := by
  apply Classical.byContradiction; intro hc
  rw [watchesOf_oob hc] at h
  have e : (default : WVec).data.toList = [] := rfl
  rw [e] at h; simp at h

/-- `eagerly_remove_watch` erases the first occurrence of the watch from the list of `lit` only. -/
theorem eagerlyRemoveWatch_watchesOf (s : Solver) (lit : Lit) (needle : UInt32)
    (h : needle ∈ (s.watchesOf lit).data.toList) (l : Lit) :
    ((s.eagerlyRemoveWatch lit needle h).watchesOf l).data.toList =
      if l = lit then (s.watchesOf lit).data.toList.erase needle else (s.watchesOf l).data.toList := by
  unfold eagerlyRemoveWatch
  rw [modifyWatches_watchesOf s lit _ (watches_lt_of_mem h) l]
  split
  · exact eraseIdx_findWatch _ _ h
  · rfl

theorem eagerlyRemoveWatch_size (s : Solver) (lit : Lit) (needle : UInt32)
    (h : needle ∈ (s.watchesOf lit).data.toList) :
    (s.eagerlyRemoveWatch lit needle h).watches.size = s.watches.size := modifyWatches_size _ _ _

theorem eagerlyRemoveWatch_shape (s : Solver) (lit : Lit) (needle : UInt32)
    (h : needle ∈ (s.watchesOf lit).data.toList) :
    s.eagerlyRemoveWatch lit needle h = { s with watches := (s.eagerlyRemoveWatch lit needle h).watches } := rfl

theorem filter_erase_of_false {L : List UInt32} {w : UInt32} {p : UInt32 → Bool} (hp : p w = false) :
    (L.erase w).filter p = L.filter p := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    by_cases e : y = w
    · subst e; simp [hp]
    · rw [List.erase_cons_tail (by simpa using e)]
      by_cases hy : p y = true
      · rw [List.filter_cons_of_pos hy, List.filter_cons_of_pos hy, ih]
      · rw [List.filter_cons_of_neg hy, List.filter_cons_of_neg hy, ih]

/-- Removing a large watch keeps the binary watches. -/
theorem eagerlyRemoveWatch_binOnly (s : Solver) (lit : Lit) (needle : UInt32)
    (h : needle ∈ (s.watchesOf lit).data.toList) (hb : watchIsBinary needle = false) :
    (s.eagerlyRemoveWatch lit needle h).watches.map binOnly = s.watches.map binOnly := by
  unfold eagerlyRemoveWatch modifyWatches
  dsimp only
  apply map_binOnly_modify
  intro v _ hv
  unfold binOnly
  congr 1
  apply Array.ext'
  rw [Array.toList_filter, Array.toList_filter, eraseIdx_findWatch _ _ h, filter_erase_of_false hb]
  rw [hv]; rfl

open Classical in
/-- `removeLargeLoop` removes the first occurrence of the watch from the lists of the literals of
  the clause from position `i`. -/
theorem removeLargeLoop_spec (c : Ref) (w : UInt32) : ∀ (i : Nat) (s : Solver) (h : RemovePre c w i s),
    removeLargeLoop c w i s h = { s with watches := (removeLargeLoop c w i s h).watches } ∧
    (removeLargeLoop c w i s h).watches.size = s.watches.size ∧
    (watchIsBinary w = false → (removeLargeLoop c w i s h).watches.map binOnly = s.watches.map binOnly) ∧
    ∀ l, ((removeLargeLoop c w i s h).watchesOf l).data.toList =
      if ∃ j, i ≤ j ∧ j < (s.arena.size c).toNat ∧ s.arena.lit c j = l then (s.watchesOf l).data.toList.erase w
      else (s.watchesOf l).data.toList := by
  intro i s h
  fun_induction removeLargeLoop c w i s h with
  | case1 i s h hi ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have ha : (s.eagerlyRemoveWatch (s.arena.lit c i) w (h.2 i (Nat.le_refl _) hi)).arena = s.arena := rfl
    refine ⟨i1.trans rfl, by rw [i2, eagerlyRemoveWatch_size], fun hb => by rw [i3 hb, eagerlyRemoveWatch_binOnly _ _ _ _ hb],
      fun l => ?_⟩
    rw [i4 l, ha, eagerlyRemoveWatch_watchesOf]
    by_cases e : l = s.arena.lit c i
    · subst e
      rw [ite_eq_right (fun ⟨j, hj1, hj2, hj3⟩ => h.1 i j (Nat.le_refl _) (by omega) hj2 hj3.symm), ite_eq_left rfl,
        ite_eq_left ⟨i, Nat.le_refl _, hi, rfl⟩]
    · rw [ite_eq_right e]
      have iff : (∃ j, i + 1 ≤ j ∧ j < (s.arena.size c).toNat ∧ s.arena.lit c j = l) ↔
          (∃ j, i ≤ j ∧ j < (s.arena.size c).toNat ∧ s.arena.lit c j = l) := by
        constructor
        · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by omega, h2, h3⟩
        · rintro ⟨j, h1, h2, h3⟩
          refine ⟨j, ?_, h2, h3⟩
          rcases Nat.lt_or_eq_of_le h1 with h1 | h1
          · omega
          · subst h1; exact absurd h3.symm e
      simp only [iff]
  | case2 i s h hi =>
    refine ⟨rfl, rfl, fun _ => rfl, fun l => ?_⟩
    rw [ite_eq_right (fun ⟨j, hj1, hj2, _⟩ => hi (by omega))]

/-! ### The loops -/

/-- The invariant of some hooks holds after the loop over the clauses of the quotient `p`. -/
theorem deleteLoop_K {qs : Array Quotient} {K : Solver → Nat → Nat → Prop} (H : DelHooks K qs) (p : Nat) :
    ∀ (i : Nat) (s : Solver) (h : DelOK qs s p i), i ≤ (qs[p]!).clauses.size → K s p i →
      K (deleteLoop qs p i s h) p (qs[p]!).clauses.size := by
  intro i s h
  induction i, s, h using deleteLoop.induct qs p with
  | case1 i s h hi ih =>
    intro _ hK
    rw [deleteLoop, dite_eq_left hi]
    exact ih (by omega) (H.next s p i hi _ hK)
  | case2 i s h hi =>
    intro hle hK
    rw [deleteLoop, dite_eq_right hi]
    have : i = (qs[p]!).clauses.size := by omega
    subst this; exact hK

/-- The invariant of some hooks holds after the deletion loops. -/
theorem deleteDown_K {qs : Array Quotient} {K : Solver → Nat → Nat → Prop} (H : DelHooks K qs) :
    ∀ (p : Nat) (s : Solver) (h : DelOK qs s p 0), K s p 0 → K (deleteDown qs p s h) 0 (qs[0]!).clauses.size
  | 0, s, h, hK => deleteLoop_K H 0 0 s h (Nat.zero_le _) hK
  | p + 1, s, h, hK => by
    unfold deleteDown
    exact deleteDown_K H p _ _ (H.down _ p (deleteLoop_K H (p + 1) 0 s h (Nat.zero_le _) hK))

/-! ### The matrix and the fresh literal -/

section Matrix
variable {u u1 : Solver} {qs : Array Quotient} {q : Nat} {fresh : Lit}

theorem qcl_bin (s : Solver) (l : Lit) {w : UInt32} (hb : watchIsBinary w = true) : qcl s l w = [l, watchLit w] := by
  unfold qcl; simp [hb]

theorem qcl_large (s : Solver) (l : Lit) {w : UInt32} (hb : watchIsBinary w = false) :
    qcl s l w = s.clauseL (watchRef w) := by
  unfold qcl; simp [hb]

/-- The literals of the matrix are not the fresh literal or its negation. -/
theorem RC.ne_fresh (hR : RC u u1 qs q fresh) (hv : u.vars.toNat < 2 ^ 30) {y : Lit}
    (hy : (IDX y).toNat < u.vars.toNat) : y ≠ fresh ∧ y ≠ NOT fresh := by
  have e : (IDX fresh).toNat = u.vars.toNat := by rw [hR.lit]; exact IDX_LIT_toNat _ (by omega)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, e] at hy; omega
  · rw [h, IDX_NOT, e] at hy; omega

/-- The factor of another quotient is not in a clause of the quotient `p`. -/
theorem RC.nfac (hR : RC u u1 qs q fresh) {p p' k : Nat} (hp : p ≤ q) (hp' : p' ≤ q) (hne : p' ≠ p)
    (hk : k < (qs[q]!).clauses.size) : (qs[p']!).factor ∉ qcl u (qs[p]!).factor (qs[p]!).clauses[k]! := fun hm =>
  hR.mx.nofac hp hp' hk (mem_qrest.mpr ⟨hm, fun e => hne (hR.mx.fdist p' hp' p hp e)⟩)

/-- The clauses of a quotient of the matrix are distinct. -/
theorem RC.wne (hR : RC u u1 qs q fresh) {p k k' : Nat} (hp : p ≤ q) (hk : k < (qs[q]!).clauses.size)
    (hk' : k' < (qs[q]!).clauses.size) (hne : k ≠ k') : (qs[p]!).clauses[k]! ≠ (qs[p]!).clauses[k']! := by
  intro e
  have hs := hR.mx.size p hp
  have hnd := hR.mx.nodup p hp
  rw [getElem!_pos _ k (by omega), getElem!_pos _ k' (by omega), ← Array.getElem_toList,
    ← Array.getElem_toList] at e
  exact hne ((List.Nodup.getElem_inj hnd).mp e)

/-- An assignment of the irredundant clauses and the root units with the divider of the factor `p`
  and the factored quotient clause of the position `k` satisfies the clause of the matrix at `(p, k)`. -/
theorem RC.sat (hR : RC u u1 qs q fresh) {p k : Nat} (hp : p ≤ q) (hk : k < (qs[q]!).clauses.size) {s : Solver}
    {τ : Lit → Bool} (hτ : TauOK s τ) (hd : s.BinWatched fresh (qs[p]!).factor) {c : List Lit} (hc : s.InIrrDB c)
    (hcq : ∀ y ∈ c, y = NOT fresh ∨ y ∈ qrest u (qs[q]!).factor (qs[q]!).clauses[k]!) :
    ∃ y ∈ qcl u (qs[p]!).factor (qs[p]!).clauses[k]!, τ y = true := by
  obtain ⟨x, hx, hτx⟩ := hτ.irr c hc
  cases hf : τ fresh
  · obtain ⟨y, hy, hτy⟩ := hτ.irr _ (Or.inr ⟨_, _, hd, rfl⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · rw [hf] at hτy; exact absurd hτy (by simp)
    · exact ⟨_, hR.fac p hp k hk, hτy⟩
  · rcases hcq x hx with rfl | hq
    · rw [hτ.neg, hf] at hτx; exact absurd hτx (by simp)
    · exact ⟨x, (mem_qrest.mp (((hR.mx.rest hp hk) x).mpr hq)).1, hτx⟩

/-- The variables of the matrix state fit the bound of the watch structure. -/
theorem DK.vlt {E : Solver} {Φ : (Nat → Bool) → Prop} {t : Solver} {p i : Nat}
    (hK : DK E Φ u u1 qs q fresh t p i) (hR : RC u u1 qs q fresh) : u.vars.toNat < 2 ^ 30 := by
  have h1 : t.vars.toNat < 2 ^ 30 := hK.di.shd.inv.ws.varsBound
  rw [hK.vars, hR.vars] at h1; omega

end Matrix

/-! ### One clause of the deletion loops -/

section Del
variable {E : Solver} {Φ : (Nat → Bool) → Prop} {u u1 : Solver} {qs : Array Quotient} {q : Nat} {fresh : Lit}

theorem nvF_congr {f f' : U32Vec} (a : Asg) (h : actF f' = actF f) : nvF f' a = nvF f a := by
  funext v; unfold nvF; rw [h]

/-- Removing the binary clause of the quotient `p` at position `i` from the watch lists of its two
  literals (the new lists `W`), with other flags and statistics, keeps the invariant of the deletion
  loops. -/
theorem dk_bin_core (hR : RC u u1 qs q fresh) {t : Solver} {p i : Nat} (hK : DK E Φ u u1 qs q fresh t p i)
    (hi : i < (qs[q]!).clauses.size) (hb : watchIsBinary (qs[p]!).clauses[i]! = true)
    (W : Array WVec) (hsz : W.size = t.watches.size)
    (hWf : (W[(qs[p]!).factor.toNat]!).data.toList =
      (t.watchesOf (qs[p]!).factor).data.toList.erase (qs[p]!).clauses[i]!)
    (hWo : (W[(watchLit (qs[p]!).clauses[i]!).toNat]!).data.toList =
      (t.watchesOf (watchLit (qs[p]!).clauses[i]!)).data.toList.erase (binaryWatch (qs[p]!).factor))
    (hW : ∀ l : Lit, l ≠ (qs[p]!).factor → l ≠ watchLit (qs[p]!).clauses[i]! → W[l.toNat]! = t.watches[l.toNat]!)
    (F : U32Vec) (St : Counters) (ha : actF F = actF t.flags) (hx : fxS F = fxS t.flags) :
    DK E Φ u u1 qs q fresh { t with watches := W, flags := F, stats := St } p (i + 1) := by
  have hpq := hK.pq
  have hv := hK.vlt hR
  have hvt : t.vars.toNat < 2 ^ 30 := hK.di.shd.inv.ws.varsBound
  obtain ⟨hwm, -⟩ := hK.rem p hpq i hi (Or.inr ⟨rfl, Nat.le_refl _⟩)
  have hval := hR.valid p hpq i hi
  have hfac := hR.fac p hpq i hi
  generalize hf : (qs[p]!).factor = f at hWf hWo hW hwm hval hfac
  generalize hw : (qs[p]!).clauses[i]! = w at hb hWf hWo hW hwm hval hfac
  have hqo : qcl u f w = [f, watchLit w] := qcl_bin u f hb
  have hfr := hR.ne_fresh hv (hval f hfac)
  have hor := hR.ne_fresh hv (hval (watchLit w) (by rw [hqo]; simp))
  obtain ⟨hdb', hvf, hvo, hfo, -⟩ := hK.di.dbin (show DBin t f (watchLit w) from ⟨w, hwm, hb, rfl⟩)
  have hf31 : f.toNat < 2 ^ 31 := by have := validLit_lt hvf; omega
  have hww : w = binaryWatch (watchLit w) := watch_bin_eq w hb
  have hbf : binaryWatch f ∈ (t.watchesOf (watchLit w)).data.toList := by
    obtain ⟨x, hx, hxb, hxl⟩ := hdb'; rw [← hxl, ← watch_bin_eq x hxb]; exact hx
  generalize ho : watchLit w = o at hqo hor hvo hfo hww hbf hWo hW
  have hl : ∀ l : Lit, (W[l.toNat]!).data.toList = if l = f then (t.watchesOf f).data.toList.erase w
      else if l = o then (t.watchesOf o).data.toList.erase (binaryWatch f) else (t.watchesOf l).data.toList := by
    intro l
    by_cases e1 : l = f
    · rw [e1, ite_eq_left rfl, hWf]
    · rw [ite_eq_right e1]
      by_cases e2 : l = o
      · rw [e2, ite_eq_left rfl, hWo]
      · rw [ite_eq_right e2, hW l e1 e2]; rfl
  have hsub : ∀ l x, x ∈ (W[l.toNat]!).data.toList → x ∈ (t.watchesOf l).data.toList := by
    intro l x hx; rw [hl] at hx
    split at hx
    · rename_i e; rw [e]; exact List.mem_of_mem_erase hx
    · split at hx
      · rename_i e; rw [e]; exact List.mem_of_mem_erase hx
      · exact hx
  have hnd : ∀ l : Lit, (W[l.toNat]!).data.toList.Nodup := by
    intro l; rw [hl]
    split
    · exact (hK.wl.nodup f).erase _
    · split
      · exact (hK.wl.nodup o).erase _
      · exact hK.wl.nodup l
  have hkeep : ∀ l x, x ∈ (t.watchesOf l).data.toList → (l = f → x ≠ w) → (l = o → x ≠ binaryWatch f) →
      x ∈ (W[l.toNat]!).data.toList := by
    intro l x hx h1 h2; rw [hl]
    split
    · rename_i e; rw [e] at hx; exact (List.mem_erase_of_ne (h1 e)).mpr hx
    · split
      · rename_i e; rw [e] at hx; exact (List.mem_erase_of_ne (h2 e)).mpr hx
      · exact hx
  have hdb : ∀ a b, DBin t a b → ¬(a = f ∧ b = o) → ¬(a = o ∧ b = f) →
      DBin { t with watches := W, flags := F, stats := St } a b := by
    intro a b ⟨x, hx, hxb, hxl⟩ n1 n2
    refine ⟨x, hkeep a x hx (fun e1 e2 => n1 ⟨e1, ?_⟩) (fun e1 e2 => n2 ⟨e1, ?_⟩), hxb, hxl⟩
    · rw [← hxl, e2, ho]
    · rw [← hxl, e2, watchLit_binary f hf31]
  have hwl : FWL { t with watches := W, flags := F, stats := St } := by
    refine ⟨hnd, fun l x hx hxb => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hK.wl.occ l x (hsub l x hx) hxb
    refine ⟨h1, h2, h3, fun y hy => hkeep y x (h4 y hy) (fun _ e => ?_) (fun _ e => ?_)⟩
    · rw [e, hb] at hxb; cases hxb
    · rw [e, binary_is_binary f hf31] at hxb; cases hxb
  have hnv : NV { t with watches := W, flags := F, stats := St } := by
    intro r hr x hx
    show nvF F t.asg _ = false
    rw [nvF_congr t.asg ha]; exact hK.nv r hr x hx
  have hdiv : ∀ p' ≤ q, DBin { t with watches := W, flags := F, stats := St } fresh (qs[p']!).factor :=
    fun p' hp' => hdb _ _ (hK.div p' hp') (fun e => hfr.1 e.1.symm) (fun e => hor.1 e.1.symm)
  have hfq : ∀ k < (qs[q]!).clauses.size, f ∉ qrest u (qs[q]!).factor (qs[q]!).clauses[k]! := by
    intro k hk; rw [← hf]; exact hR.mx.nofac (Nat.le_refl q) hpq hk
  have hquo : ({ t with watches := W, flags := F, stats := St } : Solver).outOfResources = false →
      ∀ k < (qs[q]!).clauses.size, ∃ c, (bv { t with watches := W, flags := F, stats := St }).InIrrDB c ∧
        ∀ y ∈ c, y = NOT fresh ∨ y ∈ qrest u (qs[q]!).factor (qs[q]!).clauses[k]! := by
    intro hoor k hk
    obtain ⟨c, hc, hcq⟩ := hK.quo hoor k hk
    refine ⟨c, ?_, hcq⟩
    have hfc : f ∉ c := fun hm => by
      rcases hcq f hm with e | e
      · exact hfr.2 e
      · exact hfq k hk e
    rcases hc with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact Or.inl ⟨r, hr, hred, rfl⟩
    · refine Or.inr ⟨a, b, (bv_bin _ a b).mpr (hdb a b ((bv_bin t a b).mp hab) ?_ ?_), rfl⟩
      · rintro ⟨rfl, -⟩; exact hfc (by simp)
      · rintro ⟨-, rfl⟩; exact hfc (by simp)
  have hcov : ({ t with watches := W, flags := F, stats := St } : Solver).outOfResources = false →
      CovRel E (bv { t with watches := W, flags := F, stats := St }) := by
    intro hoor
    refine (hK.cov hoor).trans (TRel.covRel (TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_,
      fun x hx => hτ.roots x hx⟩) rfl rfl rfl))
    rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact hτ.irr _ (Or.inl ⟨r, hr, hred, rfl⟩)
    · by_cases hc : (a = f ∧ b = o) ∨ (a = o ∧ b = f)
      · obtain ⟨c, hc1, hc2⟩ := hquo hoor i hi
        obtain ⟨y, hy, hτy⟩ := hR.sat hpq hi hτ ((bv_bin _ _ _).mpr (hdiv p hpq)) hc1 hc2
        rw [hf, hw, hqo] at hy
        refine ⟨y, ?_, hτy⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hy
        · exact hy.symm
      · exact hτ.irr _ (Or.inr ⟨a, b, (bv_bin _ a b).mpr (hdb a b ((bv_bin t a b).mp hab)
          (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h))), rfl⟩)
  have hrem : ∀ p' ≤ q, ∀ k < (qs[q]!).clauses.size, (p' < p ∨ (p' = p ∧ i + 1 ≤ k)) →
      (qs[p']!).clauses[k]! ∈ (({ t with watches := W, flags := F, stats := St } : Solver).watchesOf
        (qs[p']!).factor).data.toList ∧
      qcl { t with watches := W, flags := F, stats := St } (qs[p']!).factor (qs[p']!).clauses[k]! =
        qcl u (qs[p']!).factor (qs[p']!).clauses[k]! := by
    intro p' hp' k hk hc
    obtain ⟨hm, hq⟩ := hK.rem p' hp' k hk (by omega)
    refine ⟨hkeep _ _ hm (fun e1 e2 => ?_) (fun e1 _ => ?_), hq⟩
    · have hpp : p' = p := hR.mx.fdist p' hp' p hpq (e1.trans hf.symm)
      subst hpp
      exact hR.wne hpq hk hi (by omega) (e2.trans hw.symm)
    · by_cases hpp : p' = p
      · subst hpp; exact hfo (hf.symm.trans e1)
      · exact hR.nfac hpq hp' hpp hi (by rw [e1, hf, hw, hqo]; simp)
  have hdi : DI Φ (fun _ => True) 0 false { t with watches := W, flags := F, stats := St } := by
    obtain ⟨A, B, hA, hA'⟩ := erase_decomp (show binaryWatch o ∈ (t.watchesOf f).data.toList by rw [← hww]; exact hwm)
    obtain ⟨A', B', hB, hB'⟩ := erase_decomp hbf
    have h2 := hK.di.elimBin W hsz hvf hvo hfo hA hB (by rw [hWf, hww]; exact hA') (by rw [hWo]; exact hB') hW
      (CovP.of trivial)
    exact h2.flagsStats F St ha hx
  exact { pq := hpq, il := by omega, di := hdi, wl := hwl, nv := hnv, trail := hK.trail, cov := hcov,
          asg := hK.asg, vars := hK.vars, marks := hK.marks, act := ha.trans hK.act, div := hdiv, quo := hquo,
          rem := hrem }

/-- Removing the large clause of the quotient `p` at position `i` from the watch lists of its
  literals (the new lists `W`) and marking it as garbage keeps the invariant of the deletion loops. -/
theorem dk_large_core (hR : RC u u1 qs q fresh) {t : Solver} {p i : Nat} (hK : DK E Φ u u1 qs q fresh t p i)
    (hi : i < (qs[q]!).clauses.size) (hb : watchIsBinary (qs[p]!).clauses[i]! = false)
    (W : Array WVec) (hbin : W.map binOnly = t.watches.map binOnly)
    (hin : ∀ l ∈ t.clauseL (watchRef (qs[p]!).clauses[i]!),
      (W[l.toNat]!).data.toList = (t.watchesOf l).data.toList.erase (qs[p]!).clauses[i]!)
    (hout : ∀ l ∉ t.clauseL (watchRef (qs[p]!).clauses[i]!), (W[l.toNat]!).data.toList = (t.watchesOf l).data.toList) :
    DK E Φ u u1 qs q fresh (({ t with watches := W } : Solver).markClauseAsGarbage (watchRef (qs[p]!).clauses[i]!))
      p (i + 1) := by
  have hpq := hK.pq
  have hv := hK.vlt hR
  obtain ⟨hwm, hqc⟩ := hK.rem p hpq i hi (Or.inr ⟨rfl, Nat.le_refl _⟩)
  have hfac := hR.fac p hpq i hi
  have hfq : ∀ k < (qs[q]!).clauses.size, (qs[p]!).factor ∉ qrest u (qs[q]!).factor (qs[q]!).clauses[k]! :=
    fun k hk => hR.mx.nofac (Nat.le_refl q) hpq hk
  have hfr := hR.ne_fresh hv (hR.valid p hpq i hi _ hfac)
  have hoth : ∀ p' ≤ q, ∀ k < (qs[q]!).clauses.size, (p' < p ∨ (p' = p ∧ i + 1 ≤ k)) →
      (qs[p']!).clauses[k]! ≠ (qs[p]!).clauses[i]! := by
    intro p' hp' k hk hc e
    by_cases hpp : p' = p
    · subst hpp; exact hR.wne hpq hk hi (by omega) e
    · have h1 := hR.fac p' hp' k hk
      rw [e, qcl_large u _ hb, ← qcl_large u (qs[p]!).factor hb] at h1
      exact hR.nfac hpq hp' hpp hi h1
  generalize hf : (qs[p]!).factor = f at hwm hqc hfac hfq hfr
  generalize hw : (qs[p]!).clauses[i]! = w at hb hin hout hwm hqc hfac hoth ⊢
  obtain ⟨hlc, -, hfc, -⟩ := hK.wl.occ f w hwm hb
  have hqt : qcl t f w = t.clauseL (watchRef w) := qcl_large t f hb
  generalize hc : watchRef w = c at hin hout hlc hfc hqt ⊢
  have hlay := hK.di.lay
  have hrc : c ∈ t.refsL := hlc.1
  have hsub : ∀ l x, x ∈ (W[l.toNat]!).data.toList → x ∈ (t.watchesOf l).data.toList := by
    intro l x hx
    by_cases hl : l ∈ t.clauseL c
    · rw [hin l hl] at hx; exact List.mem_of_mem_erase hx
    · rw [hout l hl] at hx; exact hx
  have hkeep : ∀ l x, x ∈ (t.watchesOf l).data.toList → x ≠ w → x ∈ (W[l.toNat]!).data.toList := by
    intro l x hx hne
    by_cases hl : l ∈ t.clauseL c
    · rw [hin l hl]; exact (List.mem_erase_of_ne hne).mpr hx
    · rw [hout l hl]; exact hx
  have hnd : ∀ l : Lit, (W[l.toNat]!).data.toList.Nodup := by
    intro l
    by_cases hl : l ∈ t.clauseL c
    · rw [hin l hl]; exact (hK.wl.nodup l).erase _
    · rw [hout l hl]; exact hK.wl.nodup l
  have hgone : ∀ l : Lit, w ∉ (W[l.toNat]!).data.toList := by
    intro l hm
    have hl := (hK.wl.occ l w (hsub l w hm) hb).2.2.1
    rw [hc] at hl
    rw [hin l hl] at hm
    exact (hK.wl.nodup l).not_mem_erase hm
  have hs1 : DI Φ (fun _ => True) 0 false ({ t with watches := W } : Solver) :=
    hK.di.setWatches W hbin (fun l hl x hx hxb => hK.di.occ l hl x (hsub l x hx) hxb)
      (fun l hl => List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by
        have := hsub l x hx; rw [hK.di.hiw l hl] at this; simp at this))
      (fun h => by cases h)
  have hdi := hs1.garbage (r := c) hrc (CovP.of trivial)
  have hsh := markClauseAsGarbage_shape ({ t with watches := W } : Solver) c
  obtain ⟨-, m2, m3, m4⟩ := markClauseAsGarbage_lf ({ t with watches := W } : Solver) c
  obtain ⟨G, hg, hother⟩ := setGarbage_gset hlay hrc
  generalize ht' : ({ t with watches := W } : Solver).markClauseAsGarbage c = t' at hdi hsh m2 m3 m4 ⊢
  have m2' : t'.arena = t.arena.setGarbage c true := m2
  have m3' : t'.watches = W := m3
  have hact : actF t'.flags = actF t.flags := m4
  have hasg : t'.asg = t.asg := by rw [hsh]
  have hvars : t'.vars = t.vars := by rw [hsh]
  have hmarks : t'.marks = t.marks := by rw [hsh]
  have hoor : t'.outOfResources = t.outOfResources := by rw [hsh]
  have hwl' : ∀ l : Lit, t'.watchesOf l = W[l.toNat]! := fun l => by
    show t'.watches[l.toNat]! = _; rw [m3']
  have hrefs : t'.refsL = t.refsL := by unfold refsL; rw [m2']; exact G.chain hlay
  have hcl : ∀ x ∈ t.refsL, t'.clauseL x = t.clauseL x := fun x hx => by
    rw [clauseL_eq_litsL, clauseL_eq_litsL, m2']; exact (G.size hlay hx).2.2
  have hred : ∀ x ∈ t.refsL, t'.arena.redundant x = t.arena.redundant x := fun x hx => by
    rw [m2']; exact (G.flags hx).1
  have hgar : ∀ x ∈ t.refsL, x ≠ c → t'.arena.garbage x = t.arena.garbage x := fun x hx hne => by
    rw [m2']; exact garbage_of_word0 (hother x hx hne)
  have hgc : t'.arena.garbage c = true := by rw [m2']; exact hg
  have hlive : ∀ x, t'.LiveRef x ↔ t.LiveRef x ∧ x ≠ c := by
    intro x
    constructor
    · intro ⟨h1, h2⟩
      have h1' : x ∈ t.refsL := by rw [← hrefs]; exact h1
      have hne : x ≠ c := fun e => by rw [e, hgc] at h2; cases h2
      exact ⟨⟨h1', by rw [← hgar x h1' hne]; exact h2⟩, hne⟩
    · intro ⟨⟨h1, h2⟩, hne⟩
      exact ⟨by rw [hrefs]; exact h1, by rw [hgar x h1 hne]; exact h2⟩
  have hdbk : ∀ a b, DBin t a b → DBin t' a b := by
    intro a b ⟨x, hx, hxb, hxl⟩
    exact ⟨x, by rw [hwl']; exact hkeep a x hx (fun e => by rw [e, hb] at hxb; cases hxb), hxb, hxl⟩
  have hdiv : ∀ p' ≤ q, DBin t' fresh (qs[p']!).factor := fun p' hp' => hdbk _ _ (hK.div p' hp')
  have hquo : t'.outOfResources = false → ∀ k < (qs[q]!).clauses.size, ∃ d, (bv t').InIrrDB d ∧
      ∀ y ∈ d, y = NOT fresh ∨ y ∈ qrest u (qs[q]!).factor (qs[q]!).clauses[k]! := by
    intro ho k hk
    obtain ⟨d, hd, hdq⟩ := hK.quo (hoor ▸ ho) k hk
    refine ⟨d, ?_, hdq⟩
    have hfd : f ∉ d := fun hm => by
      rcases hdq f hm with e | e
      · exact hfr.2 e
      · exact hfq k hk e
    rcases hd with ⟨x, hx, hxr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hne : x ≠ c := fun e => hfd (by rw [e]; exact hfc)
      refine Or.inl ⟨x, (hlive x).mpr ⟨hx, hne⟩, ?_, ?_⟩
      · show t'.arena.redundant x = false; rw [hred x hx.1]; exact hxr
      · show t.clauseL x = t'.clauseL x; rw [hcl x hx.1]
    · exact Or.inr ⟨a, b, (bv_bin _ a b).mpr (hdbk a b ((bv_bin t a b).mp hab)), rfl⟩
  have hcov : t'.outOfResources = false → CovRel E (bv t') := by
    intro ho
    refine (hK.cov (hoor ▸ ho)).trans (TRel.covRel (TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_,
      fun y hy => hτ.roots y ?_⟩) (by rw [hsh]; rfl) (by rw [hsh]; rfl) (by rw [hsh]; rfl)))
    · rcases hd with ⟨x, hx, hxr, rfl⟩ | ⟨a, b, hab, rfl⟩
      · by_cases e : x = c
        · obtain ⟨d, hd1, hd2⟩ := hquo ho i hi
          obtain ⟨y, hy, hτy⟩ := hR.sat hpq hi hτ ((bv_bin _ _ _).mpr (hdiv p hpq)) hd1 hd2
          rw [hf, hw, ← hqc, hqt] at hy
          rw [e]
          exact ⟨y, hy, hτy⟩
        · exact hτ.irr _ (Or.inl ⟨x, (hlive x).mpr ⟨hx, e⟩,
            by show t'.arena.redundant x = false; rw [hred x hx.1]; exact hxr,
            by show t.clauseL x = t'.clauseL x; rw [hcl x hx.1]⟩)
      · exact hτ.irr _ (Or.inr ⟨a, b, (bv_bin _ a b).mpr (hdbk a b ((bv_bin t a b).mp hab)), rfl⟩)
    · unfold RootTrue IsTrue lvl at hy ⊢; show _ ∧ _; rw [show (bv t').asg = t.asg from hasg]; exact hy
  have hwl : FWL t' := by
    refine ⟨fun l => by rw [hwl']; exact hnd l, fun l x hx hxb => ?_⟩
    rw [hwl'] at hx
    obtain ⟨h1, h2, h3, h4⟩ := hK.wl.occ l x (hsub l x hx) hxb
    have hne : watchRef x ≠ c := fun e => by
      have hxw : x = w := calc
        x = largeWatch (watchRef x) := watch_large_eq x hxb
        _ = largeWatch (watchRef w) := by rw [e, hc]
        _ = w := (watch_large_eq w hb).symm
      exact hgone l (hxw ▸ hx)
    refine ⟨(hlive _).mpr ⟨h1, hne⟩, by rw [hred _ h1.1]; exact h2, by rw [hcl _ h1.1]; exact h3, fun y hy => ?_⟩
    rw [hcl _ h1.1] at hy
    rw [hwl']
    exact hkeep y x (h4 y hy) (fun e => hne (by rw [e, hc]))
  have hnv : NV t' := by
    intro r hr x hx
    obtain ⟨hr', -⟩ := (hlive r).mp hr
    rw [hcl r hr'.1] at hx
    rw [hasg, nvF_congr t.asg hact]
    exact hK.nv r hr' x hx
  have hrem : ∀ p' ≤ q, ∀ k < (qs[q]!).clauses.size, (p' < p ∨ (p' = p ∧ i + 1 ≤ k)) →
      (qs[p']!).clauses[k]! ∈ (t'.watchesOf (qs[p']!).factor).data.toList ∧
      qcl t' (qs[p']!).factor (qs[p']!).clauses[k]! = qcl u (qs[p']!).factor (qs[p']!).clauses[k]! := by
    intro p' hp' k hk hcnd
    obtain ⟨hm, hq⟩ := hK.rem p' hp' k hk (by omega)
    refine ⟨by rw [hwl']; exact hkeep _ _ hm (hoth p' hp' k hk hcnd), ?_⟩
    rw [← hq]
    by_cases hb' : watchIsBinary (qs[p']!).clauses[k]! = true
    · rw [qcl_bin _ _ hb', qcl_bin _ _ hb']
    · have hb'' : watchIsBinary (qs[p']!).clauses[k]! = false := by simpa using hb'
      rw [qcl_large _ _ hb'', qcl_large _ _ hb'']
      exact hcl _ (hK.wl.occ _ _ hm hb'').1.1
  exact { pq := hpq, il := by omega, di := hdi, wl := hwl, nv := hnv,
          trail := by unfold trailL; rw [hasg]; exact hK.trail, cov := hcov, asg := hasg.trans hK.asg,
          vars := hvars.trans hK.vars, marks := hmarks.trans hK.marks, act := hact.trans hK.act, div := hdiv,
          quo := hquo, rem := hrem }

/-- `delete_unfactored` on the binary clause of the quotient `p` at position `i` keeps the invariant
  of the deletion loops. -/
theorem dk_bin (hR : RC u u1 qs q fresh) {t : Solver} {p i : Nat} (hK : DK E Φ u u1 qs q fresh t p i)
    (hi : i < (qs[q]!).clauses.size) {w : UInt32} (hw : (qs[p]!).clauses[i]! = w) (hb : watchIsBinary w = true)
    (h1 : binaryWatch (qs[p]!).factor ∈ (t.watchesOf (watchLit w)).data.toList)
    (h2 : binaryWatch (watchLit w) ∈
      ((t.eagerlyRemoveWatch (watchLit w) (binaryWatch (qs[p]!).factor) h1).watchesOf (qs[p]!).factor).data.toList)
    (hne : watchLit w ≠ (qs[p]!).factor) :
    DK E Φ u u1 qs q fresh (((t.eagerlyRemoveWatch (watchLit w) (binaryWatch (qs[p]!).factor) h1).eagerlyRemoveWatch
      (qs[p]!).factor (binaryWatch (watchLit w)) h2).deleteBinary (qs[p]!).factor (watchLit w)) p (i + 1) := by
  subst hw
  generalize hs1 : t.eagerlyRemoveWatch (watchLit (qs[p]!).clauses[i]!) (binaryWatch (qs[p]!).factor) h1 = s1 at h2
  have e1 : ∀ l, l ≠ watchLit (qs[p]!).clauses[i]! → s1.watchesOf l = t.watchesOf l := fun l hl => by
    rw [← hs1]; exact eagerlyRemoveWatch_ne _ _ _ _ _ hl
  have e1o : (s1.watchesOf (watchLit (qs[p]!).clauses[i]!)).data.toList =
      (t.watchesOf (watchLit (qs[p]!).clauses[i]!)).data.toList.erase (binaryWatch (qs[p]!).factor) := by
    rw [← hs1, eagerlyRemoveWatch_watchesOf, ite_eq_left rfl]
  have sz1 : s1.watches.size = t.watches.size := by rw [← hs1]; exact eagerlyRemoveWatch_size _ _ _ _
  have sh1 : s1 = { t with watches := s1.watches } := by rw [← hs1]; rfl
  obtain ⟨F, St, e, ha, hx⟩ := deleteBinary_fs (s1.eagerlyRemoveWatch (qs[p]!).factor
    (binaryWatch (watchLit (qs[p]!).clauses[i]!)) h2) (qs[p]!).factor (watchLit (qs[p]!).clauses[i]!)
  rw [e]
  generalize hs2 : s1.eagerlyRemoveWatch (qs[p]!).factor (binaryWatch (watchLit (qs[p]!).clauses[i]!)) h2 = s2
    at ha hx ⊢
  have e2 : ∀ l, l ≠ (qs[p]!).factor → s2.watchesOf l = s1.watchesOf l := fun l hl => by
    rw [← hs2]; exact eagerlyRemoveWatch_ne _ _ _ _ _ hl
  have e2f : (s2.watchesOf (qs[p]!).factor).data.toList =
      (s1.watchesOf (qs[p]!).factor).data.toList.erase (binaryWatch (watchLit (qs[p]!).clauses[i]!)) := by
    rw [← hs2, eagerlyRemoveWatch_watchesOf, ite_eq_left rfl]
  have sz2 : s2.watches.size = s1.watches.size := by rw [← hs2]; exact eagerlyRemoveWatch_size _ _ _ _
  have sh2 : s2 = { s1 with watches := s2.watches } := by rw [← hs2]; rfl
  have sh : ({ s2 with flags := F, stats := St } : Solver) = { t with watches := s2.watches, flags := F, stats := St } := by
    rw [sh2, sh1]
  rw [sh]
  refine dk_bin_core hR hK hi hb s2.watches (sz2.trans sz1) ?_ ?_ (fun l hlf hlo => ?_) F St ?_ ?_
  · show (s2.watchesOf (qs[p]!).factor).data.toList = _
    rw [e2f, e1 _ (Ne.symm hne), binaryWatch_watchLit _ hb]
  · show (s2.watchesOf (watchLit (qs[p]!).clauses[i]!)).data.toList = _
    rw [e2 _ hne, e1o]
  · show s2.watchesOf l = t.watchesOf l
    rw [e2 _ hlf, e1 _ hlo]
  · rw [ha, sh2, sh1]
  · rw [hx, sh2, sh1]

/-- `delete_unfactored` on the large clause of the quotient `p` at position `i` keeps the invariant
  of the deletion loops. -/
theorem dk_large (hR : RC u u1 qs q fresh) {t : Solver} {p i : Nat} (hK : DK E Φ u u1 qs q fresh t p i)
    (hi : i < (qs[q]!).clauses.size) {w : UInt32} (hw : (qs[p]!).clauses[i]! = w) (hb : watchIsBinary w = false)
    (hpre : RemovePre (watchRef w) w 0 t) :
    DK E Φ u u1 qs q fresh ((removeLargeLoop (watchRef w) w 0 t hpre).markClauseAsGarbage (watchRef w)) p (i + 1) := by
  subst hw
  obtain ⟨i1, -, i3, i4⟩ := removeLargeLoop_spec _ _ 0 t hpre
  rw [i1]
  refine dk_large_core hR hK hi hb _ (i3 hb) (fun l hl => ?_) (fun l hl => ?_)
  · show ((removeLargeLoop _ _ 0 t hpre).watchesOf l).data.toList = _
    rw [i4 l]
    unfold clauseL at hl
    obtain ⟨j, hj, hjl⟩ := List.mem_map.mp hl
    exact ite_eq_left ⟨j, Nat.zero_le _, List.mem_range.mp hj, hjl⟩
  · show ((removeLargeLoop _ _ 0 t hpre).watchesOf l).data.toList = _
    rw [i4 l]
    refine ite_eq_right (fun ⟨j, _, hj, hjl⟩ => hl ?_)
    unfold clauseL
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hjl⟩

end Del

/-- The invariant `DK` of the deletion loops is kept by `delete_unfactored` (factor.c): the hooks of
  the deletion loops. -/
theorem del_hooks {E : Solver} {Φ : (Nat → Bool) → Prop} {u u1 : Solver} {qs : Array Quotient} {q : Nat} {fresh : Lit}
    (hR : RC u u1 qs q fresh) : DelHooks (fun t p i => DK E Φ u u1 qs q fresh t p i) qs where
  pre := by
    intro t p i hi hK
    have hi' : i < (qs[q]!).clauses.size := by rw [← hR.mx.size p hK.pq]; exact hi
    obtain ⟨hwm, -⟩ := hK.rem p hK.pq i hi' (Or.inr ⟨rfl, Nat.le_refl _⟩)
    rw [getElem!_pos _ i hi] at hwm
    generalize (qs[p]!.clauses[i]'hi) = w at hwm ⊢
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · obtain ⟨hd', -, -, hne, -⟩ := hK.di.dbin (show DBin t (qs[p]!).factor (watchLit w) from ⟨w, hwm, hb, rfl⟩)
      obtain ⟨x, hx, hxb, hxl⟩ := hd'
      refine ⟨Ne.symm hne, ?_, ?_⟩
      · rw [← hxl, ← watch_bin_eq x hxb]; exact hx
      · rw [binaryWatch_watchLit w hb]; exact hwm
    · obtain ⟨hl, -, -, hall⟩ := hK.wl.occ _ w hwm hb
      have hnd := (hK.di.live _ hl).2.1
      refine ⟨fun j k _ hjk hk e => ?_, fun j _ hj => hall _ ?_⟩
      · unfold clauseL at hnd
        have := (List.Nodup.getElem_inj hnd (i := j) (j := k) (hi := by simp; omega)
          (hj := by simp; omega)).mp (by simpa using e)
        omega
      · unfold clauseL; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  next := by
    intro t p i hi h hK
    have hi' : i < (qs[q]!).clauses.size := by rw [← hR.mx.size p hK.pq]; exact hi
    have hw : (qs[p]!).clauses[i]! = qs[p]!.clauses[i]'hi := getElem!_pos _ i hi
    by_cases hb : watchIsBinary (qs[p]!.clauses[i]'hi) = true
    · rw [deleteUnfactoredClause, dite_eq_left hb]
      exact dk_bin hR hK hi' hw hb _ _ (h.1 hb).1
    · rw [deleteUnfactoredClause, dite_eq_right hb]
      exact dk_large hR hK hi' hw (by simpa using hb) _
  down := by
    intro t p hK
    have hpq : p ≤ q := by have := hK.pq; omega
    have hrem : ∀ p' ≤ q, ∀ k < (qs[q]!).clauses.size, (p' < p ∨ (p' = p ∧ 0 ≤ k)) →
        (qs[p']!).clauses[k]! ∈ (t.watchesOf (qs[p']!).factor).data.toList ∧
        qcl t (qs[p']!).factor (qs[p']!).clauses[k]! = qcl u (qs[p']!).factor (qs[p']!).clauses[k]! :=
      fun p' hp' k hk hc => hK.rem p' hp' k hk (Or.inl (by omega))
    exact { hK with pq := hpq, il := Nat.zero_le _, rem := hrem }

end Solver
end LeanKissat
