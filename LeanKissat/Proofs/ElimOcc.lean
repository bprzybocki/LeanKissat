import LeanKissat.Proofs.ElimBin

/-!
# `occurrences_literal` (resolve.c)

The occurrences of the literal are counted, the satisfied binary clauses removed and the garbage
clauses flushed from its watch list (`occurrencesLiteral_spec`).
-/

namespace LeanKissat
namespace Solver

theorem erase_decomp {L : List UInt32} {x : UInt32} (h : x ∈ L) : ∃ A B, L = A ++ x :: B ∧ L.erase x = A ++ B := by
  induction L with
  | nil => simp at h
  | cons y L ih =>
    by_cases e : y = x
    · subst e; exact ⟨[], L, rfl, by simp⟩
    · have hx : x ∈ L := by
        simp at h
        rcases h with h | h
        · exact absurd h.symm e
        · exact h
      obtain ⟨A, B, h1, h2⟩ := ih hx
      refine ⟨y :: A, B, by rw [h1]; rfl, ?_⟩
      rw [List.erase_cons_tail (by simpa using e), h2]; rfl

theorem extract_toList (a : Array UInt32) (p : Nat) : (a.extract p a.size).toList = a.toList.drop p := by
  simp; exact List.take_of_length_le (by simp)

theorem extract_wvec (ws : WVec) (p : Nat) : (ws.data.extract p ws.size).toList = ws.data.toList.drop p :=
  extract_toList ws.data p

theorem modify_self (W : Array WVec) (j : Nat) (h : j < W.size) : W.modify j (fun _ => W[j]!) = W := by
  apply Array.ext (by simp)
  intro k h1 h2
  rw [Array.getElem_modify]
  split
  · rename_i e; subst e; rw [getElem!_pos W j h]
  · rfl

theorem modifyWatches_self (s : Solver) (l : Lit) (h : l.toNat < s.watches.size) :
    s.modifyWatches l (fun _ => s.watchesOf l) = s := by
  unfold modifyWatches watchesOf; rw [modify_self _ _ h]

section Occ
variable {Φ : (Nat → Bool) → Prop}

/-- The frame of `occurrences_literal`. -/
structure OF (s0 s : Solver) : Prop where
  asg : s.asg = s0.asg
  arena : s.arena = s0.arena
  vars : s.vars = s0.vars
  prop : s.propagate = s0.propagate
  marks : s.marks = s0.marks
  act : actF s.flags = actF s0.flags
  fx : fxS s.flags = fxS s0.flags
  wsize : s.watches.size = s0.watches.size
  opts : s.options = s0.options
  oor : s0.outOfResources = true → s.outOfResources = true

theorem OF.refl (s : Solver) : OF s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

theorem OF.trans {a b c : Solver} (h1 : OF a b) (h2 : OF b c) : OF a c :=
  ⟨h2.asg.trans h1.asg, h2.arena.trans h1.arena, h2.vars.trans h1.vars, h2.prop.trans h1.prop,
    h2.marks.trans h1.marks, h2.act.trans h1.act, h2.fx.trans h1.fx, h2.wsize.trans h1.wsize, h2.opts.trans h1.opts,
    fun h => h2.oor (h1.oor h)⟩

/-- The watch list of `lit` replaced by `A`. -/
abbrev VS (s : Solver) (lit : Lit) (A : Array UInt32) : Solver := s.modifyWatches lit (fun _ => ⟨A⟩)

theorem VS_watchesOf {s : Solver} {lit : Lit} (A : Array UInt32) (h : lit.toNat < s.watches.size) (l : Lit) :
    (VS s lit A).watchesOf l = if l = lit then ⟨A⟩ else s.watchesOf l := by
  unfold VS; rw [modifyWatches_watchesOf s lit _ h]

theorem DI.watchesSize' {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {l : Lit}
    (hl : t.ValidLit l) : l.toNat < t.watches.size := by
  have := h.watchesSize; have := validLit_lt hl; omega

/-- Removing a satisfied binary clause from the virtual watch list of `lit` and the watch list of
  the other literal. -/
theorem occ_binSat {S : Solver → Prop} {P : Nat} {conn : Bool} {lit : Lit} {s : Solver} {X Y : Array UInt32}
    {A B : List UInt32} {w : UInt32} (D : DI Φ S P conn (VS s lit X)) (hX : X.toList = A ++ w :: B)
    (hY : Y.toList = A ++ B) (hb : watchIsBinary w = true) (ht : s.IsTrue (watchLit w))
    (hl : lit.toNat < s.watches.size) :
    DI Φ S P conn (VS (s.eliminateBinary lit (watchLit w)) lit Y) ∧
    (s.eliminateBinary lit (watchLit w)).watchesOf lit = s.watchesOf lit ∧ OF s (s.eliminateBinary lit (watchLit w)) := by
  have hT := VS_watchesOf X hl
  have hmem : w ∈ ((VS s lit X).watchesOf lit).data.toList := by
    rw [hT, ite_eq_left rfl]; show w ∈ X.toList; rw [hX]; simp
  have hD : DBin (VS s lit X) lit (watchLit w) := ⟨w, hmem, hb, rfl⟩
  obtain ⟨hDs, hvl, hvo, hne, -, -, -⟩ := D.dbin hD
  have hv30 : (VS s lit X).vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have hl31 : lit.toNat < 2 ^ 31 := by have := validLit_lt hvl; omega
  have ho31 : (watchLit w).toNat < 2 ^ 31 := by have := validLit_lt hvo; omega
  have hol : (watchLit w).toNat < s.watches.size := by
    have := D.watchesSize' hvo; unfold VS at this; rwa [modifyWatches_size] at this
  -- the watch of `lit` in the list of the other literal
  obtain ⟨w', hw', hwb', hwe'⟩ := hDs
  have hw'e : w' = binaryWatch lit := by rw [← binaryWatch_watchLit w' hwb', hwe']
  have hne' : watchLit w ≠ lit := Ne.symm hne
  rw [hT, ite_eq_right hne', hw'e] at hw'
  obtain ⟨A', B', e1, e2⟩ := erase_decomp hw'
  obtain ⟨F, St, H, hsh, hact, hfx⟩ := eliminateBinary_shape s lit (watchLit w)
  rw [hsh]
  let W' := (s.watches.modify (watchLit w).toNat (removeFromVector · (binaryWatch lit))).modify lit.toNat (fun _ => (⟨Y⟩ : WVec))
  have hW'l : ∀ l : Lit, (({ s with watches := W' } : Solver).watchesOf l) =
      if l = lit then ⟨Y⟩ else if l = watchLit w then removeFromVector (s.watchesOf (watchLit w)) (binaryWatch lit)
      else s.watchesOf l := by
    intro l
    have h1 := modifyWatches_watchesOf (s.modifyWatches (watchLit w) (removeFromVector · (binaryWatch lit))) lit
      (fun _ => (⟨Y⟩ : WVec)) (by rw [modifyWatches_size]; exact hl) l
    have h2 := modifyWatches_watchesOf s (watchLit w) (removeFromVector · (binaryWatch lit)) hol
    show ((s.modifyWatches (watchLit w) (removeFromVector · (binaryWatch lit))).modifyWatches lit (fun _ => (⟨Y⟩ : WVec))).watchesOf l = _
    rw [h1]
    split
    · rfl
    · rw [h2]
  have D1 : DI Φ S P conn { (VS s lit X) with watches := W' } := by
    apply D.elimBinSat (a := lit) (b := watchLit w) W'
      (by show W'.size = (s.modifyWatches lit _).watches.size; rw [modifyWatches_size]; simp [W'])
      hvl hvo hne (A := A) (B := B) (A' := A') (B' := B')
    · rw [hT, ite_eq_left rfl]; show X.toList = _; rw [hX, binaryWatch_watchLit w hb]
    · rw [hT, ite_eq_right hne']; exact e1
    · show (({ s with watches := W' } : Solver).watchesOf lit).data.toList = _
      rw [hW'l, ite_eq_left rfl]; exact hY
    · show (({ s with watches := W' } : Solver).watchesOf (watchLit w)).data.toList = _
      rw [hW'l, ite_eq_right hne', ite_eq_left rfl, removeFromVector_spec]; exact e2
    · intro l h1 h2
      show ({ s with watches := W' } : Solver).watchesOf l = (VS s lit X).watchesOf l
      rw [hW'l, ite_eq_right h1, ite_eq_right h2, hT, ite_eq_right h1]
    · exact Or.inr ht
  have D2 := (D1.flagsStats F St hact hfx).schedule H
  refine ⟨D2, ?_, ⟨rfl, rfl, rfl, rfl, rfl, hact, hfx, by simp, rfl, id⟩⟩
  show (s.modifyWatches (watchLit w) (removeFromVector · (binaryWatch lit))).watchesOf lit = _
  rw [modifyWatches_watchesOf s _ _ hol, ite_eq_right (Ne.symm hne')]

/-- Dropping the watch of a garbage clause from the virtual watch list of `lit`. -/
theorem occ_dropGarbage {S : Solver → Prop} {P : Nat} {conn : Bool} {lit : Lit} {s : Solver} {X Y : Array UInt32}
    {A B : List UInt32} {w : UInt32} (D : DI Φ S P conn (VS s lit X)) (hX : X.toList = A ++ w :: B)
    (hY : Y.toList = A ++ B) (hb : watchIsBinary w = false) (hg : s.arena.garbage (watchRef w) = true)
    (hl : lit.toNat < s.watches.size) : DI Φ S P conn (VS s lit Y) := by
  have hT := VS_watchesOf X hl
  have hT' := VS_watchesOf Y hl
  have hsub : ∀ l v, v ∈ ((VS s lit Y).watchesOf l).data.toList → v ∈ ((VS s lit X).watchesOf l).data.toList := by
    intro l v hv
    rw [hT'] at hv; rw [hT]
    split at hv
    · rw [ite_eq_left (by assumption)]; show v ∈ X.toList; have : v ∈ Y.toList := hv; rw [hY] at this; rw [hX]
      simp at this ⊢
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rw [ite_eq_right (by assumption)]; exact hv
  have hD := D.setWatches (VS s lit Y).watches ?_ ?_ ?_ ?_
  · exact hD
  · show (s.watches.modify lit.toNat (fun _ => (⟨Y⟩ : WVec))).map binOnly = (s.watches.modify lit.toNat (fun _ => (⟨X⟩ : WVec))).map binOnly
    apply Array.ext (by simp)
    intro k h1 h2
    rw [Array.getElem_map, Array.getElem_map, Array.getElem_modify, Array.getElem_modify]
    split
    · unfold binOnly; congr 1; apply Array.ext'; simp [hX, hY, List.filter_append, hb]
    · rfl
  · intro l hl' v hv hvb
    exact D.occ l hl' v (hsub l v hv) hvb
  · intro l hl'
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    have h1 := hsub l v hv
    rw [D.hiw l hl'] at h1
    simp at h1
  · intro hc r hr hred x hx
    have hm := D.conn hc r hr hred x hx
    show largeWatch r ∈ ((VS s lit Y).watchesOf x).data.toList
    rw [hT'] ; rw [hT] at hm
    split
    · rename_i e
      rw [ite_eq_left e] at hm
      have hm' : largeWatch r ∈ X.toList := hm
      rw [hX] at hm'
      show largeWatch r ∈ Y.toList
      rw [hY]
      simp at hm' ⊢
      rcases hm' with h | h | h
      · exact Or.inl h
      · exfalso
        have hr' := hr.2
        have e2 : watchRef w = r := by rw [← h]; exact watchRef_largeWatch r (ref_lt_of_mem D.lay hr.1)
        have : (VS s lit X).arena.garbage r = true := by rw [← e2]; exact hg
        rw [this] at hr'; simp at hr'
      · exact Or.inr h
    · rename_i e
      rw [ite_eq_right e] at hm; exact hm

theorem wvec_drop_cons (ws : WVec) {p : Nat} (hp : p < ws.size) :
    ws.data.toList.drop p = ws[p] :: ws.data.toList.drop (p + 1) := by
  rw [List.drop_eq_getElem_cons (by show p < ws.data.toList.length; rw [Array.length_toList]; exact hp)]
  congr 1

theorem push_extract (out : Array UInt32) (ws : WVec) {p : Nat} (hp : p < ws.size) :
    out.push ws[p] ++ ws.data.extract (p + 1) ws.size = out ++ ws.data.extract p ws.size := by
  apply Array.ext'
  rw [Array.toList_append, Array.toList_append, Array.toList_push, extract_wvec, extract_wvec,
    wvec_drop_cons ws hp]
  simp

theorem take_succ_wvec (ws : WVec) {p : Nat} (hp : p < ws.size) :
    ws.data.toList.take (p + 1) = ws.data.toList.take p ++ [ws[p]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by show p < ws.data.toList.length; rw [Array.length_toList]; exact hp)]
  simp
  rfl

theorem occLoop_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {lit : Lit} {clslim : Nat} {ws : WVec} :
    ∀ m p out res s, ws.size - p = m → DI Φ S P conn (VS s lit (out ++ ws.data.extract p ws.size)) →
      s.watchesOf lit = ws → out.toList.Sublist (ws.data.toList.take p) → p ≤ ws.size → lit.toNat < s.watches.size →
      DI Φ S P conn (VS (occLoop lit clslim ws p out res s).2.2.2 lit
          ((occLoop lit clslim ws p out res s).2.2.1 ++ ws.data.extract (occLoop lit clslim ws p out res s).2.1 ws.size)) ∧
      (occLoop lit clslim ws p out res s).2.2.2.watchesOf lit = ws ∧
      (occLoop lit clslim ws p out res s).2.2.1.toList.Sublist (ws.data.toList.take (occLoop lit clslim ws p out res s).2.1) ∧
      (occLoop lit clslim ws p out res s).2.1 ≤ ws.size ∧ OF s (occLoop lit clslim ws p out res s).2.2.2 := by
  intro m
  induction m with
  | zero =>
    intro p out res s hm D hws hsub hp hl
    rw [occLoop, dite_eq_right (by omega)]
    exact ⟨D, hws, hsub, hp, OF.refl s⟩
  | succ m ih =>
    intro p out res s hm D hws hsub hp' hl
    have hp : p < ws.size := by omega
    have hc : s.Core := core_congr (t := s) (v := dsh (VS s lit (out ++ ws.data.extract p ws.size))) rfl rfl D.shd.inv.core
    have hX : (out ++ ws.data.extract p ws.size).toList = out.toList ++ ws[p] :: ws.data.toList.drop (p + 1) := by
      rw [Array.toList_append, extract_wvec, wvec_drop_cons ws hp]
    have hY : (out ++ ws.data.extract (p + 1) ws.size).toList = out.toList ++ ws.data.toList.drop (p + 1) := by
      rw [Array.toList_append, extract_wvec]
    have hsub' : out.toList.Sublist (ws.data.toList.take (p + 1)) := by
      rw [take_succ_wvec ws hp]; exact hsub.trans (List.sublist_append_left _ _)
    have hsubp : (out.push ws[p]).toList.Sublist (ws.data.toList.take (p + 1)) := by
      rw [take_succ_wvec ws hp, Array.toList_push]; exact hsub.append (List.Sublist.refl _)
    have next : ∀ out' s', DI Φ S P conn (VS s' lit (out' ++ ws.data.extract (p + 1) ws.size)) →
        s'.watchesOf lit = ws → out'.toList.Sublist (ws.data.toList.take (p + 1)) → OF s s' → ∀ res',
        DI Φ S P conn (VS (occLoop lit clslim ws (p + 1) out' res' s').2.2.2 lit
          ((occLoop lit clslim ws (p + 1) out' res' s').2.2.1 ++
            ws.data.extract (occLoop lit clslim ws (p + 1) out' res' s').2.1 ws.size)) ∧
        (occLoop lit clslim ws (p + 1) out' res' s').2.2.2.watchesOf lit = ws ∧
        (occLoop lit clslim ws (p + 1) out' res' s').2.2.1.toList.Sublist
          (ws.data.toList.take (occLoop lit clslim ws (p + 1) out' res' s').2.1) ∧
        (occLoop lit clslim ws (p + 1) out' res' s').2.1 ≤ ws.size ∧ OF s (occLoop lit clslim ws (p + 1) out' res' s').2.2.2 := by
      intro out' s' D' hws' hs' hF res'
      obtain ⟨a, b, c, d, e⟩ := ih (p + 1) out' res' s' (by omega) D' hws' hs' (by omega) (by rw [hF.wsize]; exact hl)
      exact ⟨a, b, c, d, hF.trans e⟩
    rw [occLoop, dite_eq_left hp]
    dsimp only
    split
    · rename_i hb
      split
      · rename_i hv
        obtain ⟨D1, hw1, F1⟩ := occ_binSat D hX hY hb ((vpos_val hc _).mp hv) hl
        exact next _ _ D1 (by rw [hw1]; exact hws) hsub' F1 _
      · exact next _ _ (by rw [push_extract out ws hp]; exact D) hws hsubp (OF.refl s) _
    · rename_i hb
      have hb' : watchIsBinary ws[p] = false := by simpa using hb
      split
      · rename_i hg
        exact next _ _ (occ_dropGarbage D hX hY hb' hg hl) hws hsub' (OF.refl s) _
      · split
        · exact ⟨by rw [push_extract out ws hp]; exact D, hws, hsubp, by show p + 1 ≤ ws.size; omega, OF.refl s⟩
        · exact next _ _ (by rw [push_extract out ws hp]; exact D) hws hsubp (OF.refl s) _

/-- The `outOfResources` flag is not part of the invariant. -/
theorem DI.outOfResources {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) (b : Bool) :
    DI Φ S P conn { t with outOfResources := b } := by
  have hf : SFr ({ dsh t with outOfResources := b } : Solver) (dsh t) := by sf_rfl
  exact ⟨hf.searchInv h.shd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db, h.act,
    h.ract, h.conn, h.good, h.red, h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.li, h.fr, h.taut, h.btaut, h.rclr⟩

/-- `occurrences_literal` keeps the invariant of dense mode. -/
theorem occurrencesLiteral_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {lit : Lit}
    (hv : s.ValidLit lit) (upd : Bool) :
    DI Φ S P conn (s.occurrencesLiteral lit upd).2.2 ∧ OF s (s.occurrencesLiteral lit upd).2.2 := by
  have hl := D.watchesSize' hv
  have hws : (⟨(s.watchesOf lit).data⟩ : WVec) = s.watchesOf lit := rfl
  have D0 : DI Φ S P conn (VS s lit (#[] ++ (s.watchesOf lit).data.extract 0 (s.watchesOf lit).size)) := by
    have e : (#[] : Array UInt32) ++ (s.watchesOf lit).data.extract 0 (s.watchesOf lit).size = (s.watchesOf lit).data := by
      apply Array.ext'; rw [Array.toList_append, extract_wvec]; simp
    rw [e]
    unfold VS
    rw [hws, modifyWatches_self s lit hl]
    exact D
  have R := occLoop_spec (Φ := Φ) (S := S) (P := P) (conn := conn) (clslim := s.options.eliminateclslim) _ 0 #[] 0 s rfl D0 rfl
    (by simp) (Nat.zero_le _) hl
  unfold occurrencesLiteral
  dsimp only
  split
  · exact ⟨D.outOfResources true, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩
  generalize occLoop lit s.options.eliminateclslim (s.watchesOf lit) 0 #[] 0 s = r at R ⊢
  obtain ⟨r1, p', out', s'⟩ := r
  obtain ⟨R1, R2, R3, R4, R5⟩ := R
  dsimp only at R1 R2 R3 R4 R5
  have hfin : DI Φ S P conn (if (out'.size != p') = true then
      s'.modifyWatches lit (fun _ => ⟨out' ++ (s.watchesOf lit).data.extract p' (s.watchesOf lit).size⟩) else s') ∧
      OF s (if (out'.size != p') = true then
      s'.modifyWatches lit (fun _ => ⟨out' ++ (s.watchesOf lit).data.extract p' (s.watchesOf lit).size⟩) else s') := by
    split
    · exact ⟨R1, R5.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [modifyWatches_size], rfl, id⟩⟩
    · rename_i hc
      have hc' : out'.size = p' := by simpa using hc
      have hsz : (s.watchesOf lit).size = (s.watchesOf lit).data.size := rfl
      have heq : out'.toList = (s.watchesOf lit).data.toList.take p' :=
        R3.eq_of_length (by simp [List.length_take]; omega)
      have e : out' ++ (s.watchesOf lit).data.extract p' (s.watchesOf lit).size = (s.watchesOf lit).data := by
        apply Array.ext'; rw [Array.toList_append, extract_wvec, heq, List.take_append_drop]
      refine ⟨?_, R5⟩
      have hl' : lit.toNat < s'.watches.size := by rw [R5.wsize]; exact hl
      have := R1
      unfold VS at this
      rw [e, hws, ← R2, modifyWatches_self s' lit hl'] at this
      exact this
  split <;> exact hfin

/-- The counts and the flushed watches of `occurrences_literal`. -/
theorem occLoop_facts {lit : Lit} {clslim : Nat} {ws : WVec} (hsz : ws.size < 2 ^ 32) :
    ∀ m p (out : Array UInt32) (res : UInt32) (s : Solver), ws.size - p = m → p ≤ ws.size → res.toNat = out.size →
      out.size ≤ p → (∀ w ∈ out.toList, watchIsBinary w = false → s.arena.garbage (watchRef w) = false) →
      (∀ w ∈ (occLoop lit clslim ws p out res s).2.2.1.toList, watchIsBinary w = false →
        (occLoop lit clslim ws p out res s).2.2.2.arena.garbage (watchRef w) = false) ∧
      (∀ n, (occLoop lit clslim ws p out res s).1 = some n →
        n.toNat = (occLoop lit clslim ws p out res s).2.2.1.size ∧ (occLoop lit clslim ws p out res s).2.1 = ws.size) ∧
      (occLoop lit clslim ws p out res s).2.2.2.arena = s.arena ∧
      ∀ l : Lit, l ≠ lit → (¬ ∃ w ∈ ws.data.toList, watchIsBinary w = true ∧ watchLit w = l) →
        (occLoop lit clslim ws p out res s).2.2.2.watchesOf l = s.watchesOf l := by
  intro m
  induction m with
  | zero =>
    intro p out res s hm hpl hr hop hg
    rw [occLoop, dite_eq_right (by omega)]
    exact ⟨hg, fun n hn => by cases hn; exact ⟨hr, by show p = ws.size; omega⟩, rfl, fun _ _ _ => rfl⟩
  | succ m ih =>
    intro p out res s hm hpl hr hop hg
    have hp : p < ws.size := by omega
    have hmem : ws[p] ∈ ws.data.toList := wvec_mem hp
    have hinc : (res + 1).toNat = (out.push ws[p]).size := by
      rw [UInt32.toNat_add, hr]; simp; omega
    rw [occLoop, dite_eq_left hp]
    dsimp only
    split
    · rename_i hb
      split
      · -- a satisfied binary clause is removed
        obtain ⟨F, St, H, hsh, -, -⟩ := eliminateBinary_shape s lit (watchLit ws[p])
        have ha : (s.eliminateBinary lit (watchLit ws[p])).arena = s.arena := by rw [hsh]
        obtain ⟨a1, a2, a3, a4⟩ := ih (p + 1) out res _ (by omega) (by omega) hr (by omega)
          (fun w hw hb' => by rw [ha]; exact hg w hw hb')
        refine ⟨a1, a2, a3.trans ha, fun l hl hn => ?_⟩
        rw [a4 l hl hn, hsh]
        show (s.watches.modify (watchLit ws[p]).toNat _)[l.toNat]! = s.watches[l.toNat]!
        have hne : (watchLit ws[p]).toNat ≠ l.toNat := fun e => hn ⟨ws[p], hmem, hb, UInt32.toNat_inj.mp e⟩
        by_cases hl' : l.toNat < s.watches.size
        · rw [getElem!_pos (s.watches.modify (watchLit ws[p]).toNat (removeFromVector · (binaryWatch lit))) l.toNat
            (by simpa using hl'), getElem!_pos s.watches l.toNat hl', Array.getElem_modify,
            ite_eq_right (fun e => hne e)]
        · rw [getElem!_neg (s.watches.modify (watchLit ws[p]).toNat (removeFromVector · (binaryWatch lit))) l.toNat
            (by simpa using hl'), getElem!_neg s.watches l.toNat hl']
      · obtain ⟨a1, a2, a3, a4⟩ := ih (p + 1) (out.push ws[p]) (res + 1) s (by omega) (by omega) hinc (by simp; omega)
          (fun w hw hb' => by
            rw [Array.toList_push] at hw
            rcases List.mem_append.mp hw with hw | hw
            · exact hg w hw hb'
            · simp at hw; subst hw; rw [hb] at hb'; simp at hb')
        exact ⟨a1, a2, a3, a4⟩
    · rename_i hb
      have hb' : watchIsBinary ws[p] = false := by simpa using hb
      split
      · obtain ⟨a1, a2, a3, a4⟩ := ih (p + 1) out res s (by omega) (by omega) hr (by omega) hg
        exact ⟨a1, a2, a3, a4⟩
      · rename_i hgf
        have hgf' : s.arena.garbage (watchRef ws[p]) = false := by simpa using hgf
        have hg' : ∀ w ∈ (out.push ws[p]).toList, watchIsBinary w = false → s.arena.garbage (watchRef w) = false := by
          intro w hw hbw
          rw [Array.toList_push] at hw
          rcases List.mem_append.mp hw with hw | hw
          · exact hg w hw hbw
          · simp at hw; subst hw; exact hgf'
        split
        · exact ⟨hg', fun n hn => absurd hn (by simp), rfl, fun _ _ _ => rfl⟩
        · obtain ⟨a1, a2, a3, a4⟩ := ih (p + 1) (out.push ws[p]) (res + 1) s (by omega) (by omega) hinc (by simp; omega) hg'
          exact ⟨a1, a2, a3, a4⟩

/-- The counts of `occurrences_literal` and the lists it changes. -/
theorem occurrencesLiteral_facts {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {lit : Lit}
    (hv : s.ValidLit lit) (upd : Bool) :
    ((s.occurrencesLiteral lit upd).1 ≠ UINT_MAX →
      (∀ w ∈ ((s.occurrencesLiteral lit upd).2.2.watchesOf lit).data.toList, watchIsBinary w = false →
        (s.occurrencesLiteral lit upd).2.2.arena.garbage (watchRef w) = false) ∧
      (s.occurrencesLiteral lit upd).1.toNat = ((s.occurrencesLiteral lit upd).2.2.watchesOf lit).size) ∧
    ∀ l : Lit, l ≠ lit → (¬ ∃ w ∈ (s.watchesOf lit).data.toList, watchIsBinary w = true ∧ watchLit w = l) →
      (s.occurrencesLiteral lit upd).2.2.watchesOf l = s.watchesOf l := by
  have hl := D.watchesSize' hv
  have hws : (⟨(s.watchesOf lit).data⟩ : WVec) = s.watchesOf lit := rfl
  have D0 : DI Φ S P conn (VS s lit (#[] ++ (s.watchesOf lit).data.extract 0 (s.watchesOf lit).size)) := by
    have e : (#[] : Array UInt32) ++ (s.watchesOf lit).data.extract 0 (s.watchesOf lit).size = (s.watchesOf lit).data := by
      apply Array.ext'; rw [Array.toList_append, extract_wvec]; simp
    rw [e]
    unfold VS
    rw [hws, modifyWatches_self s lit hl]
    exact D
  have R := occLoop_spec (Φ := Φ) (S := S) (P := P) (conn := conn) (clslim := s.options.eliminateclslim) _ 0 #[] 0 s rfl D0 rfl
    (by simp) (Nat.zero_le _) hl
  unfold occurrencesLiteral
  dsimp only
  split
  · exact ⟨fun h => absurd rfl h, fun _ _ _ => rfl⟩
  rename_i hsz
  have F := occLoop_facts (lit := lit) (clslim := s.options.eliminateclslim) (ws := s.watchesOf lit) (by omega)
    _ 0 #[] 0 s rfl (Nat.zero_le _) rfl (Nat.le_refl _) (fun w hw => by simp at hw)
  generalize occLoop lit s.options.eliminateclslim (s.watchesOf lit) 0 #[] 0 s = r at R F ⊢
  obtain ⟨r1, p', out', s'⟩ := r
  obtain ⟨R1, R2, R3, R4, R5⟩ := R
  obtain ⟨F1, F2, F3, F4⟩ := F
  dsimp only at R1 R2 R3 R4 R5 F1 F2 F3 F4
  have hl' : lit.toNat < s'.watches.size := by rw [R5.wsize]; exact hl
  have hsz' : (s.watchesOf lit).size = (s.watchesOf lit).data.size := rfl
  cases r1 with
  | none =>
    refine ⟨fun h => absurd rfl h, fun l hne hn => ?_⟩
    dsimp only
    split
    · rw [modifyWatches_watchesOf s' lit _ hl', ite_eq_right hne]; exact F4 l hne hn
    · exact F4 l hne hn
  | some n =>
    obtain ⟨hn1, hp'⟩ := F2 n rfl
    have hext : ((s.watchesOf lit).data.extract p' (s.watchesOf lit).size).toList = [] := by
      rw [extract_wvec, hp']; exact List.drop_eq_nil_of_le (by simp; omega)
    dsimp only
    split
    · rename_i hc
      refine ⟨fun _ => ⟨fun w hw hb => ?_, ?_⟩, fun l hne hn => ?_⟩
      · rw [modifyWatches_watchesOf s' lit _ hl', ite_eq_left rfl] at hw
        have hw' : w ∈ out'.toList := by
          have : w ∈ (out' ++ (s.watchesOf lit).data.extract p' (s.watchesOf lit).size).toList := hw
          rw [Array.toList_append, hext, List.append_nil] at this; exact this
        exact F1 w hw' hb
      · rw [modifyWatches_watchesOf s' lit _ hl', ite_eq_left rfl, hn1]
        show out'.size = (out' ++ (s.watchesOf lit).data.extract p' (s.watchesOf lit).size).size
        rw [← Array.length_toList, ← Array.length_toList, Array.toList_append, hext, List.append_nil]
      · rw [modifyWatches_watchesOf s' lit _ hl', ite_eq_right hne]; exact F4 l hne hn
    · rename_i hc
      have hc' : out'.size = p' := by simpa using hc
      have heq : out'.toList = (s.watchesOf lit).data.toList := by
        rw [R3.eq_of_length (by simp [List.length_take]; omega), List.take_of_length_le (by simp; omega)]
      refine ⟨fun _ => ⟨fun w hw hb => ?_, ?_⟩, fun l hne hn => F4 l hne hn⟩
      · rw [R2, ← heq] at hw; exact F1 w hw hb
      · rw [hn1, R2, hc', hp']

end Occ

end Solver
end LeanKissat
