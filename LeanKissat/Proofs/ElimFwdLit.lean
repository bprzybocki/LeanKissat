import LeanKissat.Proofs.ElimFwdFrame

/-!
# Forward subsumption: the checks of one literal (`forward_literal`)

With the non-false literals of the candidate `c` marked, the watches of a literal are scanned for a
clause (binary or connected large) whose literals are all marked or false (`FSub`: `c` is subsumed)
or all but one, whose negation is marked (`FStr r`: `r` can be removed from `c`). The witnesses are
clauses of the database other than `c` (which is not connected).
-/

namespace LeanKissat
namespace Solver

section Lit
variable {Φ : (Nat → Bool) → Prop}

/-- The literal `y` is marked. -/
def Mk (m : ByteArray) (y : Lit) : Prop := m.get! y.toNat ≠ 0

theorem mk_iff (m : ByteArray) (y : Lit) : (m.get! y.toNat != 0) = true ↔ Mk m y := by
  unfold Mk; simp

/-- `D` is a clause of the database of `s` other than `c`. -/
def FInW (s : Solver) (c : Ref) (D : List Lit) : Prop :=
  (∃ a b, DBin s a b ∧ D = [a, b]) ∨ (∃ d, d ≠ c ∧ s.LiveRef d ∧ s.arena.redundant d = false ∧ D = s.clauseL d)

/-- `c` is subsumed: a database clause other than `c` has only marked or false literals. -/
def FSub (s : Solver) (c : Ref) (m : ByteArray) : Prop :=
  ∃ D, FInW s c D ∧ ∀ y ∈ D, Mk m y ∨ s.IsFalse y

/-- The marked literal `r` can be removed: a database clause other than `c` has `¬r` and otherwise
  only marked or false literals. -/
def FStr (s : Solver) (c : Ref) (m : ByteArray) (r : Lit) : Prop :=
  Mk m r ∧ ∃ D, FInW s c D ∧ NOT r ∈ D ∧ ∀ y ∈ D, y = NOT r ∨ Mk m y ∨ s.IsFalse y

/-! ### `fwdScan` -/

/-- The meaning of the result of the scan of `d`. -/
def FSR (s : Solver) (m : ByteArray) (d : Ref) : Option (Bool × Lit) → Prop
  | none => ∃ y ∈ s.clauseL d, s.IsTrue y
  | some (true, _) => ∀ y ∈ s.clauseL d, Mk m y ∨ s.IsFalse y
  | some (false, r) => r = INVALID_LIT ∨ (Mk m r ∧ NOT r ∈ s.clauseL d ∧
      ∀ y ∈ s.clauseL d, y = NOT r ∨ Mk m y ∨ s.IsFalse y)

theorem lit_mem_clauseL' {s : Solver} {d : Ref} {k : Nat} (hk : k < (s.arena.size d).toNat) :
    s.arena.lit d k ∈ s.clauseL d := by
  unfold clauseL; exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩

theorem fwdScan_spec (s : Solver) (hc : s.Core) (m : ByteArray) (d : Ref) : ∀ (i : Nat) (subsume : Bool) (cand : Lit),
    ((subsume = true ∧ cand = INVALID_LIT ∧
        ∀ k, k < i → k < (s.arena.size d).toNat → Mk m (s.arena.lit d k) ∨ s.IsFalse (s.arena.lit d k)) ∨
      (subsume = false ∧ Mk m cand ∧ NOT cand ∈ s.clauseL d ∧
        ∀ k, k < i → k < (s.arena.size d).toNat →
          s.arena.lit d k = NOT cand ∨ Mk m (s.arena.lit d k) ∨ s.IsFalse (s.arena.lit d k))) →
    FSR s m d (s.fwdScan m d i subsume cand) := by
  intro i subsume cand
  fun_induction s.fwdScan m d i subsume cand with
  | case1 i subsume cand hi other hm ih =>
    intro hI
    apply ih
    have hmk : Mk m other := (mk_iff m other).mp hm
    rcases hI with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · refine Or.inl ⟨h1, h2, fun k hk hks => ?_⟩
      by_cases e : k = i
      · subst e; exact Or.inl hmk
      · exact h3 k (by omega) hks
    · refine Or.inr ⟨h1, h2, h3, fun k hk hks => ?_⟩
      by_cases e : k = i
      · subst e; exact Or.inr (Or.inl hmk)
      · exact h4 k (by omega) hks
  | case2 i subsume cand hi other hm v hv ih =>
    intro hI
    apply ih
    have hf : s.IsFalse other := (vNeg_value hc other).mp hv
    rcases hI with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · refine Or.inl ⟨h1, h2, fun k hk hks => ?_⟩
      by_cases e : k = i
      · subst e; exact Or.inr hf
      · exact h3 k (by omega) hks
    · refine Or.inr ⟨h1, h2, h3, fun k hk hks => ?_⟩
      by_cases e : k = i
      · subst e; exact Or.inr (Or.inr hf)
      · exact h4 k (by omega) hks
  | case3 i subsume cand hi other hm v hv hp =>
    intro _
    exact ⟨other, lit_mem_clauseL' hi, (vPos_value hc other).mp hp⟩
  | case4 i subsume cand hi other hm v hv hp hs =>
    intro _
    exact Or.inl rfl
  | case5 i subsume cand hi other hm v hv hp hs notOther hn =>
    intro hI
    rcases hI with ⟨-, h2, -⟩ | ⟨h1, -⟩
    · exact Or.inl h2
    · simp at hs; rw [h1] at hs; simp at hs
  | case6 i subsume cand hi other hm v hv hp hs notOther hn ih =>
    intro hI
    apply ih
    have hsub : subsume = true := by simpa using hs
    have hmn : Mk m notOther := by
      unfold Mk; intro e; apply hn; rw [e]; rfl
    have hother : NOT notOther = other := NOT_NOT other
    rcases hI with ⟨-, -, h3⟩ | ⟨h1, -⟩
    · refine Or.inr ⟨rfl, hmn, by rw [hother]; exact lit_mem_clauseL' hi, fun k hk hks => ?_⟩
      by_cases e : k = i
      · subst e; exact Or.inl hother.symm
      · rcases h3 k (by omega) hks with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · rw [h1] at hsub; simp at hsub
  | case7 i subsume cand hi =>
    intro hI
    rcases hI with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · subst h1
      intro y hy
      obtain ⟨k, hk, rfl⟩ := mem_clauseL_iff.mp hy
      exact h3 k (by omega) hk
    · subst h1
      refine Or.inr ⟨h2, h3, fun y hy => ?_⟩
      obtain ⟨k, hk, rfl⟩ := mem_clauseL_iff.mp hy
      exact h4 k (by omega) hk

/-! ### `fwdLoop` -/

/-- The result of the watch loop of `forward_literal` from the state `s`. -/
structure FwLOut (s : Solver) (c : Ref) (ws : WVec) (R : Bool × Lit × Nat × Array UInt32 × UInt64 × UInt64 × Solver) :
    Prop where
  st : R.2.2.2.2.2.2 = s ∨ ∃ d, R.2.2.2.2.2.2 = s.markClauseAsGarbage d ∧ Watched s d ∧ ∃ y ∈ s.clauseL d, s.IsTrue y
  pos : R.2.2.1 ≤ ws.size
  bin : R.2.2.2.1.toList.filter watchIsBinary = (ws.data.toList.take R.2.2.1).filter watchIsBinary
  sub : ∀ w ∈ R.2.2.2.1.toList, w ∈ ws.data.toList
  subsumed : R.1 = true → FSub s c s.marks
  str : R.2.1 = INVALID_LIT ∨ FStr s c s.marks R.2.1

theorem wvec_list_get (ws : WVec) {p : Nat} (hp : p < ws.size) :
    ws.data.toList[p]'(by rw [Array.length_toList]; exact hp) = ws[p] := by
  exact Array.getElem_toList _

theorem take_push_bin (ws : WVec) {p : Nat} (hp : p < ws.size) (out : Array UInt32)
    (h : out.toList.filter watchIsBinary = (ws.data.toList.take p).filter watchIsBinary) :
    (out.push ws[p]).toList.filter watchIsBinary = (ws.data.toList.take (p + 1)).filter watchIsBinary := by
  rw [filter_take_succ _ (by rw [Array.length_toList]; exact hp), Array.toList_push, List.filter_append, h, wvec_list_get ws hp]

theorem take_skip_large (ws : WVec) {p : Nat} (hp : p < ws.size) (out : Array UInt32) (hb : watchIsBinary ws[p] = false)
    (h : out.toList.filter watchIsBinary = (ws.data.toList.take p).filter watchIsBinary) :
    out.toList.filter watchIsBinary = (ws.data.toList.take (p + 1)).filter watchIsBinary := by
  rw [filter_take_succ _ (by rw [Array.length_toList]; exact hp), h, wvec_list_get ws hp]
  simp [hb]

theorem fwdLoop_spec {S : Solver → Prop} {P : Nat} {s : Solver} (D : DI Φ S P false s) {c : Ref}
    (hcw : ¬ Watched s c) {lit : Lit} (hl : lit.toNat < 2 * s.vars.toNat) {binaries : Bool}
    (hlit : binaries = true → Mk s.marks lit) {ws : WVec} (hws : ws = s.watchesOf lit) :
    ∀ (p : Nat) (out : Array UInt32) (remove : Lit) (steps checks : UInt64), p ≤ ws.size →
      out.toList.filter watchIsBinary = (ws.data.toList.take p).filter watchIsBinary →
      (∀ w ∈ out.toList, w ∈ ws.data.toList) → (remove = INVALID_LIT ∨ FStr s c s.marks remove) →
      FwLOut s c ws (fwdLoop binaries ws p out remove steps checks s) := by
  have hcore : s.Core := D.core
  intro p out remove steps checks
  fun_induction fwdLoop binaries ws p out remove steps checks s with
  | case1 p out remove steps checks hp w hb out' hnb ih =>
    intro h0 h1 h2 h3
    exact ih (by omega) (take_push_bin ws hp out h1) (fun x hx => by
      simp only [out', Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h2 x hx
      · exact wvec_mem hp) h3
  | case2 p out remove steps checks hp w hb out' hnb other hm =>
    intro h0 h1 h2 h3
    have hbin : binaries = true := by simpa using hnb
    refine ⟨Or.inl rfl, hp, take_push_bin ws hp out h1, fun x hx => ?_, fun _ => ?_, h3⟩
    · simp only [out', Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h2 x hx
      · exact wvec_mem hp
    · refine ⟨[lit, other], Or.inl ⟨lit, other, ⟨ws[p], by rw [← hws]; exact wvec_mem hp, hb, rfl⟩, rfl⟩,
        fun y hy => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact Or.inl (hlit hbin)
      · exact Or.inl ((mk_iff _ _).mp hm)
  | case3 p out remove steps checks hp w hb out' hnb other hm notOther hn =>
    intro h0 h1 h2 h3
    have hbin : binaries = true := by simpa using hnb
    refine ⟨Or.inl rfl, hp, take_push_bin ws hp out h1, fun x hx => ?_, fun e => by simp at e, Or.inr ?_⟩
    · simp only [out', Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h2 x hx
      · exact wvec_mem hp
    · have hno : NOT notOther = other := NOT_NOT other
      refine ⟨(mk_iff _ _).mp hn, [lit, other],
        Or.inl ⟨lit, other, ⟨ws[p], by rw [← hws]; exact wvec_mem hp, hb, rfl⟩, rfl⟩, by rw [hno]; simp, fun y hy => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact Or.inr (Or.inl (hlit hbin))
      · exact Or.inl hno.symm
  | case4 p out remove steps checks hp w hb out' hnb other hm notOther hn ih =>
    intro h0 h1 h2 h3
    exact ih (by omega) (take_push_bin ws hp out h1) (fun x hx => by
      simp only [out', Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h2 x hx
      · exact wvec_mem hp) h3
  | case5 p out remove steps checks hp w hb d steps' hg ih =>
    intro h0 h1 h2 h3
    exact ih (by omega) (take_skip_large ws hp out (by simpa using hb) h1) h2 h3
  | case6 p out remove steps checks hp w hb d steps' hg checks' hsc =>
    intro h0 h1 h2 h3
    have hw : ws[p] ∈ (s.watchesOf lit).data.toList := by rw [← hws]; exact wvec_mem hp
    have hFS := fwdScan_spec s hcore s.marks d 0 true INVALID_LIT (Or.inl ⟨rfl, rfl, fun k hk => absurd hk (by omega)⟩)
    rw [hsc] at hFS
    refine ⟨Or.inr ⟨d, rfl, ⟨lit, ws[p], hw, by simpa using hb, rfl⟩, hFS⟩, hp,
      take_skip_large ws hp out (by simpa using hb) h1, h2, fun e => by simp at e, h3⟩
  | case7 p out remove steps checks hp w hb d steps' hg checks' x hsc =>
    intro h0 h1 h2 h3
    have hw : ws[p] ∈ (s.watchesOf lit).data.toList := by rw [← hws]; exact wvec_mem hp
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨o1, o2, -⟩ := D.occ lit hl ws[p] hw hb'
    have hFS := fwdScan_spec s hcore s.marks d 0 true INVALID_LIT (Or.inl ⟨rfl, rfl, fun k hk => absurd hk (by omega)⟩)
    rw [hsc] at hFS
    have hne : d ≠ c := fun e => hcw ⟨lit, ws[p], hw, hb', e⟩
    refine ⟨Or.inl rfl, hp, take_push_bin ws hp out h1, fun y hy => ?_, fun _ => ?_, h3⟩
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h2 y hy
      · exact wvec_mem hp
    · exact ⟨s.clauseL d, Or.inr ⟨d, hne, ⟨o1, by simpa using hg⟩, o2, rfl⟩, hFS⟩
  | case8 p out remove steps checks hp w hb d steps' hg checks' cand hsc remove' ih =>
    intro h0 h1 h2 h3
    have hw : ws[p] ∈ (s.watchesOf lit).data.toList := by rw [← hws]; exact wvec_mem hp
    have hb' : watchIsBinary ws[p] = false := by simpa using hb
    obtain ⟨o1, o2, -⟩ := D.occ lit hl ws[p] hw hb'
    have hFS := fwdScan_spec s hcore s.marks d 0 true INVALID_LIT (Or.inl ⟨rfl, rfl, fun k hk => absurd hk (by omega)⟩)
    rw [hsc] at hFS
    have hne : d ≠ c := fun e => hcw ⟨lit, ws[p], hw, hb', e⟩
    apply ih (by omega) (take_push_bin ws hp out h1) (fun y hy => by
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h2 y hy
      · exact wvec_mem hp)
    show (if cand != INVALID_LIT then cand else remove) = INVALID_LIT ∨
      FStr s c s.marks (if cand != INVALID_LIT then cand else remove)
    split
    · rename_i hci
      rcases hFS with e | ⟨k1, k2, k3⟩
      · simp [e] at hci
      · exact Or.inr ⟨k1, s.clauseL d, Or.inr ⟨d, hne, ⟨o1, by simpa using hg⟩, o2, rfl⟩, k2, k3⟩
    · exact h3
  | case9 p out remove steps checks hp =>
    intro h0 h1 h2 h3
    exact ⟨Or.inl rfl, h0, h1, h2, fun e => by simp at e, h3⟩

/-! ### The frame of forward subsumption -/

/-- A connected clause satisfied in `s`. -/
def SatWd (s : Solver) (x : Ref) : Prop := Watched s x ∧ ∃ y ∈ s.clauseL x, s.IsTrue y

/-- The steps of the forward checks: only connected satisfied clauses become garbage, occurrences
  are only removed, the binary clauses stay. -/
structure FwdFr (s s' : Solver) : Prop where
  shape : ∃ A W F st, s' = { s with arena := A, watches := W, flags := F, stats := st } ∧
    actF F = actF s.flags ∧ fxS F = fxS s.flags
  go : GOnly (SatWd s) s.arena s'.arena
  subw : SubW s s'
  bin : ∀ a b, DBin s' a b ↔ DBin s a b

theorem FwdFr.refl (s : Solver) : FwdFr s s :=
  ⟨⟨s.arena, s.watches, s.flags, s.stats, rfl, rfl, rfl⟩, GOnly.refl _ _, fun _ _ h => h, fun _ _ => Iff.rfl⟩

theorem FwdFr.asg {s s' : Solver} (h : FwdFr s s') : s'.asg = s.asg := by
  obtain ⟨A, W, F, st, rfl, -⟩ := h.shape; rfl

theorem FwdFr.marks {s s' : Solver} (h : FwdFr s s') : s'.marks = s.marks := by
  obtain ⟨A, W, F, st, rfl, -⟩ := h.shape; rfl

theorem FwdFr.actF {s s' : Solver} (h : FwdFr s s') : actF s'.flags = actF s.flags := by
  obtain ⟨A, W, F, st, rfl, e, -⟩ := h.shape; exact e

theorem FwdFr.trans {a b c : Solver} (h1 : FwdFr a b) (h2 : FwdFr b c) (hl : a.arena.Layout) : FwdFr a c := by
  obtain ⟨A, W, F, st, e1, f1, g1⟩ := h1.shape
  obtain ⟨A', W', F', st', e2, f2, g2⟩ := h2.shape
  have hab : b.asg = a.asg := h1.asg
  have hch : b.arena.chain 0 b.arena.sizeWards = a.arena.chain 0 a.arena.sizeWards := h1.go.1.chain hl
  have hbf : b.flags = F := by rw [e1]
  refine ⟨⟨A', W', F', st', by rw [e2, e1], by rw [f2, hbf, f1], by rw [g2, hbf, g1]⟩, ⟨h1.go.1.trans' h2.go.1 hl, fun x hx hne => ?_⟩,
    fun l w hw => h1.subw l w (h2.subw l w hw), fun x y => (h2.bin x y).trans (h1.bin x y)⟩
  by_cases e : b.arena.word0 x = a.arena.word0 x
  · obtain ⟨hw, y, hy, ht⟩ := h2.go.2 x (by rw [hch]; exact hx) (by rw [e]; exact hne)
    have hcl : b.clauseL x = a.clauseL x := by
      rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (h1.go.1.size hl hx).2.2
    refine ⟨hw.of_sub h1.subw, y, by rw [← hcl]; exact hy, ?_⟩
    unfold IsTrue at ht ⊢; rw [← hab]; exact ht
  · exact h1.go.2 x hx e

theorem FwdFr.isFalse {s s' : Solver} (h : FwdFr s s') (y : Lit) : s'.IsFalse y ↔ s.IsFalse y := by
  unfold IsFalse; rw [h.asg]

theorem FwdFr.isTrue {s s' : Solver} (h : FwdFr s s') (y : Lit) : s'.IsTrue y ↔ s.IsTrue y := by
  unfold IsTrue; rw [h.asg]

theorem FInW.persist {s s' : Solver} (h : FwdFr s s') (hl : s.arena.Layout) {c : Ref} {D : List Lit}
    (hD : FInW s c D) (hnt : ∀ y ∈ D, ¬ s.IsTrue y) : FInW s' c D := by
  rcases hD with ⟨a, b, hab, rfl⟩ | ⟨d, hne, hlv, hred, rfl⟩
  · exact Or.inl ⟨a, b, (h.bin a b).mpr hab, rfl⟩
  · have hw : s'.arena.word0 d = s.arena.word0 d := Classical.byContradiction fun e => by
      obtain ⟨-, y, hy, ht⟩ := h.go.2 d hlv.1 e
      exact hnt y hy ht
    have hcl : s'.clauseL d = s.clauseL d := by
      rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (h.go.1.size hl hlv.1).2.2
    refine Or.inr ⟨d, hne, ⟨?_, ?_⟩, ?_, hcl.symm⟩
    · show d ∈ s'.arena.chain 0 s'.arena.sizeWards; rw [h.go.1.chain hl]; exact hlv.1
    · rw [garbage_of_word0 hw]; exact hlv.2
    · unfold Arena.redundant; rw [Arena.flag_eq_of_word0 hw]; exact hred

theorem notTrue_of_false {s : Solver} (hc : s.Core) {y : Lit} (h : s.IsFalse y) : ¬ s.IsTrue y :=
  fun ht => (hc.valCons y).2 ⟨ht, h⟩

theorem FSub.persist {s s' : Solver} (h : FwdFr s s') (hl : s.arena.Layout) (hc : s.Core) {c : Ref}
    (hMu : ∀ y, Mk s.marks y → ¬ s.IsTrue y ∧ ¬ s.IsFalse y) (hS : FSub s c s.marks) : FSub s' c s.marks := by
  obtain ⟨D, hD, hy⟩ := hS
  refine ⟨D, hD.persist h hl (fun y hm => ?_), fun y hm => ?_⟩
  · rcases hy y hm with h1 | h1
    · exact (hMu y h1).1
    · exact notTrue_of_false hc h1
  · rcases hy y hm with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((h.isFalse y).mpr h1)

theorem FStr.persist {s s' : Solver} (h : FwdFr s s') (hl : s.arena.Layout) (hc : s.Core) {c : Ref}
    (hMu : ∀ y, Mk s.marks y → ¬ s.IsTrue y ∧ ¬ s.IsFalse y) {r : Lit} (hS : FStr s c s.marks r) :
    FStr s' c s.marks r := by
  obtain ⟨hr, D, hD, hn, hy⟩ := hS
  refine ⟨hr, D, hD.persist h hl (fun y hm => ?_), hn, fun y hm => ?_⟩
  · rcases hy y hm with h1 | h1 | h1
    · subst h1
      intro ht
      have := ((hc.valCons (NOT r)).1.mp ht)
      rw [NOT_NOT] at this
      exact (hMu r hr).2 this
    · exact (hMu y h1).1
    · exact notTrue_of_false hc h1
  · rcases hy y hm with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ((h.isFalse y).mpr h1))

/-- Marking a connected satisfied clause as garbage. -/
theorem fwdFr_mcg {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {d : Ref}
    (hw : Watched s d) (hsat : ∃ y ∈ s.clauseL d, s.IsTrue y) : FwdFr s (s.markClauseAsGarbage d) := by
  have hsh := markClauseAsGarbage_shape s d
  obtain ⟨-, m2, m3, -⟩ := markClauseAsGarbage_lf s d
  have hlay := D.lay
  have hd := watched_refs D hw
  obtain ⟨G, -, hoth⟩ := setGarbage_gset hlay hd
  refine ⟨⟨_, _, _, _, hsh, (markClauseAsGarbage_lf s d).2.2.2, markClauseAsGarbage_fxS s d⟩, ⟨by rw [m2]; exact G, fun x hx hne => ?_⟩, fun l w hw' => ?_, fun a b => ?_⟩
  · by_cases e : x = d
    · subst e; exact ⟨hw, hsat⟩
    · rw [m2] at hne; exact absurd (hoth x hx e) hne
  · unfold watchesOf at hw' ⊢; rw [m3] at hw'; exact hw'
  · unfold DBin watchesOf; rw [m3]

theorem fwdFr_stats {S : Solver → Prop} {P : Nat} {s : Solver} (D : DI Φ S P false s) (st : Counters) :
    DI Φ S P false { s with stats := st } ∧ FwdFr s { s with stats := st } :=
  ⟨D.flagsStats s.flags st rfl rfl, ⟨⟨s.arena, s.watches, s.flags, st, rfl, rfl, rfl⟩, GOnly.refl _ _,
    fun _ _ h => h, fun _ _ => Iff.rfl⟩⟩

theorem dbin_iff_filter (t : Solver) (a b : Lit) :
    DBin t a b ↔ ∃ w ∈ (t.watchesOf a).data.toList.filter watchIsBinary, watchLit w = b := by
  unfold DBin
  constructor
  · rintro ⟨w, hw, hb, e⟩; exact ⟨w, List.mem_filter.mpr ⟨hw, hb⟩, e⟩
  · rintro ⟨w, hw, e⟩; obtain ⟨hw, hb⟩ := List.mem_filter.mp hw; exact ⟨w, hw, hb, e⟩

/-- Replacing the watches of `lit` by a sublist with the same binary watches. -/
theorem fwdFr_setLit {S : Solver → Prop} {P : Nat} {s : Solver} (D : DI Φ S P false s) {lit : Lit}
    (hl : lit.toNat < 2 * s.vars.toNat) (L : Array UInt32)
    (hbin : L.toList.filter watchIsBinary = (s.watchesOf lit).data.toList.filter watchIsBinary)
    (hsub : ∀ w ∈ L.toList, w ∈ (s.watchesOf lit).data.toList) :
    DI Φ S P false (s.modifyWatches lit (fun _ => ⟨L⟩)) ∧ FwdFr s (s.modifyWatches lit (fun _ => ⟨L⟩)) := by
  have hlt : lit.toNat < s.watches.size := by have := D.watchesSize; omega
  have hSW : SubW s (s.modifyWatches lit (fun _ => ⟨L⟩)) := modifyWatches_sub s lit _ (fun w hw => hsub w hw)
  have hfilt : ∀ l, ((s.modifyWatches lit (fun _ => ⟨L⟩)).watchesOf l).data.toList.filter watchIsBinary =
      (s.watchesOf l).data.toList.filter watchIsBinary := by
    intro l
    rw [modifyWatches_watchesOf s lit _ hlt l]
    split
    · rename_i e; subst e; exact hbin
    · rfl
  have hshape : s.modifyWatches lit (fun _ => ⟨L⟩) = { s with watches := s.watches.modify lit.toNat (fun _ => ⟨L⟩) } := rfl
  refine ⟨?_, ⟨⟨s.arena, _, s.flags, s.stats, hshape, rfl, rfl⟩, ⟨GSet.refl' _, fun x _ hne => absurd rfl hne⟩, hSW,
    fun a b => by rw [dbin_iff_filter, dbin_iff_filter, hfilt]⟩⟩
  rw [hshape]
  refine D.setWatches _ (map_binOnly_modify _ _ _ (fun v _ hv => ?_)) (fun l hl' w hw hb => ?_) (fun l hl' => ?_)
    (fun e => by simp at e)
  · have hv' : v = s.watchesOf lit := hv
    subst hv'
    unfold binOnly; congr 1; apply Array.ext'; simp only [Array.toList_filter]; exact hbin
  · exact D.occ l hl' w (hSW l w hw) hb
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    have := hSW l w hw
    rw [D.hiw l hl'] at this; simp at this

/-- The result of `forward_literal`. -/
structure FLitOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (s : Solver) (c : Ref)
    (R : Bool × Lit × Solver) : Prop where
  di : DI Φ S P false R.2.2
  fr : FwdFr s R.2.2
  sub : R.1 = true → FSub R.2.2 c s.marks
  str : R.2.1 = INVALID_LIT ∨ FStr R.2.2 c s.marks R.2.1

theorem forwardLiteral_spec {S : Solver → Prop} {P : Nat} {s : Solver} (D : DI Φ S P false s) {c : Ref}
    (hcw : ¬ Watched s c) (lit : Lit) (binaries : Bool) (hlit : binaries = true → Mk s.marks lit)
    (hMu : ∀ y, Mk s.marks y → ¬ s.IsTrue y ∧ ¬ s.IsFalse y) (remove : Lit)
    (hrem : remove = INVALID_LIT ∨ FStr s c s.marks remove) (limit : Nat) :
    FLitOut Φ S P s c (s.forwardLiteral lit binaries remove limit) := by
  have hlay := D.lay
  have hcore := D.core
  unfold forwardLiteral
  dsimp only
  split
  · exact ⟨D, FwdFr.refl s, fun e => by simp at e, hrem⟩
  split
  · exact ⟨D, FwdFr.refl s, fun e => by simp at e, hrem⟩
  rename_i h0 _
  have hl : lit.toNat < 2 * s.vars.toNat := by
    apply Classical.byContradiction; intro hge
    have := D.hiw lit (by omega)
    have hz : (s.watchesOf lit).size = 0 := by
      show (s.watchesOf lit).data.size = 0
      rw [← Array.length_toList, this]; rfl
    simp [hz] at h0
  generalize hws : s.watchesOf lit = ws at h0 ⊢
  have FL := fwdLoop_spec D hcw hl hlit hws.symm 0 #[] remove (1 + cacheLines (UInt64.ofNat ws.size)) 0
    (Nat.zero_le _) (by simp) (by simp) hrem
  generalize fwdLoop binaries ws 0 #[] remove (1 + cacheLines (UInt64.ofNat ws.size)) 0 s = R at FL ⊢
  obtain ⟨sub, rem, p, out, st, ch, s1⟩ := R
  obtain ⟨Fst, Fpos, Fbin, Fsub, Fsubsumed, Fstr⟩ := FL
  dsimp only at Fst Fpos Fbin Fsub Fsubsumed Fstr ⊢
  -- the state after the loop
  have h1 : DI Φ S P false s1 ∧ FwdFr s s1 ∧ s1.watches = s.watches := by
    rcases Fst with e | ⟨d, e, hw, hsat⟩
    · rw [e]; exact ⟨D, FwdFr.refl s, rfl⟩
    · rw [e]
      exact ⟨D.garbageSat (watched_refs D hw) hsat, fwdFr_mcg D hw hsat, (markClauseAsGarbage_lf s d).2.2.1⟩
  obtain ⟨D1, F1, W1⟩ := h1
  have hws1 : s1.watchesOf lit = ws := by unfold watchesOf; rw [W1]; exact hws
  -- the new watches of `lit`
  have hL : (out ++ ws.data.extract p ws.size).toList = out.toList ++ ws.data.toList.drop p := by
    rw [Array.toList_append, Array.toList_extract]; simp only [List.extract_eq_take_drop]
    rw [List.take_of_length_le (by simp; show ws.size ≤ _; omega)]
  have hbinL : (out ++ ws.data.extract p ws.size).toList.filter watchIsBinary =
      (s1.watchesOf lit).data.toList.filter watchIsBinary := by
    rw [hL, List.filter_append, Fbin, ← List.filter_append, List.take_append_drop, hws1]
  have hsubL : ∀ w ∈ (out ++ ws.data.extract p ws.size).toList, w ∈ (s1.watchesOf lit).data.toList := by
    intro w hw
    rw [hL] at hw
    rw [hws1]
    rcases List.mem_append.mp hw with hw | hw
    · exact Fsub w hw
    · exact List.mem_of_mem_drop hw
  have hl1 : lit.toNat < 2 * s1.vars.toNat := by
    have : s1.vars = s.vars := by obtain ⟨A, W, F, st, e, -⟩ := F1.shape; rw [e]
    rw [this]; exact hl
  have h2 : ∀ s2 : Solver, (s2 = s1 ∨ s2 = s1.modifyWatches lit (fun _ => ⟨out ++ ws.data.extract p ws.size⟩)) →
      DI Φ S P false s2 ∧ FwdFr s s2 := by
    intro s2 hs2
    rcases hs2 with rfl | rfl
    · exact ⟨D1, F1⟩
    · obtain ⟨D2, F2⟩ := fwdFr_setLit D1 hl1 _ hbinL hsubL
      exact ⟨D2, F1.trans F2 hlay⟩
  generalize hs2 : (if out.size + (ws.size - p) == ws.size then s1
    else s1.modifyWatches lit (fun _ => ⟨out ++ ws.data.extract p ws.size⟩)) = s2
  obtain ⟨D2, F2⟩ := h2 s2 (by rw [← hs2]; split <;> simp)
  have hl2 : s2.arena.Layout := D2.lay
  obtain ⟨D3, F3⟩ := fwdFr_stats D2 (s2.stats.add Counters.idx_subsumption_checks ch)
  obtain ⟨D4, F4⟩ := fwdFr_stats D3 ({ s2 with stats := s2.stats.add Counters.idx_subsumption_checks ch }.stats.add
    Counters.idx_forward_checks ch)
  obtain ⟨D5, F5⟩ := fwdFr_stats D4 ({ { s2 with stats := s2.stats.add Counters.idx_subsumption_checks ch } with
    stats := { s2 with stats := s2.stats.add Counters.idx_subsumption_checks ch }.stats.add
      Counters.idx_forward_checks ch }.stats.add Counters.idx_forward_steps st)
  have FF := (F2.trans F3 hlay).trans F4 hlay |>.trans F5 hlay
  refine ⟨D5, FF, fun e => (Fsubsumed e).persist FF hlay hcore hMu, ?_⟩
  rcases Fstr with e | h
  · exact Or.inl e
  · exact Or.inr (h.persist FF hlay hcore hMu)

/-! ### `forward_marked_clause` -/

theorem DI.unassigned_lit {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {l : Lit}
    (hact : actF s.flags (IDX l).toNat = true) : ¬ s.IsTrue l ∧ ¬ s.IsFalse l := by
  have hc := D.core
  have hv : (IDX l).toNat < s.vars.toNat := D.shd.act.core.bound _ hact
  have hv30 : s.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have h := D.unassigned_of_active hv hact
  rcases (IDX_eq_iff l (LIT (IDX l))).mp (by rw [IDX_LIT' _ (by omega)]) with e | e
  · rw [e]; exact h
  · rw [e]
    refine ⟨fun ht => h.2 ?_, fun hf => h.1 ((hc.valCons _).1.mpr hf)⟩
    have := (hc.valCons _).1.mp ht; rwa [NOT_NOT] at this

theorem FwdFr.keep {s s' : Solver} (h : FwdFr s s') (hl : s.arena.Layout) {c : Ref} (hc : c ∈ s.refsL)
    (hcw : ¬ Watched s c) : s'.arena.word0 c = s.arena.word0 c ∧ s'.arena.size c = s.arena.size c ∧
      s'.clauseL c = s.clauseL c ∧ c ∈ s'.refsL := by
  have hw : s'.arena.word0 c = s.arena.word0 c := Classical.byContradiction fun e => hcw (h.go.2 c hc e).1
  refine ⟨hw, (h.go.1.size hl hc).1, by rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (h.go.1.size hl hc).2.2, ?_⟩
  show c ∈ s'.arena.chain 0 s'.arena.sizeWards; rw [h.go.1.chain hl]; exact hc

/-- The result of the forward checks of the candidate `c` from `s0`. -/
structure FMOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (s0 : Solver) (c : Ref)
    (R : Bool × Lit × Solver) : Prop where
  di : DI Φ S P false R.2.2
  fr : FwdFr s0 R.2.2
  sub : R.1 = true → FSub R.2.2 c s0.marks
  str : R.2.1 = INVALID_LIT ∨ FStr R.2.2 c s0.marks R.2.1

theorem fwdMarkedLoop_spec {S : Solver → Prop} {P : Nat} {s0 : Solver} (hl0 : s0.arena.Layout) {c : Ref}
    (hc0 : c ∈ s0.refsL) (hcw : ¬ Watched s0 c) (hMc : ∀ y ∈ s0.clauseL c, ¬ s0.IsFalse y → Mk s0.marks y)
    (hMu : ∀ y, Mk s0.marks y → ¬ s0.IsTrue y ∧ ¬ s0.IsFalse y) (limit n : Nat) (hn : n = (s0.arena.size c).toNat) :
    ∀ (i : Nat) (remove : Lit) (t : Solver), DI Φ S P false t → FwdFr s0 t →
      (remove = INVALID_LIT ∨ FStr t c s0.marks remove) → FMOut Φ S P s0 c (fwdMarkedLoop c limit n i remove t) := by
  -- the facts of a state of the loop
  have facts : ∀ t : Solver, DI Φ S P false t → FwdFr s0 t → ¬ Watched t c ∧ t.marks = s0.marks ∧
      (∀ y, Mk t.marks y → ¬ t.IsTrue y ∧ ¬ t.IsFalse y) ∧
      ∀ i, i < n → actF t.flags (IDX (t.arena.lit c i)).toNat = true → Mk t.marks (t.arena.lit c i) := by
    intro t D F
    obtain ⟨-, k2, k3, -⟩ := F.keep hl0 hc0 hcw
    have hm := F.marks
    refine ⟨fun hw => hcw (hw.of_sub F.subw), hm, fun y hy => ?_, fun i hi hact => ?_⟩
    · rw [hm] at hy
      rw [F.isTrue, F.isFalse]; exact hMu y hy
    · have hnf := (D.unassigned_lit hact).2
      have he : t.arena.lit c i = s0.arena.lit c i := lit_of_clauseL k2 k3 (by rw [← hn]; exact hi)
      rw [hm, he]
      rw [he, F.isFalse] at hnf
      exact hMc _ (lit_mem_clauseL' (by rw [← hn]; exact hi)) hnf
  have hstr : ∀ t (r : Lit), FwdFr s0 t → (r = INVALID_LIT ∨ FStr t c s0.marks r) →
      (r = INVALID_LIT ∨ FStr t c t.marks r) := fun t r F h => by rw [F.marks]; exact h
  intro i remove t
  fun_induction fwdMarkedLoop c limit n i remove t with
  | case1 i remove t hi lit hna ih => intro D F hr; exact ih D F hr
  | case2 i remove t hi lit hna rem1 t1 he =>
    intro D F hr
    obtain ⟨g1, g2, g3, g4⟩ := facts t D F
    have hact : actF t.flags (IDX lit).toNat = true := by
      rw [← isActive_actF]; simpa using hna
    have FL := forwardLiteral_spec D g1 lit true (fun _ => g4 i hi hact) g3 remove (hstr t remove F hr) limit
    rw [he] at FL
    obtain ⟨d1, f1, s1, s2⟩ := FL
    rw [g2] at s1
    exact ⟨d1, F.trans f1 hl0, fun _ => s1 rfl, by
      rcases s2 with e | e
      · exact Or.inl e
      · rw [g2] at e; exact Or.inr e⟩
  | case3 i remove t hi lit hna sub1 rem1 t1 he1 hs1 rem2 t2 he2 =>
    intro D F hr
    obtain ⟨g1, g2, g3, g4⟩ := facts t D F
    have hact : actF t.flags (IDX lit).toNat = true := by
      rw [← isActive_actF]; simpa using hna
    have FL := forwardLiteral_spec D g1 lit true (fun _ => g4 i hi hact) g3 remove (hstr t remove F hr) limit
    rw [he1] at FL
    have F1 : FwdFr s0 t1 := F.trans FL.fr hl0
    obtain ⟨h1, h2, h3, -⟩ := facts t1 FL.di F1
    have FL2 := forwardLiteral_spec FL.di h1 (NOT lit) false (fun e => by simp at e) h3 rem1
      (by rw [h2, ← g2]; exact FL.str) limit
    rw [he2] at FL2
    exact ⟨FL2.di, F1.trans FL2.fr hl0, fun _ => by have := FL2.sub rfl; rw [h2] at this; exact this, by
      rcases FL2.str with e | e
      · exact Or.inl e
      · rw [h2] at e; exact Or.inr e⟩
  | case4 i remove t hi lit hna sub1 rem1 t1 he1 hs1 sub2 rem2 t2 he2 hs2 ih =>
    intro D F hr
    obtain ⟨g1, g2, g3, g4⟩ := facts t D F
    have hact : actF t.flags (IDX lit).toNat = true := by
      rw [← isActive_actF]; simpa using hna
    have FL := forwardLiteral_spec D g1 lit true (fun _ => g4 i hi hact) g3 remove (hstr t remove F hr) limit
    rw [he1] at FL
    have F1 : FwdFr s0 t1 := F.trans FL.fr hl0
    obtain ⟨h1, h2, h3, -⟩ := facts t1 FL.di F1
    have FL2 := forwardLiteral_spec FL.di h1 (NOT lit) false (fun e => by simp at e) h3 rem1
      (by rw [h2, ← g2]; exact FL.str) limit
    rw [he2] at FL2
    have F2 : FwdFr s0 t2 := F1.trans FL2.fr hl0
    obtain ⟨-, k2, -⟩ := facts t2 FL2.di F2
    exact ih FL2.di F2 (by
      rcases FL2.str with e | e
      · exact Or.inl e
      · rw [h2, ← k2] at e; rw [← k2]; exact Or.inr e)
  | case5 i remove t hi =>
    intro D F hr
    exact ⟨D, F, fun e => by simp at e, hr⟩

theorem forwardMarkedClause_spec {S : Solver → Prop} {P : Nat} {s : Solver} (D : DI Φ S P false s) {c : Ref}
    (hc0 : c ∈ s.refsL) (hcw : ¬ Watched s c) (hMc : ∀ y ∈ s.clauseL c, ¬ s.IsFalse y → Mk s.marks y)
    (hMu : ∀ y, Mk s.marks y → ¬ s.IsTrue y ∧ ¬ s.IsFalse y) :
    FMOut Φ S P s c (s.forwardMarkedClause c) := by
  unfold forwardMarkedClause
  dsimp only
  generalize hst : s.stats.add Counters.idx_forward_steps 1 = st
  obtain ⟨D1, F1⟩ := fwdFr_stats D st
  have M := fwdMarkedLoop_spec (s0 := { s with stats := st }) D.lay hc0 hcw hMc hMu s.options.subsumeocclim
    (s.arena.size c).toNat rfl 0 INVALID_LIT { s with stats := st } D1 (FwdFr.refl _) (Or.inl rfl)
  exact ⟨M.di, F1.trans M.fr D.lay, M.sub, M.str⟩

end Lit

end Solver
end LeanKissat
