import LeanKissat.Proofs.ElimOcc

/-!
# Gates (`gates.c`, `equivalences.c`)

The gate clauses define the eliminated variable (`GateOK`): every consistent assignment of the
true literals falsifies a gate clause without the pivot, and the resolvents of the gate clauses are
tautological unless `resolve_gate` is set. This file: marking the binary clauses and equivalence
gates.
-/

namespace LeanKissat
namespace Solver

section Gate
variable {Φ : (Nat → Bool) → Prop}

/-- The gate clauses `g0` (watches of `lit`) and `g1` (watches of `NOT lit`) define the variable of
  `lit`: they are watches of the lists, every consistent assignment of the true literals falsifies
  one of them without the pivot, and unless `resolve_gate` is set the resolvent of two gate clauses
  is tautological or one of them is a duplicate (another copy of it is an antecedent). -/
structure GateOK (t : Solver) (lit : Lit) (g : Gates) : Prop where
  wof0 : ∀ k, k < g.g0.size → WOf t lit g.g0[k]! ∧ g.g0[k]! ∈ (t.watchesOf lit).data.toList
  wof1 : ∀ k, k < g.g1.size → WOf t (NOT lit) g.g1[k]! ∧ g.g1[k]! ∈ (t.watchesOf (NOT lit)).data.toList
  dfn : ∀ τ : Lit → Bool, (∀ x, τ (NOT x) = !τ x) → (∀ x, t.IsTrue x → τ x = true) →
    (∃ k, k < g.g0.size ∧ ∀ x ∈ wcl t lit g.g0[k]!, x ≠ lit → τ x = false) ∨
    (∃ k, k < g.g1.size ∧ ∀ x ∈ wcl t (NOT lit) g.g1[k]!, x ≠ NOT lit → τ x = false)
  taut : g.resolveGate = false → ∀ i, i < g.g0.size → ∀ k, k < g.g1.size →
    (∀ τ : Lit → Bool, (∀ x, τ (NOT x) = !τ x) →
      (∃ x ∈ wcl t lit g.g0[i]!, x ≠ lit ∧ τ x = true) ∨ (∃ y ∈ wcl t (NOT lit) g.g1[k]!, y ≠ NOT lit ∧ τ y = true)) ∨
    g.g0.toList.count g.g0[i]! < (t.watchesOf lit).data.toList.count g.g0[i]! ∨
    g.g1.toList.count g.g1[k]! < (t.watchesOf (NOT lit)).data.toList.count g.g1[k]!

/-- The gates with the sides exchanged. -/
def Gates.swap (g : Gates) : Gates := { g0 := g.g1, g1 := g.g0, resolveGate := g.resolveGate }

theorem GateOK.swap {t : Solver} {lit : Lit} {g : Gates} (h : GateOK t (NOT lit) g) : GateOK t lit g.swap := by
  have e : NOT (NOT lit) = lit := NOT_NOT lit
  refine ⟨fun k hk => ?_, fun k hk => h.wof0 k hk, fun τ hτ hr => ?_, fun hg i hi k hk => ?_⟩
  · have := h.wof1 k hk; rw [e] at this; exact this
  · rcases h.dfn τ hτ hr with ⟨k, hk, hf⟩ | ⟨k, hk, hf⟩
    · exact Or.inr ⟨k, hk, hf⟩
    · exact Or.inl ⟨k, hk, by rw [e] at hf; exact hf⟩
  · rcases h.taut hg k hk i hi with h1 | h1 | h1
    · left; intro τ hτ
      rcases h1 τ hτ with ⟨x, hx, hne, ht⟩ | ⟨x, hx, hne, ht⟩
      · exact Or.inr ⟨x, hx, hne, ht⟩
      · rw [e] at hx hne; exact Or.inl ⟨x, hx, hne, ht⟩
    · right; right; exact h1
    · right; left; rw [e] at h1; exact h1

/-! ### Marking the binary clauses -/

/-- The marks after setting `v` for the other literals of the binary watches of `L`. -/
theorem foldl_markBin (v : UInt8) : ∀ (L : List UInt32) (m : ByteArray),
    (L.foldl (fun m w => if watchIsBinary w then m.set! (watchLit w).toNat v else m) m).size = m.size ∧
    ∀ j, (L.foldl (fun m w => if watchIsBinary w then m.set! (watchLit w).toNat v else m) m).get! j =
      if (∃ w ∈ L, watchIsBinary w = true ∧ (watchLit w).toNat = j) ∧ j < m.size then v else m.get! j := by
  intro L
  induction L with
  | nil => intro m; simp
  | cons x L ih =>
    intro m
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (if watchIsBinary x then m.set! (watchLit x).toNat v else m)
    have hs : (if watchIsBinary x then m.set! (watchLit x).toNat v else m).size = m.size := by split <;> simp
    refine ⟨h1.trans hs, fun j => ?_⟩
    rw [h2 j, hs]
    by_cases hx : watchIsBinary x = true
    · rw [ite_eq_left hx, ByteArray.get!_set!]
      by_cases hj : (∃ w ∈ L, watchIsBinary w = true ∧ (watchLit w).toNat = j) ∧ j < m.size
      · rw [ite_eq_left hj, ite_eq_left ⟨⟨hj.1.choose, List.mem_cons_of_mem _ hj.1.choose_spec.1,
          hj.1.choose_spec.2⟩, hj.2⟩]
      · rw [ite_eq_right hj]
        by_cases hx' : (watchLit x).toNat = j ∧ (watchLit x).toNat < m.size
        · rw [ite_eq_left hx', ite_eq_left ⟨⟨x, List.mem_cons_self, hx, hx'.1⟩, by rw [← hx'.1]; exact hx'.2⟩]
        · rw [ite_eq_right hx', ite_eq_right ?_]
          rintro ⟨⟨o, ho, hb, hoj⟩, hl⟩
          rcases List.mem_cons.mp ho with rfl | ho
          · exact hx' ⟨hoj, by rw [hoj]; exact hl⟩
          · exact hj ⟨⟨o, ho, hb, hoj⟩, hl⟩
    · rw [ite_eq_right hx]
      congr 1
      apply propext
      constructor
      · rintro ⟨⟨o, ho, hb, hoj⟩, hl⟩; exact ⟨⟨o, List.mem_cons_of_mem _ ho, hb, hoj⟩, hl⟩
      · rintro ⟨⟨o, ho, hb, hoj⟩, hl⟩
        rcases List.mem_cons.mp ho with rfl | ho
        · exact absurd hb hx
        · exact ⟨⟨o, ho, hb, hoj⟩, hl⟩

/-- The marks of the binary watches of `L`. -/
def MB (L : List UInt32) (sz : Nat) (j : Nat) : UInt8 :=
  if (∃ w ∈ L, watchIsBinary w = true ∧ (watchLit w).toNat = j) ∧ j < sz then 1 else 0

theorem markBinaries_fold (sz : Nat) : ∀ (L P : List UInt32) (m : ByteArray) (n : Nat),
    m.size = sz → (∀ j, m.get! j = MB P sz j) → (n = 0 ↔ ¬ ∃ w ∈ P, watchIsBinary w = true) →
    (L.foldl (fun (p : ByteArray × Nat) w =>
        let (marks, n) := p
        if !watchIsBinary w then (marks, n) else
        let other := watchLit w
        if marks.get! other.toNat != 0 then (marks, n) else (marks.set! other.toNat 1, n + 1)) (m, n)).1.size = sz ∧
    (∀ j, (L.foldl (fun (p : ByteArray × Nat) w =>
        let (marks, n) := p
        if !watchIsBinary w then (marks, n) else
        let other := watchLit w
        if marks.get! other.toNat != 0 then (marks, n) else (marks.set! other.toNat 1, n + 1)) (m, n)).1.get! j =
      MB (P ++ L) sz j) ∧
    ((L.foldl (fun (p : ByteArray × Nat) w =>
        let (marks, n) := p
        if !watchIsBinary w then (marks, n) else
        let other := watchLit w
        if marks.get! other.toNat != 0 then (marks, n) else (marks.set! other.toNat 1, n + 1)) (m, n)).2 = 0 ↔
      ¬ ∃ w ∈ P ++ L, watchIsBinary w = true) := by
  intro L
  induction L with
  | nil => intro P m n h1 h2 h3; simp only [List.foldl_nil, List.append_nil]; exact ⟨h1, h2, h3⟩
  | cons x L ih =>
    intro P m n h1 h2 h3
    simp only [List.foldl_cons]
    have hP : P ++ x :: L = (P ++ [x]) ++ L := by simp
    rw [hP]
    by_cases hx : watchIsBinary x = true
    · have hx' : (!watchIsBinary x) = false := by simp [hx]
      simp only [hx', Bool.false_eq_true, ite_false]
      by_cases hm : (m.get! (watchLit x).toNat != 0) = true
      · rw [ite_eq_left hm]
        refine ih (P ++ [x]) m n h1 (fun j => ?_) ?_
        · rw [h2 j]
          unfold MB
          by_cases e : j = (watchLit x).toNat
          · subst e
            have : m.get! (watchLit x).toNat ≠ 0 := by simpa using hm
            rw [h2] at this
            unfold MB at this
            split at this
            · rename_i hh
              rw [ite_eq_left hh, ite_eq_left ⟨⟨hh.1.choose, List.mem_append_left _ hh.1.choose_spec.1,
                hh.1.choose_spec.2⟩, hh.2⟩]
            · exact absurd rfl this
          · congr 1
            apply propext
            constructor
            · rintro ⟨⟨w, hw, hb, he⟩, hl⟩; exact ⟨⟨w, List.mem_append_left _ hw, hb, he⟩, hl⟩
            · rintro ⟨⟨w, hw, hb, he⟩, hl⟩
              rcases List.mem_append.mp hw with hw | hw
              · exact ⟨⟨w, hw, hb, he⟩, hl⟩
              · simp at hw; subst hw; exact absurd he.symm e
        · have : m.get! (watchLit x).toNat ≠ 0 := by simpa using hm
          rw [h2] at this; unfold MB at this
          have hex : ∃ w ∈ P, watchIsBinary w = true := by
            split at this
            · rename_i hh; exact ⟨hh.1.choose, hh.1.choose_spec.1, hh.1.choose_spec.2.1⟩
            · exact absurd rfl this
          rw [h3]
          constructor
          · intro h; exact absurd hex h
          · intro h; exact absurd ⟨hex.choose, List.mem_append_left _ hex.choose_spec.1, hex.choose_spec.2⟩ h
      · rw [ite_eq_right hm]
        have hm0 : m.get! (watchLit x).toNat = 0 := by simpa using hm
        refine ih (P ++ [x]) _ (n + 1) (by simp [h1]) (fun j => ?_) ?_
        · rw [ByteArray.get!_set!, h2 j]
          unfold MB
          by_cases e : (watchLit x).toNat = j ∧ (watchLit x).toNat < m.size
          · rw [ite_eq_left e, ite_eq_left ⟨⟨x, by simp, hx, e.1⟩, by rw [← h1, ← e.1]; exact e.2⟩]
          · rw [ite_eq_right e]
            congr 1
            apply propext
            constructor
            · rintro ⟨⟨w, hw, hb, he⟩, hl⟩; exact ⟨⟨w, List.mem_append_left _ hw, hb, he⟩, hl⟩
            · rintro ⟨⟨w, hw, hb, he⟩, hl⟩
              rcases List.mem_append.mp hw with hw | hw
              · exact ⟨⟨w, hw, hb, he⟩, hl⟩
              · simp at hw; subst hw; exact absurd ⟨he, by rw [h1, he]; exact hl⟩ e
        · constructor
          · intro h; simp at h
          · intro h; exact absurd ⟨x, by simp, hx⟩ h
    · have hx' : (!watchIsBinary x) = true := by simpa using hx
      simp only [hx', ite_true]
      refine ih (P ++ [x]) m n h1 (fun j => ?_) ?_
      · rw [h2 j]; unfold MB
        congr 1
        apply propext
        constructor
        · rintro ⟨⟨w, hw, hb, he⟩, hl⟩; exact ⟨⟨w, List.mem_append_left _ hw, hb, he⟩, hl⟩
        · rintro ⟨⟨w, hw, hb, he⟩, hl⟩
          rcases List.mem_append.mp hw with hw | hw
          · exact ⟨⟨w, hw, hb, he⟩, hl⟩
          · simp at hw; subst hw; exact absurd hb hx
      · rw [h3]
        constructor
        · intro h ⟨w, hw, hb⟩
          rcases List.mem_append.mp hw with hw | hw
          · exact h ⟨w, hw, hb⟩
          · simp at hw; subst hw; exact hx hb
        · intro h ⟨w, hw, hb⟩; exact h ⟨w, List.mem_append_left _ hw, hb⟩

/-- `kissat_mark_binaries` from clean marks. -/
theorem markBinaries_spec (s : Solver) (lit : Lit) (h0 : ∀ j, s.marks.get! j = 0) :
    (s.markBinaries lit).2 = { s with marks := (s.markBinaries lit).2.marks } ∧
    (s.markBinaries lit).2.marks.size = s.marks.size ∧
    (∀ j, (s.markBinaries lit).2.marks.get! j = MB (s.watchesOf lit).data.toList s.marks.size j) ∧
    ((s.markBinaries lit).1 = 0 ↔ ¬ ∃ w ∈ (s.watchesOf lit).data.toList, watchIsBinary w = true) := by
  unfold markBinaries
  dsimp only
  rw [← Array.foldl_toList]
  obtain ⟨a, b, c⟩ := markBinaries_fold s.marks.size (s.watchesOf lit).data.toList [] s.marks 0 rfl
    (fun j => by rw [h0]; unfold MB; simp) (by simp)
  simp only [List.nil_append] at b c
  exact ⟨rfl, a, b, c⟩

/-- `kissat_unmark_binaries` after `kissat_mark_binaries`. -/
theorem unmarkBinaries_clean (s : Solver) (lit : Lit) (m : ByteArray) (hsz : m.size = s.marks.size)
    (hm : ∀ j, m.get! j = MB (s.watchesOf lit).data.toList s.marks.size j) :
    ({ s with marks := m } : Solver).unmarkBinaries lit = { s with marks := (({ s with marks := m } : Solver).unmarkBinaries lit).marks } ∧
    ∀ j, (({ s with marks := m } : Solver).unmarkBinaries lit).marks.get! j = 0 := by
  unfold unmarkBinaries
  dsimp only
  rw [← Array.foldl_toList]
  refine ⟨rfl, fun j => ?_⟩
  obtain ⟨-, h2⟩ := foldl_markBin 0 (s.watchesOf lit).data.toList m
  show (List.foldl _ m (s.watchesOf lit).data.toList).get! j = 0
  rw [h2 j, hm j]
  unfold MB
  rw [hsz]
  split <;> rfl

theorem marks_clean_eq {m m' : ByteArray} (hs : m'.size = m.size) (h0 : ∀ j, m.get! j = 0) (h0' : ∀ j, m'.get! j = 0) :
    m' = m := ByteArray.ext_get! _ _ hs (fun j => by rw [h0, h0'])

theorem replace_fold (m : ByteArray) : ∀ (L : List UInt32) (r0 : Lit),
    L.foldl (fun (r : Lit) w =>
      if r != INVALID_LIT then r
      else if !watchIsBinary w then r
      else if m.get! (NOT (watchLit w)).toNat == 0 then r else watchLit w) r0 ≠ INVALID_LIT →
    (r0 ≠ INVALID_LIT ∧ L.foldl (fun (r : Lit) w =>
      if r != INVALID_LIT then r
      else if !watchIsBinary w then r
      else if m.get! (NOT (watchLit w)).toNat == 0 then r else watchLit w) r0 = r0) ∨
    ∃ w ∈ L, watchIsBinary w = true ∧ m.get! (NOT (watchLit w)).toNat ≠ 0 ∧
      watchLit w = L.foldl (fun (r : Lit) w =>
        if r != INVALID_LIT then r
        else if !watchIsBinary w then r
        else if m.get! (NOT (watchLit w)).toNat == 0 then r else watchLit w) r0 := by
  intro L
  induction L with
  | nil => intro r0 h; exact Or.inl ⟨by simpa using h, rfl⟩
  | cons x L ih =>
    intro r0 h
    simp only [List.foldl_cons] at h ⊢
    rcases ih _ h with ⟨h1, h2⟩ | ⟨w, hw, hb, hm, he⟩
    · rw [h2]
      by_cases e1 : (r0 != INVALID_LIT) = true
      · rw [ite_eq_left e1] at h1 ⊢; exact Or.inl ⟨by simpa using e1, rfl⟩
      · rw [ite_eq_right e1] at h1 ⊢
        have e1' : r0 = INVALID_LIT := by simpa using e1
        by_cases e2 : (!watchIsBinary x) = true
        · rw [ite_eq_left e2] at h1 ⊢; exact absurd e1' h1
        · rw [ite_eq_right e2] at h1 ⊢
          by_cases e3 : (m.get! (NOT (watchLit x)).toNat == 0) = true
          · rw [ite_eq_left e3] at h1 ⊢; exact absurd e1' h1
          · rw [ite_eq_right e3] at h1 ⊢
            exact Or.inr ⟨x, by simp, by simpa using e2, by simpa using e3, rfl⟩
    · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hb, hm, he⟩

/-- `kissat_find_equivalence_gate` from clean marks and no gate. -/
theorem findEquivalenceGate_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {lit : Lit}
    (hv : s.ValidLit lit) (h0 : ∀ j, s.marks.get! j = 0) :
    (s.findEquivalenceGate lit {}).2.2 = s ∧
    ((s.findEquivalenceGate lit {}).1 = false → (s.findEquivalenceGate lit {}).2.1 = {}) ∧
    ((s.findEquivalenceGate lit {}).1 = true → GateOK s lit (s.findEquivalenceGate lit {}).2.1) := by
  unfold findEquivalenceGate
  split
  · exact ⟨rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
  obtain ⟨M1, M2, M3, M4⟩ := markBinaries_spec s lit h0
  generalize hmb : s.markBinaries lit = mb at M1 M2 M3 M4
  obtain ⟨n, s1⟩ := mb
  dsimp only at M1 M2 M3 M4 ⊢
  have hMB0 : ∀ j, MB (s.watchesOf lit).data.toList s.marks.size j ≠ 0 →
      ∃ w ∈ (s.watchesOf lit).data.toList, watchIsBinary w = true ∧ (watchLit w).toNat = j := by
    intro j hj; unfold MB at hj; split at hj
    · rename_i hh; exact hh.1
    · exact absurd rfl hj
  split
  · -- no binary clause
    rename_i hn
    have hn' : n = 0 := by simpa using hn
    have hno := M4.mp hn'
    refine ⟨?_, fun _ => rfl, fun h => absurd h (by simp)⟩
    rw [M1]
    have : s1.marks = s.marks := marks_clean_eq M2 h0 (fun j => by
      rw [M3]; unfold MB
      rw [ite_eq_right (fun hh => hno ⟨hh.1.choose, hh.1.choose_spec.1, hh.1.choose_spec.2.1⟩)])
    rw [this]
  · rename_i hn
    obtain ⟨U1, U2⟩ := unmarkBinaries_clean s lit s1.marks M2 M3
    rw [← M1] at U1 U2
    have hU : s1.unmarkBinaries lit = s := by
      rw [U1]
      have : (s1.unmarkBinaries lit).marks = s.marks := marks_clean_eq (by
        unfold unmarkBinaries; dsimp only; rw [← Array.foldl_toList]
        rw [(foldl_markBin 0 _ _).1, M2]) h0 U2
      rw [this]
    have hws : s1.watchesOf (NOT lit) = s.watchesOf (NOT lit) := by rw [M1]; rfl
    rw [hU]
    split
    · exact ⟨rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
    · rename_i hr
      refine ⟨rfl, fun h => absurd h (by simp), fun _ => ?_⟩
      have hr' : (s1.watchesOf (NOT lit)).data.foldl (fun (r : Lit) w =>
          if r != INVALID_LIT then r else if !watchIsBinary w then r
          else if s1.marks.get! (NOT (watchLit w)).toNat == 0 then r else watchLit w) INVALID_LIT ≠ INVALID_LIT := by
        simpa using hr
      rw [← Array.foldl_toList] at hr' ⊢
      generalize hR : (s1.watchesOf (NOT lit)).data.toList.foldl (fun (r : Lit) w =>
          if r != INVALID_LIT then r else if !watchIsBinary w then r
          else if s1.marks.get! (NOT (watchLit w)).toNat == 0 then r else watchLit w) INVALID_LIT = rep at hr'
      rcases replace_fold s1.marks _ _ (by rw [hR]; exact hr') with ⟨h1, -⟩ | ⟨w, hw, hb, hm, he⟩
      · exact absurd rfl h1
      rw [hR] at he
      rw [hws] at hw
      -- the binary clause `(NOT lit ∨ rep)`
      have hD1 : DBin s (NOT lit) rep := ⟨w, hw, hb, he⟩
      -- the binary clause `(lit ∨ NOT rep)`
      rw [M3, he] at hm
      obtain ⟨w', hw', hb', he'⟩ := hMB0 _ hm
      have he'' : watchLit w' = NOT rep := UInt32.toNat_inj.mp he'
      have hD0 : DBin s lit (NOT rep) := ⟨w', hw', hb', he''⟩
      obtain ⟨-, -, hvr, hne1, -, -, -⟩ := D.dbin hD1
      obtain ⟨-, -, hvnr, hne0, -, -, -⟩ := D.dbin hD0
      have hv30 : s.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
      have hr31 : rep.toNat < 2 ^ 31 := by have := validLit_lt hvr; omega
      have hnr31 : (NOT rep).toNat < 2 ^ 31 := by have := validLit_lt hvnr; omega
      have hwcl0 : wcl s lit (binaryWatch (NOT rep)) = [lit, NOT rep] := by
        unfold wcl; rw [ite_eq_left (binary_is_binary _ hnr31), watchLit_binary _ hnr31]
      have hwcl1 : wcl s (NOT lit) (binaryWatch rep) = [NOT lit, rep] := by
        unfold wcl; rw [ite_eq_left (binary_is_binary _ hr31), watchLit_binary _ hr31]
      have hne1' : rep ≠ NOT lit := Ne.symm hne1
      have hne0' : NOT rep ≠ lit := Ne.symm hne0
      refine ⟨fun k hk => ?_, fun k hk => ?_, fun τ hτ _ => ?_, fun _ i hi k hk => ?_⟩
      · have hk0 : k = 0 := by have : k < 1 := hk; omega
        subst hk0
        refine ⟨⟨fun _ => by rw [show (({} : Gates).push true (binaryWatch rep) |>.push false (binaryWatch (NOT rep))).g0[0]!
            = binaryWatch (NOT rep) from rfl, watchLit_binary _ hnr31]; exact hD0, fun h => ?_⟩, ?_⟩
        · rw [show (({} : Gates).push true (binaryWatch rep) |>.push false (binaryWatch (NOT rep))).g0[0]!
            = binaryWatch (NOT rep) from rfl, binary_is_binary _ hnr31] at h; simp at h
        · show binaryWatch (NOT rep) ∈ _
          rw [← he'', binaryWatch_watchLit w' hb']; exact hw'
      · have hk0 : k = 0 := by have : k < 1 := hk; omega
        subst hk0
        refine ⟨⟨fun _ => by rw [show (({} : Gates).push true (binaryWatch rep) |>.push false (binaryWatch (NOT rep))).g1[0]!
            = binaryWatch rep from rfl, watchLit_binary _ hr31]; exact hD1, fun h => ?_⟩, ?_⟩
        · rw [show (({} : Gates).push true (binaryWatch rep) |>.push false (binaryWatch (NOT rep))).g1[0]!
            = binaryWatch rep from rfl, binary_is_binary _ hr31] at h; simp at h
        · show binaryWatch rep ∈ _
          rw [← he, binaryWatch_watchLit w hb]; exact hw
      · cases hrep : τ rep
        · right; refine ⟨0, Nat.zero_lt_one, fun x hx hne => ?_⟩
          rw [show (({} : Gates).push true (binaryWatch rep) |>.push false (binaryWatch (NOT rep))).g1[0]!
            = binaryWatch rep from rfl, hwcl1] at hx
          simp at hx; rcases hx with rfl | rfl
          · exact absurd rfl hne
          · exact hrep
        · left; refine ⟨0, Nat.zero_lt_one, fun x hx hne => ?_⟩
          rw [show (({} : Gates).push true (binaryWatch rep) |>.push false (binaryWatch (NOT rep))).g0[0]!
            = binaryWatch (NOT rep) from rfl, hwcl0] at hx
          simp at hx; rcases hx with rfl | rfl
          · exact absurd rfl hne
          · rw [hτ, hrep]; rfl
      · have hk0 : k = 0 := by have : k < 1 := hk; omega
        have hi0 : i = 0 := by have : i < 1 := hi; omega
        subst hk0 hi0
        rw [show (({} : Gates).push true (binaryWatch rep) |>.push false (binaryWatch (NOT rep))).g0[0]!
            = binaryWatch (NOT rep) from rfl, hwcl0,
          show (({} : Gates).push true (binaryWatch rep) |>.push false (binaryWatch (NOT rep))).g1[0]!
            = binaryWatch rep from rfl, hwcl1]
        left; intro τ hτ
        cases hrep : τ rep
        · left; exact ⟨NOT rep, by simp, hne0', by rw [hτ, hrep]; rfl⟩
        · right; exact ⟨rep, by simp, hne1', hrep⟩

end Gate

end Solver
end LeanKissat
