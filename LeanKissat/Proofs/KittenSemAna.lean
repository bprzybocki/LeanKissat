import LeanKissat.Proofs.KittenSemAssign

/-!
# Kitten proofs: conflict analysis and the semantic invariants

The clause learned by `analyze` follows from the clauses resolved during the analysis (the
conflict and the reasons of the resolved literals): every assignment that satisfies them
satisfies the negated first UIP or a literal of the learned clause below the conflict level.
Learning this clause, backtracking and assigning the negated UIP keep the semantic invariant and
the search invariants.
-/

namespace LeanKissat
namespace Kitten

/-! ### The marked variables below the conflict level -/

/-- Every marked variable below the conflict level has a literal in the clause being learned. -/
def AnaMK (k0 : Kitten) (M : Array Bool) (K : Array UInt32) : Prop :=
  ∀ v : Nat, M[v]! = true → k0.levels[v]! < k0.level →
    ∃ i, 1 ≤ i ∧ i < K.size ∧ K[i]!.toNat / 2 = v

theorem AnaMK.push {k0 : Kitten} {M : Array Bool} {K : Array UInt32} (h : AnaMK k0 M K)
    (hpos : 1 ≤ K.size) {x : UInt32} (K' : Array UInt32)
    (hK : (1 < K.size ∧ K' = (K.set! 1 x).push K[1]!) ∨ K' = K.push x) :
    AnaMK k0 (M.set! (x.toNat / 2) true) K' := by
  intro v hv hl
  rw [gs] at hv
  split at hv
  · rename_i e
    rcases hK with ⟨h1, rfl⟩ | rfl
    · exact ⟨1, Nat.le_refl _, by simp; omega, by
        rw [gpush_lt _ _ (by simp; omega), gs_self _ _ _ h1]; exact e.1⟩
    · exact ⟨K.size, hpos, by simp, by rw [gpush_eq]; exact e.1⟩
  · obtain ⟨i, hi1, hi2, ei⟩ := h v hv hl
    rcases hK with ⟨h1, rfl⟩ | rfl
    · by_cases e1 : i = 1
      · subst e1
        exact ⟨K.size, hpos, by simp, by
          have := gpush_eq (K.set! 1 x) K[1]!; simp only [Array.size_set!] at this
          rw [this]; exact ei⟩
      · exact ⟨i, hi1, by simp; omega, by rw [gset_push_lt K x _ hi2 e1]; exact ei⟩
    · exact ⟨i, hi1, by simp; omega, by rw [gpush_lt _ _ hi2]; exact ei⟩

theorem AnaMK.mark {k0 : Kitten} {M : Array Bool} {K : Array UInt32} (h : AnaMK k0 M K) {x : Nat}
    (hx : ¬ k0.levels[x]! < k0.level) : AnaMK k0 (M.set! x true) K := by
  intro v hv hl
  rw [gs] at hv
  split at hv
  · rename_i e; rw [← e.1] at hl; exact absurd hl hx
  · exact h v hv hl

theorem AnaMK.mono {k0 : Kitten} {M M' : Array Bool} {K : Array UInt32} (h : AnaMK k0 M' K)
    (hm : ∀ v : Nat, M[v]! = true → M'[v]! = true) : AnaMK k0 M K :=
  fun v hv hl => h v (hm v hv) hl

/-! ### The literal loop of the analysis -/

/-- `anaLits_spec`, which also keeps the literals of the marked variables below the conflict
  level in the clause being learned. -/
theorem anaLits_mk (k0 : Kitten) (h : KS k0) (hkt : KT k0) (R : Array UInt32) (c p n : Nat)
    (hp : p ≤ k0.trail.size) :
    ∀ i (M : Array Bool) (A K : Array UInt32) (op jump size : UInt32), i ≤ n →
      MarkP k0.marks.size (AVar k0) M A → KlP k0 M K jump size → AnaMK k0 M K →
      op.toNat = cntL k0.trail k0.levels k0.level M p →
      (∀ t, i ≤ t → t < n → M[clit k0.klauses c t / 2]! = true ∨ ACond k0 p (clit k0.klauses c t)) →
      ∃ (M' : Array Bool) (A' K' : Array UInt32) (op' jump' size' : UInt32),
        (anSt k0 M A R K).anaLits c k0.level i n op jump size = (anSt k0 M' A' R K', op', jump', size') ∧
        MarkP k0.marks.size (AVar k0) M' A' ∧ KlP k0 M' K' jump' size' ∧ AnaMK k0 M' K' ∧
        op'.toNat = cntL k0.trail k0.levels k0.level M' p ∧
        (∀ v : Nat, M[v]! = true → M'[v]! = true) ∧
        (∀ t, i ≤ t → t < n → M'[clit k0.klauses c t / 2]! = true) := by
  intro i
  induction hn : n - i generalizing i with
  | zero =>
    intro M A K op jump size hi hM hK hMK hop _
    refine ⟨M, A, K, op, jump, size, ?_, hM, hK, hMK, hop, fun _ h => h, fun t h1 h2 => by omega⟩
    rw [anaLits, ite_eq_right (by omega)]
  | succ d ih =>
    intro M A K op jump size hi hM hK hMK hop hc
    have hi' : i < n := by omega
    have hlp := h.lits_le_pow
    have hlm : k0.lits / 2 ≤ k0.marks.size := by rw [h.marks_size]; have := h.lits_le; omega
    have htp := h.trail_lt_pow
    have hev : k0.lits % 2 = 0 := by rw [h.lits_eq]; omega
    have hnd : ∀ a b, a < p → b < p → k0.trail[a]!.toNat / 2 = clit k0.klauses c i / 2 →
        k0.trail[b]!.toNat / 2 = clit k0.klauses c i / 2 → a = b := fun a b ha hb ea eb =>
      Classical.byContradiction fun hab =>
        hkt.trail_nodup a b (by omega) (by omega) hab (by rw [ea, eb])
    rw [anaLits, ite_eq_left hi']
    dsimp only
    have em : (anSt k0 M A R K).marks = M := rfl
    have el : (anSt k0 M A R K).levels = k0.levels := rfl
    have ek : (anSt k0 M A R K).klause = K := rfl
    rw [em, klit_var, el]
    split
    · rename_i hm
      obtain ⟨M', A', K', op', jump', size', e, h1, h2, h2', h3, h4, h5⟩ :=
        ih (i + 1) (by omega) M A K op jump size (by omega) hM hK hMK hop
          (fun t h1 h2 => hc t (by omega) h2)
      refine ⟨M', A', K', op', jump', size', e, h1, h2, h2', h3, h4, fun t h1' h2' => ?_⟩
      by_cases ht : t = i
      · subst ht; exact h4 _ hm
      · exact h5 t (by omega) h2'
    · rename_i hm
      have hm' : M[clit k0.klauses c i / 2]! = false := Bool.eq_false_iff.mpr hm
      have hac : ACond k0 p (clit k0.klauses c i) := by
        rcases hc i (Nat.le_refl _) hi' with e | e
        · rw [hm'] at e; exact absurd e (by decide)
        · exact e
      obtain ⟨hx, hv, hlev⟩ := hac
      have hxs : clit k0.klauses c i / 2 < k0.marks.size := by omega
      have hx32 : clit k0.klauses c i / 2 < 2 ^ 32 := by omega
      have hM' := hM.mark hxs hx32 hm' ⟨by omega, (h.vals.var (by rw [h.lits_eq]; omega)
        (by rw [hv]; decide)).2⟩
      have hMs : clit k0.klauses c i / 2 < M.size := by rw [hM.size]; exact hxs
      have hmono : ∀ v : Nat, M[v]! = true → (M.set! (clit k0.klauses c i / 2) true)[v]! = true :=
        fun v hv' => by rw [gs]; split
                        · rfl
                        · exact hv'
      have hMx : (M.set! (clit k0.klauses c i / 2) true)[clit k0.klauses c i / 2]! = true :=
        gs_self _ _ _ hMs
      have hcnt := cntL_set k0.trail k0.levels k0.level M hm' hMs p hnd
      have hc' : ∀ t, i + 1 ≤ t → t < n →
          (M.set! (clit k0.klauses c i / 2) true)[clit k0.klauses c t / 2]! = true ∨
            ACond k0 p (clit k0.klauses c t) := fun t h1 h2 => by
        rcases hc t (by omega) h2 with e | e
        · exact Or.inl (hmono _ e)
        · exact Or.inr e
      have fin : ∀ (M' : Array Bool), (∀ v : Nat, (M.set! (clit k0.klauses c i / 2) true)[v]! = true → M'[v]! = true) →
          (∀ t, i + 1 ≤ t → t < n → M'[clit k0.klauses c t / 2]! = true) →
          (∀ v : Nat, M[v]! = true → M'[v]! = true) ∧
          (∀ t, i ≤ t → t < n → M'[clit k0.klauses c t / 2]! = true) := fun M' a b =>
        ⟨fun v hv' => a v (hmono v hv'), fun t h1 h2 => by
          by_cases ht : t = i
          · subst ht; exact a _ hMx
          · exact b t (by omega) h2⟩
      split
      · -- below the conflict level: the literal goes to the learned clause
        rename_i hlt0
        have hlt : k0.levels[clit k0.klauses c i / 2]! < k0.level := hlt0
        have hsz : size.toNat + 1 < 2 ^ 32 := by have := hK.size_le hev; have := hK.size; omega
        have hop' : op.toNat = cntL k0.trail k0.levels k0.level (M.set! (clit k0.klauses c i / 2) true) p := by
          rw [hcnt, ite_eq_right (fun e => by rw [e.1] at hlt; exact absurd hlt (UInt32.lt_irrefl _))]
          omega
        have hx' : (k0.klit c i).toNat < k0.lits := hx
        have hv' : k0.values[(k0.klit c i).toNat]! = -1 := hv
        have hl' : k0.levels[(k0.klit c i).toNat / 2]! < k0.level := hlt
        have hM0 : M[(k0.klit c i).toNat / 2]! = false := hm'
        have hMs' : (k0.klit c i).toNat / 2 < M.size := hMs
        split
        · rename_i hgt
          split
          · rename_i h1s
            have hK' := hK.push hx' hv' hl' hM0 hMs' hsz _ _ (Or.inl ⟨hgt, h1s, rfl, rfl⟩)
            have h1K : 1 < K.size := by
              have : 1 < size.toNat := by simpa [UInt32.lt_iff_toNat_lt] using h1s
              have := hK.size; omega
            have hMK' := hMK.push (x := k0.klit c i) hK.pos _ (Or.inl ⟨h1K, rfl⟩)
            obtain ⟨M', A', K', op', jump', size', e, h1, h2, h2', h3, h4, h5⟩ :=
              ih (i + 1) (by omega) _ _ _ op _ (size + 1) (by omega) hM' hK' hMK' hop' hc'
            exact ⟨M', A', K', op', jump', size', e, h1, h2, h2', h3, fin M' h4 h5⟩
          · rename_i h1s
            have hK' := hK.push hx' hv' hl' hM0 hMs' hsz _ _ (Or.inr (Or.inl ⟨hgt, h1s, rfl, rfl⟩))
            have hMK' := hMK.push (x := k0.klit c i) hK.pos _ (Or.inr rfl)
            obtain ⟨M', A', K', op', jump', size', e, h1, h2, h2', h3, h4, h5⟩ :=
              ih (i + 1) (by omega) _ _ _ op _ (size + 1) (by omega) hM' hK' hMK' hop' hc'
            exact ⟨M', A', K', op', jump', size', e, h1, h2, h2', h3, fin M' h4 h5⟩
        · rename_i hgt
          have hK' := hK.push hx' hv' hl' hM0 hMs' hsz _ _ (Or.inr (Or.inr ⟨hgt, rfl, rfl⟩))
          have hMK' := hMK.push (x := k0.klit c i) hK.pos _ (Or.inr rfl)
          obtain ⟨M', A', K', op', jump', size', e, h1, h2, h2', h3, h4, h5⟩ :=
            ih (i + 1) (by omega) _ _ _ op _ (size + 1) (by omega) hM' hK' hMK' hop' hc'
          exact ⟨M', A', K', op', jump', size', e, h1, h2, h2', h3, fin M' h4 h5⟩
      · -- on the conflict level: one more open variable
        rename_i hlt0
        have hlt : ¬ k0.levels[clit k0.klauses c i / 2]! < k0.level := hlt0
        have heq : k0.levels[clit k0.klauses c i / 2]! = k0.level := by
          rcases hlev with e | e
          · exact absurd e hlt
          · exact e.1
        have hex : ∃ j, j < p ∧ k0.trail[j]!.toNat / 2 = clit k0.klauses c i / 2 := by
          rcases hlev with e | e
          · exact absurd e hlt
          · exact e.2
        have hop1 : (op + 1).toNat = op.toNat + 1 := by
          rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]
          have := cntL_le k0.trail k0.levels k0.level M p; omega
        have hop' : (op + 1).toNat =
            cntL k0.trail k0.levels k0.level (M.set! (clit k0.klauses c i / 2) true) p := by
          rw [hcnt, ite_eq_left ⟨heq, hex⟩, hop1, hop]
        obtain ⟨M', A', K', op', jump', size', e, h1, h2, h2', h3, h4, h5⟩ :=
          ih (i + 1) (by omega) _ _ K (op + 1) jump size (by omega) hM' (hK.mono hmono)
            (hMK.mark hlt) hop' hc'
        exact ⟨M', A', K', op', jump', size', e, h1, h2, h2', h3, fin M' h4 h5⟩

/-! ### The semantics of the clause being learned -/

/-- The assignment `σ` satisfies a literal of the clause being learned (after the placeholder)
  or falsifies the trail literal of a marked variable of the conflict level below position `p`. -/
def AnaW (k0 : Kitten) (p : Nat) (M : Array Bool) (K : Array UInt32) (σ : Nat → Bool) : Prop :=
  (∃ i, 1 ≤ i ∧ i < K.size ∧ LitT σ K[i]!.toNat) ∨
  ∃ i, i < p ∧ M[k0.trail[i]!.toNat / 2]! = true ∧
    k0.levels[k0.trail[i]!.toNat / 2]! = k0.level ∧ ¬ LitT σ k0.trail[i]!.toNat

/-- Two false literals of the same variable are equal. -/
private theorem ana_eq_of_false {V : Array Int8} {lits : Nat} (h : ValsP V lits) {a b : Nat}
    (e : a / 2 = b / 2) (ha : V[a]! = -1) (hb : V[b]! = -1) : a = b := by
  rcases same_var e with e' | e'
  · exact e'
  · rw [e', h.neg, hb] at ha; exact absurd ha (by decide)

/-- A false literal of the variable of a true literal is its negation. -/
private theorem ana_eq_xor_of_true {V : Array Int8} {a b : Nat}
    (e : a / 2 = b / 2) (ha : V[a]! = -1) (hb : V[b]! = 1) : a = b ^^^ 1 := by
  rcases same_var e with e' | e'
  · rw [e', hb] at ha; exact absurd ha (by decide)
  · exact e'

/-- A true literal of a clause being analyzed, with a marked variable, gives a witness. -/
theorem AnaW.of_lit {k0 : Kitten} (h : KS k0) (hkt : KT k0) {p : Nat} (hp : p ≤ k0.trail.size)
    {M : Array Bool} {K : Array UInt32} {jump size : UInt32} (hK : KlP k0 M K jump size)
    (hMK : AnaMK k0 M K) {l : Nat} (hac : ACond k0 p l) (hm : M[l / 2]! = true)
    {σ : Nat → Bool} (hl : LitT σ l) : AnaW k0 p M K σ := by
  obtain ⟨_, hv, hlev⟩ := hac
  rcases hlev with hlt | ⟨heq, i, hi, ei⟩
  · obtain ⟨j, hj1, hj2, ej⟩ := hMK _ hm hlt
    have e := ana_eq_of_false h.vals ej (hK.lit j hj1 hj2).2.1 hv
    exact Or.inl ⟨j, hj1, hj2, by rw [e]; exact hl⟩
  · have e := ana_eq_xor_of_true ei.symm hv (hkt.trail_true i (by omega))
    refine Or.inr ⟨i, hi, by rw [ei]; exact hm, by rw [ei]; exact heq, ?_⟩
    rw [e, litT_xor] at hl; exact hl

/-- A witness stays one when more variables are marked. -/
theorem AnaW.mono {k0 : Kitten} (h : KS k0) {p : Nat} {M M' : Array Bool} {K K' : Array UInt32}
    {jump size jump' size' : UInt32} (hK : KlP k0 M K jump size) (hK' : KlP k0 M' K' jump' size')
    (hMK' : AnaMK k0 M' K') (hm : ∀ v : Nat, M[v]! = true → M'[v]! = true) {σ : Nat → Bool}
    (hw : AnaW k0 p M K σ) : AnaW k0 p M' K' σ := by
  rcases hw with ⟨i, hi1, hi2, hl⟩ | ⟨i, hi, hmi, hli, hni⟩
  · obtain ⟨_, hv, hlt, hmk, _⟩ := hK.lit i hi1 hi2
    obtain ⟨j, hj1, hj2, ej⟩ := hMK' _ (hm _ hmk) hlt
    have e := ana_eq_of_false h.vals ej (hK'.lit j hj1 hj2).2.1 hv
    exact Or.inl ⟨j, hj1, hj2, by rw [e]; exact hl⟩
  · exact Or.inr ⟨i, hi, hm _ hmi, hli, hni⟩

/-! ### The main loop of the analysis -/

/-- `anaLoop_spec` with the semantics of the learned clause: if every assignment satisfying the
  resolved clauses `R` gives a witness or satisfies only literals of `reason` of the analyzed
  kind, then every assignment satisfying the final resolved clauses satisfies a literal of the
  clause being learned or falsifies the first UIP. The resolved clauses are not empty. -/
theorem anaLoop_sem (k0 : Kitten) (h : KS k0) (hkt : KT k0) (hL : k0.level ≠ 0) :
    ∀ p (M : Array Bool) (A R K : Array UInt32) (reason op jump size : UInt32),
      MarkP k0.marks.size (AVar k0) M A → KlP k0 M K jump size → AnaMK k0 M K →
      op.toNat = cntL k0.trail k0.levels k0.level M p → p ≤ k0.trail.size →
      IsClK k0 reason.toNat → csize k0.klauses reason.toNat ≠ 0 →
      (∀ t, t < csize k0.klauses reason.toNat → M[clit k0.klauses reason.toNat t / 2]! = true ∨
        ACond k0 p (clit k0.klauses reason.toNat t)) →
      (1 ≤ op.toNat ∨ ∃ t, t < csize k0.klauses reason.toNat ∧ ∃ i, i < p ∧
        k0.trail[i]!.toNat / 2 = clit k0.klauses reason.toNat t / 2 ∧
        k0.levels[clit k0.klauses reason.toNat t / 2]! = k0.level) →
      (∀ y ∈ R, IsClK k0 y.toNat ∧ csize k0.klauses y.toNat ≠ 0) → R.size + p ≤ k0.trail.size →
      (∀ σ, (∀ y ∈ R, SatC σ k0.klauses y.toNat) → AnaW k0 p M K σ ∨
        ∀ t, t < csize k0.klauses reason.toNat → LitT σ (clit k0.klauses reason.toNat t) →
          ACond k0 p (clit k0.klauses reason.toNat t)) →
      ∃ (M' : Array Bool) (A' R' K' : Array UInt32) (jump' size' : UInt32) (q : Nat),
        (anSt k0 M A R K).anaLoop k0.level reason p op jump size =
          (anSt k0 M' A' R' K', k0.trail[q]!, jump') ∧
        MarkP k0.marks.size (AVar k0) M' A' ∧ KlP k0 M' K' jump' size' ∧
        (∀ y ∈ R', IsClK k0 y.toNat ∧ csize k0.klauses y.toNat ≠ 0) ∧
        R'.size ≤ k0.trail.size + 1 ∧
        q < k0.trail.size ∧ k0.levels[k0.trail[q]!.toNat / 2]! = k0.level ∧
        M'[k0.trail[q]!.toNat / 2]! = true ∧
        ∀ σ, (∀ y ∈ R', SatC σ k0.klauses y.toNat) →
          (∃ i, 1 ≤ i ∧ i < K'.size ∧ LitT σ K'[i]!.toNat) ∨ ¬ LitT σ k0.trail[q]!.toNat := by
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
  intro M A R K reason op jump size hM hK hMK hop hp hr hrne hc h6 hR hRs hpre
  obtain ⟨M1, A1, K1, op1, jump1, size1, e, hM1, hK1, hMK1, hop1, hmono, hall⟩ :=
    anaLits_mk k0 h hkt (R.push reason) reason.toNat p (csize k0.klauses reason.toNat) hp 0 M A K
      op jump size (Nat.zero_le _) hM hK hMK hop (fun t _ ht => hc t ht)
  -- a witness after resolving `reason`
  have hW1 : ∀ σ, (∀ y ∈ R.push reason, SatC σ k0.klauses y.toNat) → AnaW k0 p M1 K1 σ := by
    intro σ hσ
    rcases hpre σ (fun y hy => hσ y (Array.mem_push_of_mem _ hy)) with hw | hlits
    · exact hw.mono h hK hK1 hMK1 hmono
    · obtain ⟨t, ht, hlt⟩ := hσ reason (Array.mem_push_self ..)
      exact AnaW.of_lit h hkt hp hK1 hMK1 (hlits t ht hlt) (hall t (Nat.zero_le _) ht) hlt
  -- some marked variable on the conflict level below `p`
  have hpos : 1 ≤ cntL k0.trail k0.levels k0.level M1 p := by
    rcases h6 with h6 | ⟨t, ht, i, hi, ei, el⟩
    · have := cntL_mono k0.trail k0.levels k0.level M M1 hmono p; omega
    · exact cntL_pos_of _ _ _ _ p ⟨i, hi, by rw [ei]; exact hall t (Nat.zero_le _) ht, by rw [ei]; exact el⟩
  obtain ⟨i0, hi0, hm0, hl0⟩ := cntL_pos _ _ _ _ p hpos
  have hp0 : p ≠ 0 := by omega
  rw [anaLoop_unfold k0 M A R K reason op jump size p M1 A1 K1 op1 jump1 size1 e hp0]
  obtain ⟨q, hq, eq, hmq, hgap⟩ := findMarked_spec (anSt k0 M1 A1 (R.push reason) K1) p ⟨i0, hi0, hm0⟩
  have hmq' : M1[k0.trail[q]!.toNat / 2]! = true := hmq
  have hgap' : ∀ i, q < i → i < p → M1[k0.trail[i]!.toNat / 2]! = false := hgap
  have eq' : (anSt k0 M1 A1 (R.push reason) K1).findMarked p = (k0.trail[q]!, q) := eq
  rw [eq']
  dsimp only
  have hiq : i0 ≤ q := Classical.byContradiction fun hn => by
    have := hgap' i0 (by omega) hi0; rw [hm0] at this; exact absurd this (by decide)
  have hqT : q < k0.trail.size := by omega
  have hlq : k0.levels[k0.trail[q]!.toNat / 2]! = k0.level :=
    UInt32.le_antisymm (hkt.level_le q hqT) (by rw [← hl0]; exact hkt.sorted i0 q hiq hqT)
  have hcq : cntL k0.trail k0.levels k0.level M1 p = cntL k0.trail k0.levels k0.level M1 q + 1 := by
    rw [cntL_gap _ _ _ _ q p hq hgap']
    simp only [cntL]
    rw [ite_eq_left ⟨hmq', hlq⟩]
  have hop1' : (op1 - 1).toNat = cntL k0.trail k0.levels k0.level M1 q := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega)]
    simp only [UInt32.reduceToNat]; omega
  have hR1 : ∀ y ∈ R.push reason, IsClK k0 y.toNat ∧ csize k0.klauses y.toNat ≠ 0 := fun y hy => by
    rcases Array.mem_push.mp hy with hy | hy
    · exact hR y hy
    · subst hy; exact ⟨hr, hrne⟩
  -- a witness below the marked position `q`, or the trail literal at `q` is false
  have hWq : ∀ σ, (∀ y ∈ R.push reason, SatC σ k0.klauses y.toNat) →
      AnaW k0 q M1 K1 σ ∨ ¬ LitT σ k0.trail[q]!.toNat := by
    intro σ hσ
    rcases hW1 σ hσ with hw | ⟨i, hi, hmi, hli, hni⟩
    · exact Or.inl (Or.inl hw)
    · have hiq : i ≤ q := Classical.byContradiction fun hn => by
        have := hgap' i (by omega) hi; rw [hmi] at this; exact absurd this (by decide)
      by_cases e : i = q
      · subst e; exact Or.inr hni
      · exact Or.inl (Or.inr ⟨i, by omega, hmi, hli, hni⟩)
  split
  · -- the first UIP
    rename_i hz
    have hz' : cntL k0.trail k0.levels k0.level M1 q = 0 := by
      have : op1 - 1 = 0 := by simpa using hz
      rw [← hop1', this]; rfl
    refine ⟨M1, A1, R.push reason, K1, jump1, size1, q, rfl, hM1, hK1, hR1,
      by simp; omega, hqT, hlq, hmq', fun σ hσ => ?_⟩
    rcases hWq σ hσ with (hw | ⟨i, hi, hmi, hli, _⟩) | hn
    · exact Or.inl hw
    · have := cntL_pos_of _ _ _ _ q ⟨i, hi, hmi, hli⟩; omega
    · exact Or.inr hn
  · rename_i hne
    have hne' : 1 ≤ (op1 - 1).toNat := by
      have h1 : op1 - 1 ≠ 0 := by simpa using hne
      have h2 : (op1 - 1).toNat ≠ 0 := fun e' => h1 (UInt32.toNat_inj.mp (by rw [e']; rfl))
      omega
    -- the reason of the UIP
    have hlq0 : k0.levels[k0.trail[q]!.toNat / 2]! ≠ 0 := by rw [hlq]; exact hL
    have hro : ReasonOK k0 q := by
      rcases hkt.reason q hqT hlq0 with hinv | hro
      · exfalso
        obtain ⟨j, hj, hmj, hlj⟩ := cntL_pos _ _ _ _ q (by rw [← hop1']; exact hne')
        have := hkt.decision q hqT hlq0 hinv j hj
        rw [hlj, hlq] at this
        exact UInt32.lt_irrefl _ this
      · exact hro
    obtain ⟨r1, r2, r3⟩ := hro
    have hac : ∀ t, t < csize k0.klauses k0.reasons[k0.trail[q]!.toNat / 2]!.toNat →
        clit k0.klauses k0.reasons[k0.trail[q]!.toNat / 2]!.toNat t ≠ k0.trail[q]!.toNat →
        ACond k0 q (clit k0.klauses k0.reasons[k0.trail[q]!.toNat / 2]!.toNat t) := by
      intro t ht et
      obtain ⟨d1, d2⟩ := r3 t ht et
      refine ⟨h.arena.lit_lt _ r1 t ht, d1, ?_⟩
      rcases d2 with d2 | ⟨i', hi', hi'1, hi'2⟩
      · left; rw [← hlq]; exact d2
      · have hle := hkt.level_le i' hi'1
        rw [hi'2] at hle
        rcases UInt32.lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, i', hi', hi'2⟩
    obtain ⟨j0, _, hj0s, _⟩ := r2
    obtain ⟨M', A', R', K', jump', size', q', e', h1, h2, h3, h4, h5, h6', h7, h8⟩ :=
      ih q hq M1 A1 (R.push reason) K1 k0.reasons[(k0.trail[q]! / 2).toNat]! (op1 - 1) jump1 size1
        hM1 hK1 hMK1 hop1' (by omega) (by rw [toNat_div_two]; exact r1)
        (by rw [toNat_div_two]; omega)
        (fun t ht => by
          rw [toNat_div_two] at ht ⊢
          by_cases et : clit k0.klauses k0.reasons[k0.trail[q]!.toNat / 2]!.toNat t = k0.trail[q]!.toNat
          · left; rw [et]; exact hmq'
          · right; exact hac t ht et)
        (Or.inl hne') hR1 (by simp; omega)
        (fun σ hσ => by
          rw [toNat_div_two]
          rcases hWq σ hσ with hw | hn
          · exact Or.inl hw
          · right
            intro t ht hlt
            exact hac t ht (fun et => hn (by rw [← et]; exact hlt)))
    exact ⟨M', A', R', K', jump', size', q', e', h1, h2, h3, h4, h5, h6', h7, h8⟩

/-- The main loop of the analysis from the conflict, with the semantics of the learned clause. -/
theorem anaLoop_init_sem {k0 : Kitten} (h : KS k0) (hkt : KT k0) (hL : k0.level ≠ 0)
    {conflict : UInt32} (hc : ConflictOK k0 conflict.toNat) :
    ∃ (M' : Array Bool) (A' R' K' : Array UInt32) (jump' size' : UInt32) (q : Nat),
      ({ k0 with klause := k0.klause.push INVALID } : Kitten).anaLoop k0.level conflict
          k0.trail.size 0 0 1 = (anSt k0 M' A' R' K', k0.trail[q]!, jump') ∧
      MarkP k0.marks.size (AVar k0) M' A' ∧ KlP k0 M' K' jump' size' ∧
      (∀ y ∈ R', IsClK k0 y.toNat ∧ csize k0.klauses y.toNat ≠ 0) ∧
      R'.size ≤ k0.trail.size + 1 ∧
      q < k0.trail.size ∧ k0.levels[k0.trail[q]!.toNat / 2]! = k0.level ∧
      M'[k0.trail[q]!.toNat / 2]! = true ∧
      ∀ σ, (∀ y ∈ R', SatC σ k0.klauses y.toNat) →
        (∃ i, 1 ≤ i ∧ i < K'.size ∧ LitT σ K'[i]!.toNat) ∨ ¬ LitT σ k0.trail[q]!.toNat := by
  have e0 := anSt_init k0 h.analyzed h.resolved
  rw [h.klause] at e0 ⊢
  rw [← e0]
  have hk1 : (#[] : Array UInt32).push INVALID = #[INVALID] := rfl
  rw [hk1]
  obtain ⟨c1, c2, ⟨j, hj, hjl⟩⟩ := hc
  have hac : ∀ t, t < csize k0.klauses conflict.toNat →
      ACond k0 k0.trail.size (clit k0.klauses conflict.toNat t) := by
    intro t ht
    have hv := c2 t ht
    have hv0 : k0.values[clit k0.klauses conflict.toNat t]! ≠ 0 := by rw [hv]; decide
    obtain ⟨hl, hon⟩ := hkt.lit_assigned h hv0
    refine ⟨hl, hv, ?_⟩
    rcases hon with ⟨i, hi, e⟩ | e
    · have := hkt.level_le i hi
      rw [e] at this
      rcases UInt32.lt_or_eq_of_le this with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, i, hi, e⟩
    · left; rw [e]; exact UInt32.lt_iff_toNat_lt.mpr (by
        have : k0.level.toNat ≠ 0 := fun e' => hL (UInt32.toNat_inj.mp (by rw [e']; rfl))
        simp only [UInt32.toNat_zero]; omega)
  apply anaLoop_sem k0 h hkt hL k0.trail.size k0.marks #[] #[] #[INVALID] conflict 0 0 1
  · exact ⟨rfl, fun v hv => absurd hv (by rw [h.marks v]; decide),
      fun i hi => absurd hi (by simp), fun i j hi => absurd hi (by simp)⟩
  · exact ⟨by simp, by simp, fun i h1 h2 => absurd h2 (by simp; omega),
      fun i j h1 h2 h3 => absurd h3 (by simp; omega), fun _ => rfl, fun h' => absurd h' (by simp)⟩
  · exact fun v hv => absurd hv (by rw [h.marks v]; decide)
  · rw [cntL_false _ _ _ h.marks]; rfl
  · exact Nat.le_refl _
  · exact c1
  · omega
  · exact fun t ht => Or.inr (hac t ht)
  · right
    have hv := c2 j hj
    have hv0 : k0.values[clit k0.klauses conflict.toNat j]! ≠ 0 := by rw [hv]; decide
    rcases (hkt.lit_assigned h hv0).2 with ⟨i, hi, e⟩ | e
    · exact ⟨j, hj, i, hi, e, hjl⟩
    · rw [hjl] at e; exact absurd e hL
  · intro y hy; simp at hy
  · simp
  · exact fun σ _ => Or.inr fun t ht _ => hac t ht

/-! ### Learning the clause -/

/-- The semantic invariant (in status 0) carries over to a state whose arena has the non-empty
  learned clause `K` with antecedents `R` appended, if every assignment satisfying the clauses `R`
  satisfies a literal of `K`, and whose other fields read by the invariant are the same (with
  more units). -/
theorem ksemU_ana_learn {k k' : Kitten} (h : KS k) (hsem : KSemU k)
    (hA : AntOK k.antecedents k.klauses) (hs : k.status = 0) {K R : Array UInt32}
    (hK : K.size < 2 ^ 32) (hK1 : 1 ≤ K.size) (hRa : lAux k.antecedents R < 2 ^ 32)
    (hR : ∀ y ∈ R, IsClK k y.toNat ∧ csize k.klauses y.toNat ≠ 0)
    (hsat : ∀ σ, (∀ y ∈ R, SatC σ k.klauses y.toNat) → ∃ i, i < K.size ∧ LitT σ K[i]!.toNat)
    (hcl : k'.klauses = lArena k.antecedents k.klauses K R)
    (ha : k'.antecedents = k.antecedents) (hv : k'.values = k.values) (hl : k'.levels = k.levels)
    (hr : k'.reasons = k.reasons) (hu : ∀ u ∈ k.units, u ∈ k'.units)
    (hi : k'.inconsistent = k.inconsistent) (hst : k'.status = k.status)
    (he : k'.endOriginalRef = k.endOriginalRef) (hlits : k'.lits = k.lits) : KSemU k' := by
  have hp := h.arena.parse
  have hKe := Keeps.lArena (ant := k.antecedents) (A := k.klauses) K R hp hK hRa
  have hNe := NewL.lArena (ant := k.antecedents) (A := k.klauses) K R hp hK hRa
  have hcl' := isCl_lArena k.antecedents k.klauses K R hp hK hRa
  have hsn : ∀ σ, (∀ y ∈ R, SatC σ k.klauses y.toNat) →
      SatC σ (lArena k.antecedents k.klauses K R) k.klauses.size := by
    intro σ hσ
    obtain ⟨i, hi, hl⟩ := hsat σ hσ
    exact ⟨i, by rw [csize_lArena_new _ _ _ _ hK]; exact hi, by
      rw [clit_lArena_new _ _ _ _ hi]; exact hl⟩
  have hnew : ∀ c, IsCl k.antecedents (lArena k.antecedents k.klauses K R) c →
      ¬ IsCl k.antecedents k.klauses c → c = k.klauses.size := fun c hc hn => by
    rcases (hcl' c).mp hc with e | e
    · exact absurd e hn
    · exact e
  -- with antecedent tracking, the antecedents of the new clause are the clauses `R`
  have haux : k.antecedents = true →
      (lArena k.antecedents k.klauses K R)[k.klauses.size]!.toNat = R.size := by
    intro ha'
    have hlx : lAux k.antecedents R = R.size := by unfold lAux; rw [ha']; rfl
    rw [lArena_aux, hlx, toNat_ofNat_lt (by omega)]
  have hantj : k.antecedents = true → ∀ j, j < R.size →
      antRef (lArena k.antecedents k.klauses K R) k.klauses.size j = R[j]!.toNat := by
    intro ha' j hj
    have hlx : lAux k.antecedents R = R.size := by unfold lAux; rw [ha']; rfl
    unfold antRef
    rw [csize_lArena_new _ _ _ _ hK, lArena_R _ _ _ _ (by rw [hlx]; exact hj)]
  have hmemR : ∀ j, j < R.size → R[j]! ∈ R := fun j hj => by
    rw [getElem!_pos R j hj]; exact Array.getElem_mem hj
  have hRidx : ∀ y ∈ R, ∃ j, j < R.size ∧ R[j]! = y := fun y hy => by
    obtain ⟨j, hj, e⟩ := Array.mem_iff_getElem.mp hy
    exact ⟨j, hj, by rw [getElem!_pos R j hj]; exact e⟩
  have hnc : ∀ c, IsClK k' c → ¬ IsClK k c → c = k.klauses.size := fun c hc hn => by
    have hc' : IsCl k.antecedents (lArena k.antecedents k.klauses K R) c := by
      have := hc; unfold IsClK at this; rw [ha, hcl] at this; exact this
    exact hnew c hc' hn
  have hold : ∀ c, IsClK k c → IsClK k' c := fun c hc => by
    show IsCl k'.antecedents k'.klauses c
    rw [ha, hcl]; exact (hcl' c).mpr (Or.inl hc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha, hcl]
    refine hsem.sound.step hKe hNe fun c hc hn σ hσ => ?_
    obtain rfl := hnew c hc hn
    exact hsn σ fun y hy => hσ _ (hR y hy).1
  · rw [ha, hcl]
    refine hsem.antSound.step hA hKe fun c hc hn ha' _ σ hσ => ?_
    obtain rfl := hnew c hc hn
    refine hsn σ fun y hy => ?_
    obtain ⟨j, hj, rfl⟩ := hRidx y hy
    have := hσ j (by rw [haux ha']; exact hj)
    rw [hantj ha' j hj] at this
    exact (hKe.satC (hR _ (hmemR j hj)).1 σ).mp this
  · rw [ha, hcl]
    refine hsem.antNE.step hA hKe fun c hc hn ha' _ j hj => ?_
    obtain rfl := hnew c hc hn
    rw [haux ha'] at hj
    rw [hantj ha' j hj, hKe.size _ (hR _ (hmemR j hj)).1]
    exact (hR _ (hmemR j hj)).2
  · intro v hv1 hv2 hv3
    rw [hlits] at hv1; rw [hv] at hv2; rw [hl] at hv3
    exact (hsem.root v hv1 hv2 hv3).ext hr hu ha (by rw [hcl]; exact Ext.lArena hp _ _ hK hRa) hv
  · intro hne σ hσ
    rw [hi] at hne; rw [ha, hcl] at hσ
    exact hsem.inc hne σ (hKe.satAll hσ)
  · intro ha' hne
    rw [ha] at ha'; rw [hi] at hne ⊢; rw [hcl]
    rcases h.inc with e | hc
    · exact absurd e hne
    · rw [csize_lArena_old _ _ _ _ hp hc]; exact hsem.incAnt ha' hne
  · intro c hc hs0
    rw [hi]
    by_cases ho : IsClK k c
    · exact hsem.empty c ho (by rw [hcl, csize_lArena_old _ _ _ _ hp ho] at hs0; exact hs0)
    · obtain rfl := hnc c hc ho
      rw [hcl, csize_lArena_new _ _ _ _ hK] at hs0; omega
  · intro c hc hlb
    rw [he]
    by_cases ho : IsClK k c
    · exact hsem.origLt c ho (by rw [← hKe.lbit c ho, ← hcl]; exact hlb)
    · obtain rfl := hnc c hc ho
      rw [hcl, lbit_lArena_new] at hlb; exact absurd hlb (by decide)
  · intro _ c hc
    show (k'.klauses[c + 2]! &&& CORE_FLAG != 0) = false
    by_cases ho : IsClK k c
    · rw [hcl, header_lArena_old _ _ _ _ hp ho (j := 2) (by decide)]
      exact hsem.noCore (by rw [hs]; decide) c ho
    · obtain rfl := hnc c hc ho
      rw [hcl, lArena_flags]; decide
  · intro hs'; rw [hst, hs] at hs'; omega
  · intro hs'; rw [hst, hs] at hs'; omega

/-! ### Backtracking -/

/-- The state after backtracking (`backtrack_spec`). -/
abbrev anaBk (k : Kitten) (T' : Array UInt32) (V' : Array Int8) (u' s' jump : UInt32) : Kitten :=
  { k with
    trail := T'
    values := V'
    unassigned := u'
    qsearch := s'
    propagated := UInt32.ofNat T'.size
    level := jump }

/-- Backtracking keeps the semantic invariant. -/
theorem ksemU_ana_backtrack {k : Kitten} (h : KSemU k) {jump : UInt32} {T' : Array UInt32}
    {V' : Array Int8} {u' s' : UInt32} (hb : BI k jump T' V' u' s') :
    KSemU (anaBk k T' V' u' s' jump) :=
  { h with
    root := fun v hv1 hv2 hv3 => by
      have hp : ¬ Popped k.trail T'.size (2 * v) := fun hp => hv2 (hb.popped _ hp)
      have hv2' : k.values[2 * v]! ≠ 0 := by rw [← hb.kept _ hp]; exact hv2
      exact (h.root v hv1 hv2' hv3).backtrack hb hp
    core := fun hs => ⟨(h.core hs).ant, (h.core hs).start, (h.core hs).closed, (h.core hs).ne⟩ }

/-- After backtracking to `jump` below the conflict level, the watch invariant holds without
  exception for clauses of the conflict state (with the same literals), given the watch
  invariant of the conflict state with the exception of the literals on the conflict level. -/
theorem wi_ana_backtrack {k0 k : Kitten} (h0 : KS k0) (hkt : KT k0)
    (hwi : WIx k0 (fun y => k0.levels[y / 2]! = k0.level)) {jump : UInt32} (hjl : jump < k0.level)
    {T' : Array UInt32} {V' : Array Int8} {u' s' : UInt32} (hb : BI k jump T' V' u' s')
    (hlev : ∀ i, i < T'.size → k.levels[T'[i]!.toNat / 2]! ≤ jump)
    (hT : k.trail = k0.trail) (hV : k.values = k0.values) (hL : k.levels = k0.levels)
    {P : Nat → Prop} (hP : ∀ c, IsClK k c → P c → IsClK k0 c ∧
      csize k.klauses c = csize k0.klauses c ∧
      ∀ i, i < csize k0.klauses c → clit k.klauses c i = clit k0.klauses c i) :
    WIcx (anaBk k T' V' u' s' jump) P (fun _ => False) := by
  intro c hc hPc h2 j hj hvj _ _
  obtain ⟨hc0, hcs, hcl⟩ := hP c hc hPc
  show ∃ i, i < csize k.klauses c ∧ V'[clit k.klauses c i]! = 1 ∧
    k.levels[clit k.klauses c i / 2]! ≤ k.levels[clit k.klauses c j / 2]!
  have h2' : 2 ≤ csize k0.klauses c := by rw [← hcs]; exact h2
  have hvj' : V'[clit k0.klauses c j]! = -1 := by rw [← hcl j (by omega)]; exact hvj
  rw [hcs, hcl j (by omega), hL]
  -- the false literal is kept, at most at the jump level
  have hnp : ¬ Popped k.trail T'.size (clit k0.klauses c j) := fun hp => by
    rw [hb.popped _ hp] at hvj'; exact absurd hvj' (by decide)
  have hv0 : k0.values[clit k0.klauses c j]! = -1 := by rw [← hV, ← hb.kept _ hnp]; exact hvj'
  have hle : k0.levels[clit k0.klauses c j / 2]! ≤ jump := by
    rcases (hkt.lit_assigned h0 (by rw [hv0]; decide)).2 with ⟨i, hi, ei⟩ | e
    · have hiT : i < T'.size := Classical.byContradiction fun hn =>
        hnp ⟨i, by omega, by rw [hT]; exact hi, by rw [hT]; exact ei⟩
      have := hlev i hiT
      rw [hb.pre i hiT, hT, ei, hL] at this; exact this
    · rw [e]; exact UInt32.zero_le
  have hlt : k0.levels[clit k0.klauses c j / 2]! < k0.level :=
    UInt32.lt_iff_toNat_lt.mpr (by
      have := UInt32.le_iff_toNat_le.mp hle; have := UInt32.lt_iff_toNat_lt.mp hjl; omega)
  have hpr : Processed k0 (clit k0.klauses c j) := by
    intro i hi1 hi2 e
    have := hkt.pending i hi1 hi2
    rw [e, xor_one_div] at this
    rw [this] at hlt; exact UInt32.lt_irrefl _ hlt
  obtain ⟨i, hi, hvi, hli⟩ := hwi c hc0 trivial h2' j hj hv0 hpr
    (fun e => by rw [e] at hlt; exact UInt32.lt_irrefl _ hlt)
  refine ⟨i, hi, ?_, by rw [hcl i hi]; exact hli⟩
  rw [hcl i hi]
  have hnp' : ¬ Popped k.trail T'.size (clit k0.klauses c i) :=
    hb.not_popped_level (by rw [hL]; exact UInt32.le_trans hli hle)
  rw [hb.kept _ hnp', hV]; exact hvi

/-- Backtracking keeps the decisions on assumptions. -/
theorem decAssm_ana_backtrack {k0 k : Kitten} (hd : DecAssm k0) {jump : UInt32}
    {T' : Array UInt32} {V' : Array Int8} {u' s' : UInt32} (hb : BI k jump T' V' u' s')
    (hT : k.trail = k0.trail) (hL : k.levels = k0.levels) (hR : k.reasons = k0.reasons)
    (hA : k.assumptions = k0.assumptions) :
    DecAssm (anaBk k T' V' u' s' jump) := by
  intro i hi h1 h2 h3
  have hi' : i < T'.size := hi
  have e : T'[i]! = k0.trail[i]! := by rw [hb.pre i hi', hT]
  have hs : i < k0.trail.size := by rw [← hT]; have := hb.le; omega
  have h1' : k0.levels[k0.trail[i]!.toNat / 2]! ≠ 0 := by rw [← e, ← hL]; exact h1
  have h2' : k0.reasons[k0.trail[i]!.toNat / 2]! = INVALID := by rw [← e, ← hR]; exact h2
  have h3' : (k0.levels[k0.trail[i]!.toNat / 2]!).toNat ≤ k0.assumptions.size := by
    rw [← e, ← hL, ← hA]; exact h3
  show T'[i]! = k.assumptions[(k.levels[T'[i]!.toNat / 2]!).toNat - 1]!
  rw [e, hL, hA]
  exact hd i hs h1' h2' h3'

/-- Backtracking to `jump` below the conflict level keeps the assumptions below `jump`. -/
theorem assumeOK_ana_backtrack {k0 k : Kitten} (ha : AssumeOK k0) {jump : UInt32}
    (hjl : jump < k0.level) {T' : Array UInt32} {V' : Array Int8} {u' s' : UInt32}
    (hb : BI k jump T' V' u' s') (hV : k.values = k0.values) (hL : k.levels = k0.levels)
    (hA : k.assumptions = k0.assumptions) :
    AssumeOK (anaBk k T' V' u' s' jump) := by
  intro i hi1 hi2
  have hi2' : i < jump.toNat := hi2
  have hi1' : i < k0.assumptions.size := by rw [← hA]; exact hi1
  obtain ⟨a1, a2⟩ := ha i hi1' (by have := UInt32.lt_iff_toNat_lt.mp hjl; omega)
  have hle : k.levels[k.assumptions[i]!.toNat / 2]! ≤ jump := by
    rw [hL, hA]; exact UInt32.le_iff_toNat_le.mpr (by omega)
  refine ⟨?_, ?_⟩
  · show V'[k.assumptions[i]!.toNat]! = 1
    rw [hb.kept _ (hb.not_popped_level hle), hV, hA]; exact a1
  · show (k.levels[k.assumptions[i]!.toNat / 2]!).toNat ≤ i + 1
    rw [hL, hA]; exact a2

/-- Backtracking keeps a true unit clause (with the same literal). -/
theorem unitTrue_ana_backtrack {k0 k : Kitten} {u : UInt32} (hu : UnitTrue k0 u) {jump : UInt32}
    {T' : Array UInt32} {V' : Array Int8} {u' s' : UInt32} (hb : BI k jump T' V' u' s')
    (hV : k.values = k0.values) (hL : k.levels = k0.levels)
    (hc : clit k.klauses u.toNat 0 = clit k0.klauses u.toNat 0) :
    UnitTrue (anaBk k T' V' u' s' jump) u := by
  obtain ⟨a1, a2⟩ := hu
  have hle : k.levels[clit k.klauses u.toNat 0 / 2]! ≤ jump := by
    rw [hL, hc, a2]; exact UInt32.zero_le
  refine ⟨?_, ?_⟩
  · show V'[clit k.klauses u.toNat 0]! = 1
    rw [hb.kept _ (hb.not_popped_level hle), hV, hc]; exact a1
  · show k.levels[clit k.klauses u.toNat 0 / 2]! = 0
    rw [hL, hc]; exact a2

/-! ### Assigning the negated first UIP -/

/-- The end of `analyze`: assigning the negated UIP `x` after backtracking, with the learned
  clause `ref` as reason. The learned clause has `x` at position 0 and (if it has more literals)
  a literal of the current level at position 1, the other clauses satisfy the watch invariant,
  and the units are true, apart from a learned unit. -/
theorem analyze_sem_end {k k8 : Kitten} (h : KS k8) (hs : k8.status = 0) (hkt : KT k8)
    (hsem : KSemU k8) {x ref : UInt32} (hx : x.toNat < k8.lits) (hv : k8.values[x.toNat]! = 0)
    (hr : GoodReason k8 x ref) (hf : (k8.assign x ref).outOfResources = false)
    (hO : OrigEq k k8) (hwi : WIcx k8 (fun c => c ≠ ref.toNat) (fun _ => False))
    (hdec : DecAssm k8) (has : AssumeOK k8) (hinv : ref ≠ INVALID) (hcl : IsClK k8 ref.toNat)
    (hc0 : clit k8.klauses ref.toNat 0 = x.toNat)
    (hc1 : 2 ≤ csize k8.klauses ref.toNat →
      k8.levels[clit k8.klauses ref.toNat 1 / 2]! = k8.level ∧
        clit k8.klauses ref.toNat 1 / 2 ≠ x.toNat / 2)
    (hu : csize k8.klauses ref.toNat ≠ 1 → UnitsTrue k8)
    (hu1 : csize k8.klauses ref.toNat = 1 →
      k8.level = 0 ∧ ∀ u ∈ k8.units, u = ref ∨ UnitTrue k8 u) :
    KSemU (k8.assign x ref) ∧ OrigEq k (k8.assign x ref) ∧ SearchSem (k8.assign x ref) := by
  obtain ⟨s1, _, _, s4, s5, s6, s7, s8⟩ := assign_sem h hs hkt hsem hx hv hr hf
  obtain ⟨A, _, _, eA, _, _, hext, _, _, _, _⟩ := assign_frame hkt.ant
    (fun h0 v hv' ha => hkt.rootOK h0 hv' ha) h.toKSb h.resolved h.klause hr hf
  obtain ⟨_, _, _, _, _, _, ea, _, _⟩ := assign_shape k8 x ref h.resolved h.klause
  have hvf : (k8.assign x ref).values = (k8.values.set! x.toNat 1).set! (x ^^^ 1).toNat (-1) := by
    rw [ea]
  have hlf : (k8.assign x ref).levels = k8.levels.set! (x / 2).toNat k8.level := by rw [ea]
  have hle := h.lits_le
  have hev := h.size_even
  have hxs : x.toNat < k8.values.size := by rw [h.values_size]; omega
  have hx1s : x.toNat ^^^ 1 < k8.values.size := by
    rw [h.values_size]; exact xor_one_lt hev (by omega)
  have hxl : (x / 2).toNat < k8.levels.size := by rw [toNat_div_two, h.levels_size]; omega
  have hvx : (k8.assign x ref).values[x.toNat]! = 1 := by
    rw [hvf, toNat_xor_one, assign_vals_get _ _ hxs hx1s, ite_eq_left rfl]
  have hlx : (k8.assign x ref).levels[x.toNat / 2]! = k8.level := by
    rw [hlf, ← toNat_div_two, gs_self _ _ _ hxl]
  obtain ⟨_, hcsA, hclA⟩ := hext _ hcl
  refine ⟨s1, hO.trans s4, ⟨?_, s8 hdec (fun _ e => absurd e hinv), s7 has, ?_⟩⟩
  · -- the watch invariant
    intro c hc hPc h2 j hj hvj hpj hE
    by_cases ec : c = ref.toNat
    · subst ec
      rw [eA, hcsA] at h2 ⊢
      rw [eA] at hvj
      have hj1 : j = 1 := by
        rcases Nat.lt_or_ge j 1 with h0 | h0
        · rw [show j = 0 by omega, hclA 0 (by omega), hc0, hvx] at hvj
          exact absurd hvj (by decide)
        · omega
      subst hj1
      refine ⟨0, by omega, ?_, ?_⟩
      · rw [hclA 0 (by omega), hc0]; exact hvx
      · rw [hclA 0 (by omega), hclA 1 (by omega), hc0, hlx, hlf,
          gs_ne _ _ (by rw [toNat_div_two]; exact (hc1 h2).2.symm), (hc1 h2).1]
        exact UInt32.le_refl _
    · exact s5 _ _ hwi c hc ec h2 j hj hvj hpj hE
  · -- the units
    by_cases e1 : csize k8.klauses ref.toNat = 1
    · obtain ⟨h0, hus⟩ := hu1 e1
      have hk1 : ((assign0 k8 x).ksize ref.toNat).toNat = csize k8.klauses ref.toNat := rfl
      rcases rootReason_cases (assign0 k8 x) x ref h.resolved h.klause with ⟨_, e⟩ | ⟨hgt, _⟩ |
          ⟨hgt, _⟩
      · rw [assign_eq0 k8 x ref h0, e]
        intro u hu'
        rcases hus u hu' with rfl | ⟨a1, a2⟩
        · refine ⟨?_, ?_⟩
          · show ((k8.values.set! x.toNat 1).set! (x ^^^ 1).toNat (-1))[clit k8.klauses u.toNat 0]! = 1
            rw [hc0, toNat_xor_one, assign_vals_get _ _ hxs hx1s, ite_eq_left rfl]
          · show (k8.levels.set! (x / 2).toNat k8.level)[clit k8.klauses u.toNat 0 / 2]! = 0
            rw [hc0, ← toNat_div_two, gs_self _ _ _ hxl, h0]
        · have hne1 : clit k8.klauses u.toNat 0 ≠ x.toNat := fun e' => by
            rw [e', hv] at a1; exact absurd a1 (by decide)
          have hne2 : clit k8.klauses u.toNat 0 ≠ x.toNat ^^^ 1 := fun e' => by
            rw [e', h.vals.neg, hv] at a1; exact absurd a1 (by decide)
          refine ⟨?_, ?_⟩
          · show ((k8.values.set! x.toNat 1).set! (x ^^^ 1).toNat (-1))[clit k8.klauses u.toNat 0]! = 1
            rw [toNat_xor_one, assign_vals_get _ _ hxs hx1s, ite_eq_right hne1, ite_eq_right hne2]
            exact a1
          · show (k8.levels.set! (x / 2).toNat k8.level)[clit k8.klauses u.toNat 0 / 2]! = 0
            rw [gs]; split
            · exact h0
            · exact a2
      · exfalso; omega
      · exfalso; omega
    · exact s6 (hu e1)

/-! ### `analyze` -/

/-- `analyze` (kitten.c) of a conflict above the root level of a search state, with the watch
  invariant except for the literals on the conflict level: unless `outOfResources` gets set, the
  semantic invariant holds, the original clauses are the same and the search invariants hold. -/
theorem analyze_sem {k : Kitten} (h : KS k) (hs : k.status = 0) (hkt : KT k) (hL : k.level ≠ 0)
    {conflict : UInt32} (hc : ConflictOK k conflict.toNat) (hsem : KSemU k)
    (hwi : WIx k (fun y => k.levels[y / 2]! = k.level)) (hu : UnitsTrue k) (hdec : DecAssm k)
    (has : AssumeOK k) :
    (k.analyze conflict).outOfResources = false →
      KSemU (k.analyze conflict) ∧ OrigEq k (k.analyze conflict) ∧ SearchSem (k.analyze conflict) := by
  intro hf0
  have hlt : k.klauses.size < MAX_REF := ((KS.analyze h hs hkt hL hc).2.2.2.2 hf0).2.1
  revert hf0
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  have hlp := h.lits_le_pow
  have hTp := h.trail_lt_pow
  have hp := h.arena.parse
  obtain ⟨M', A', R', K', jump', size', q, eA, hM, hK, hR, hRs, hq, hqL, _, hsat⟩ :=
    anaLoop_init_sem h hkt hL hc
  rw [analyze_split k conflict eA]
  generalize hb : ({ anSt k M' A' R' K' with
    klause := (anSt k M' A' R' K').klause.set! 0 (k.trail[q]! ^^^ 1) } : Kitten).bump = k4
  generalize hn : ({ k4 with analyzed := #[] } : Kitten).newLearnedKlause = r2
  obtain ⟨ref, k6⟩ := r2
  dsimp only
  generalize hk7 : ({ k6 with resolved := #[], klause := #[] } : Kitten) = k7
  -- the UIP and the learned clause
  have hlitq := (hkt.trail_lit q hq).1
  have hx : (k.trail[q]! ^^^ 1).toNat < k.lits := by
    rw [toNat_xor_one]; exact xor_one_lt hev hlitq
  generalize hK2 : K'.set! 0 (k.trail[q]! ^^^ 1) = K2
  have hK2s : K2.size = K'.size := by rw [← hK2]; simp
  have hKpos : 1 ≤ K2.size := by rw [hK2s]; exact hK.pos
  have hK20 : K2[0]! = k.trail[q]! ^^^ 1 := by rw [← hK2]; exact gs_self _ _ _ hK.pos
  have hK2i : ∀ i, 1 ≤ i → K2[i]! = K'[i]! := fun i hi => by rw [← hK2]; exact gs_ne _ _ (by omega)
  have hKsz := hK.size_le hev
  have hK2lt : K2.size < 2 ^ 32 := by omega
  have hK2l : ∀ i, i < K2.size → K2[i]!.toNat < k.lits := fun i hi => by
    by_cases e : i = 0
    · subst e; rw [hK20]; exact hx
    · rw [hK2i i (by omega)]; exact (hK.lit i (by omega) (by omega)).1
  have hK2d : ∀ i j, i < K2.size → j < K2.size → i ≠ j → K2[i]!.toNat / 2 ≠ K2[j]!.toNat / 2 := by
    have h0 : ∀ j, 1 ≤ j → j < K2.size → K2[0]!.toNat / 2 ≠ K2[j]!.toNat / 2 := fun j hj1 hj2 e => by
      rw [hK20, hK2i j hj1, toNat_xor_one, xor_one_div] at e
      have := (hK.lit j hj1 (by omega)).2.2.1
      rw [← e, hqL] at this
      exact UInt32.lt_irrefl _ this
    intro i j hi hj hij
    by_cases ei : i = 0
    · subst ei; exact h0 j (by omega) hj
    · by_cases ej : j = 0
      · subst ej; exact fun e => h0 i (by omega) hi e.symm
      · rw [hK2i i (by omega), hK2i j (by omega)]
        exact hK.distinct i j (by omega) (by omega) (by omega) (by omega) hij
  have hRa : lAux k.antecedents R' < 2 ^ 32 := by unfold lAux; split <;> omega
  -- bumping
  have hb' : (anSt k M' A' R' K2).bumpLoop A' 0 = k4 := by rw [← hb, ← hK2]; rfl
  have hsz2 : k.lits / 2 ≤ k.size / 2 := Nat.div_le_div_right h.lits_le
  obtain ⟨M, f, l, N, P, S, qs, F, eB, hMs, hNs, hPs, hSs, hFm, hMm, hQ⟩ :=
    bumpLoop_spec A' (anSt k M' A' R' K2) 0
      (by show _ ≤ k.lnext.size; rw [h.lnext_size]; exact hsz2)
      (by show _ ≤ k.lprev.size; rw [h.lprev_size]; exact hsz2)
      (by show _ ≤ k.lstamp.size; rw [h.lstamp_size]; exact hsz2) (by show k.lits / 2 ≤ _; omega)
      (fun j _ hj => (hM.prop j hj).1)
  rw [eB] at hb'
  subst hb'
  have hn' : (aSt5 k M R' K2 f l N P S qs F).newLearnedKlause = (ref, k6) := hn
  have hMf : ∀ v : Nat, M[v]! = false := fun v => by
    cases hv : M[v]!
    · rfl
    · obtain ⟨a1, a2⟩ := hMm v hv
      obtain ⟨i, hi, ei⟩ := hM.mem v a1
      exact absurd ei (a2 i (Nat.zero_le _) hi)
  have hb5 : KSb (aSt5 k M R' K2 f l N P S qs F) (wlOf k) :=
    { h.toKSb with
      marks_size := by show M.size = _; rw [hMs]; show M'.size = _; rw [hM.size]; exact h.marks_size
      lnext_size := by show N.size = _; rw [hNs]; exact h.lnext_size
      lprev_size := by show P.size = _; rw [hPs]; exact h.lprev_size
      lstamp_size := by show S.size = _; rw [hSs]; exact h.lstamp_size
      failing := failing_congr h.failing rfl rfl rfl (fun hF => by
        cases hk : k.outOfResources
        · rfl
        · have := hFm hk; rw [this] at hF; simp at hF) id
      status_flag := fun hne => absurd hs hne }
  -- the jump level
  have hjump : jump' = 0 ∨ ∃ q', q' < k.trail.size ∧ k.levels[k.trail[q']!.toNat / 2]! = jump' := by
    by_cases h1 : K'.size = 1
    · exact Or.inl (hK.jump0 h1)
    · have hj1 := hK.jump1 (by have := hK.pos; omega)
      obtain ⟨_, hv1, _, _, _⟩ := hK.lit 1 (Nat.le_refl _) (by have := hK.pos; omega)
      rcases (hkt.lit_assigned h (l := K'[1]!.toNat) (by rw [hv1]; decide)).2 with ⟨i, hi, e⟩ | e
      · exact Or.inr ⟨i, hi, by rw [e, hj1]⟩
      · left; rw [← hj1, e]
  have hjl : jump' < k.level := by
    by_cases h1 : K'.size = 1
    · rw [hK.jump0 h1]; exact UInt32.lt_iff_toNat_lt.mpr (by
        have : k.level.toNat ≠ 0 := fun e' => hL (UInt32.toNat_inj.mp (by rw [e']; rfl))
        simp only [UInt32.toNat_zero]; omega)
    · have hj1 := hK.jump1 (by have := hK.pos; omega)
      have := (hK.lit 1 (Nat.le_refl _) (by have := hK.pos; omega)).2.2.1
      rw [hj1] at this; exact this
  have hF0 := KT.bfacts h hkt hjump
  have hKl : ∀ i, 1 ≤ i → i < K2.size →
      k.values[K2[i]!.toNat]! = -1 ∧ k.levels[K2[i]!.toNat / 2]! ≤ jump' := fun i h1 h2 => by
    rw [hK2i i h1]
    obtain ⟨_, a2, _, _, a5⟩ := hK.lit i h1 (by omega)
    exact ⟨a2, a5⟩
  -- the learned clause is added
  have hlt5 : (aSt5 k M R' K2 f l N P S qs F).klauses.size < MAX_REF := hlt
  have e6 := newLearnedKlause_snd' (aSt5 k M R' K2 f l N P S qs F) hlt5 hK2lt
  have e6f := newLearnedKlause_fst (aSt5 k M R' K2 f l N P S qs F) hlt5
  have hnl := hb5.newLearned hlt5 hK2l hK2d hK2lt hRa
    (fun h0 => by have : K2.size = 0 := h0; have := hK.pos; omega)
  have hwl : wlOf (aSt5 k M R' K2 f l N P S qs F).newLearnedKlause.2 =
      addW (wlOf k) (lArena k.antecedents k.klauses K2 R') K2 (UInt32.ofNat k.klauses.size) := by
    by_cases h2 : 2 ≤ K2.size
    · exact wlOf_newLearned (aSt5 k M R' K2 f l N P S qs F) hlt5 hK2lt h2
        (by show K2[0]!.toNat < k.watches.size; rw [h.watches_size]; have := hK2l 0 (by omega)
            have := h.lits_le; omega)
        (by show K2[1]!.toNat < k.watches.size; rw [h.watches_size]; have := hK2l 1 (by omega)
            have := h.lits_le; omega)
    · rw [addW_short (wlOf k) _ K2 _ (by omega), e6]
      have hcw : cW k.watches (lArena k.antecedents k.klauses K2 R') K2.size
          (UInt32.ofNat k.klauses.size) = k.watches := by
        unfold cW; rw [ite_eq_left (Or.inr (by have := hK.pos; omega))]
      unfold wlOf
      dsimp only [aSt5]
      rw [hcw]
  rw [hn'] at e6 e6f hnl hwl
  dsimp only at e6 e6f hnl hwl
  subst e6f
  rw [← hwl] at hnl
  have hsz : (UInt32.ofNat k.klauses.size).toNat = k.klauses.size :=
    toNat_ofNat_lt (by unfold MAX_REF at hlt; omega)
  have hcl := isCl_lArena k.antecedents k.klauses K2 R' hp hK2lt hRa
  have h7 : KS k7 := by
    rw [← hk7]
    exact ⟨hnl.temps _ _ _, by rw [e6]; exact hMf, by rw [e6], rfl, rfl⟩
  have hLA : LearnedAt k7 (UInt32.ofNat k.klauses.size) K2 := by
    rw [← hk7, e6]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show IsCl k.antecedents _ _; rw [hsz]; exact (hcl _).mpr (Or.inr rfl)
    · show csize (lArena k.antecedents k.klauses K2 R') _ = _
      rw [hsz]; exact csize_lArena_new _ _ _ _ hK2lt
    · intro i hi
      show clit (lArena k.antecedents k.klauses K2 R') _ i = _
      rw [hsz]; exact clit_lArena_new _ _ _ _ hi
    · intro h1
      show UInt32.ofNat k.klauses.size ∈ (if K2.size = 1 then _ else _)
      rw [ite_eq_left h1]; simp
  have hkt7 : k7.outOfResources = false → KT k7 := fun hf => by
    rw [← hk7, e6] at hf ⊢
    have hF' : F = false := hf
    refine hkt.ext rfl rfl rfl rfl rfl rfl ?_ ?_ rfl (Ext.lArena hp _ _ hK2lt hRa)
      (AntOK.lArena hp hkt.ant _ _ hK2lt hRa (fun _ y hy => (hR y hy).1)) rfl rfl rfl
    · have := hQ hF' hkt.qok
      rw [eB] at this
      exact this
    · intro u hu
      show u ∈ (if K2.size = 1 then _ else _)
      split
      · exact Array.mem_push_of_mem _ hu
      · exact hu
  have hF7 : BFacts k7 jump' := hF0.congr (by rw [← hk7, e6]) (by rw [← hk7, e6])
    (by rw [← hk7, e6]) (by rw [← hk7, e6])
  have hs7 : k7.status = 0 := by rw [← hk7, e6]; exact hs
  have hT7 : k7.trail = k.trail := by rw [← hk7, e6]
  have hV7 : k7.values = k.values := by rw [← hk7, e6]
  have hL7 : k7.levels = k.levels := by rw [← hk7, e6]
  have hlev7 : k7.level = k.level := by rw [← hk7, e6]
  have hcl7 : k7.klauses = lArena k.antecedents k.klauses K2 R' := by rw [← hk7, e6]
  have ha7 : k7.antecedents = k.antecedents := by rw [← hk7, e6]
  have hR7 : k7.reasons = k.reasons := by rw [← hk7, e6]
  have hA7 : k7.assumptions = k.assumptions := by rw [← hk7, e6]
  have hlits7 : k7.lits = k.lits := by rw [← hk7, e6]
  have hun7 : k7.units = if K2.size = 1 then k.units.push (UInt32.ofNat k.klauses.size)
      else k.units := by rw [← hk7, e6]
  have hinc7 : k7.inconsistent = k.inconsistent := by
    rw [← hk7, e6]
    show (if K2.size = 0 ∧ k.inconsistent = INVALID then _ else _) = _
    rw [ite_eq_right (fun h' => by have := hK.pos; omega)]
  -- the semantic invariant with the learned clause
  have hsem7 : KSemU k7 := ksemU_ana_learn h hsem hkt.ant hs hK2lt (by rw [hK2s]; exact hK.pos)
    hRa hR (fun σ hσ => by
      rcases hsat σ hσ with ⟨i, hi1, hi2, hl⟩ | hn
      · exact ⟨i, by rw [hK2s]; exact hi2, by rw [hK2i i hi1]; exact hl⟩
      · exact ⟨0, by rw [hK2s]; exact hK.pos, by rw [hK20, toNat_xor_one, litT_xor]; exact hn⟩)
    hcl7 ha7 hV7 hL7 hR7
    (fun u hu' => by rw [hun7]; split
                     · exact Array.mem_push_of_mem _ hu'
                     · exact hu')
    hinc7 (by rw [← hk7, e6]) (by rw [← hk7, e6]) hlits7
  have hO7 : OrigEq k k7 := OrigEq.of_keeps ha7 (by rw [hcl7]; exact Keeps.lArena K2 R' hp hK2lt hRa)
    (by rw [hcl7]; exact NewL.lArena K2 R' hp hK2lt hRa)
  -- backtracking
  obtain ⟨T', V', u', s', eb, hbi, hlevb⟩ := backtrack_spec k7 jump' hF7
  have hks8 := KS.backtrack h7 hF7
  rw [eb] at hks8
  rw [eb]
  intro hf
  have hf' : ((anaBk k7 T' V' u' s' jump').assign (k.trail[q]! ^^^ 1)
      (UInt32.ofNat k.klauses.size)).outOfResources = false := hf
  have hf8 : k7.outOfResources = false := by
    cases e8 : k7.outOfResources
    · rfl
    · have := assign_flag_mono (anaBk k7 T' V' u' s' jump') (k.trail[q]! ^^^ 1)
        (UInt32.ofNat k.klauses.size) h7.resolved h7.klause e8
      rw [hf'] at this; exact absurd this (by decide)
  have hkt8 := KT.backtrack h7 (hkt7 hf8) hF7 (by rw [hlev7]; exact UInt32.le_of_lt hjl)
  rw [eb] at hkt8
  -- the negated UIP is unassigned after backtracking
  have hqT : T'.size ≤ q := Classical.byContradiction fun hn => by
    have := hlevb q (by omega)
    rw [hbi.pre q (by omega), hT7, hL7, hqL] at this
    exact UInt32.lt_irrefl _ (UInt32.lt_of_lt_of_le hjl this)
  have hV0 : V'[(k.trail[q]! ^^^ 1).toNat]! = 0 :=
    hbi.popped _ ⟨q, hqT, by rw [hT7]; exact hq, by rw [hT7, toNat_xor_one, xor_one_div]⟩
  -- the learned clause is a good reason
  have hothers : ∀ j, j < csize k7.klauses (UInt32.ofNat k.klauses.size).toNat →
      clit k7.klauses (UInt32.ofNat k.klauses.size).toNat j ≠ (k.trail[q]! ^^^ 1).toNat →
      V'[clit k7.klauses (UInt32.ofNat k.klauses.size).toNat j]! = -1 := by
    intro j hj hne
    rw [hLA.size] at hj
    rw [hLA.lit j hj] at hne ⊢
    have hj1 : 1 ≤ j := Classical.byContradiction fun h0 => hne (by
      rw [show j = 0 by omega, hK20])
    obtain ⟨a1, a2⟩ := hKl j hj1 hj
    rw [hbi.kept _ (hbi.not_popped_level (by rw [hL7]; exact a2)), hV7]; exact a1
  have hgr : GoodReason (anaBk k7 T' V' u' s' jump') (k.trail[q]! ^^^ 1)
      (UInt32.ofNat k.klauses.size) := by
    refine ⟨fun _ => Or.inr ⟨hLA.cl, ⟨0, by omega, by rw [hLA.size]; omega, ?_⟩, hothers⟩,
      fun _ => ?_⟩
    · rw [hLA.lit 0 (by omega), hK20]
    · by_cases h1 : K2.size = 1
      · left
        exact ⟨hLA.cl, by rw [hLA.size]; exact h1, hLA.unit h1, by rw [hLA.lit 0 (by omega), hK20]⟩
      · right
        exact ⟨hLA.cl, by rw [hLA.size]; omega, hothers⟩
  -- the clauses other than the learned one after backtracking
  have hP : ∀ c, IsClK k7 c → c ≠ (UInt32.ofNat k.klauses.size).toNat → IsClK k c ∧
      csize k7.klauses c = csize k.klauses c ∧
      ∀ i, i < csize k.klauses c → clit k7.klauses c i = clit k.klauses c i := by
    intro c hc hne
    have hc' : IsCl k.antecedents (lArena k.antecedents k.klauses K2 R') c := by
      rw [← hcl7, ← ha7]; exact hc
    have ho : IsClK k c := by
      rcases (hcl c).mp hc' with e | e
      · exact e
      · rw [hsz] at hne; exact absurd e hne
    exact ⟨ho, by rw [hcl7]; exact csize_lArena_old _ _ _ _ hp ho,
      fun i hi => by rw [hcl7]; exact clit_lArena_old _ _ _ _ hp ho hi⟩
  have hunit : ∀ u ∈ k.units, UnitTrue (anaBk k7 T' V' u' s' jump') u := by
    intro u hu'
    obtain ⟨m1, m2⟩ := h.units.mem u (by simpa using hu')
    exact unitTrue_ana_backtrack (hu u hu') hbi hV7 hL7
      (by rw [hcl7]; exact clit_lArena_old _ _ _ _ hp m1 (by omega))
  refine analyze_sem_end (k8 := anaBk k7 T' V' u' s' jump') hks8 hs7 hkt8
    (ksemU_ana_backtrack hsem7 hbi) (by show _ < k7.lits; rw [hlits7]; exact hx) hV0 hgr hf' hO7
    (wi_ana_backtrack h hkt hwi hjl hbi hlevb hT7 hV7 hL7 hP)
    (decAssm_ana_backtrack hdec hbi hT7 hL7 hR7 hA7) (assumeOK_ana_backtrack has hjl hbi hV7 hL7 hA7)
    ?_ hLA.cl (by rw [hLA.lit 0 (by omega), hK20]) ?_ ?_ ?_
  · intro e
    have := congrArg UInt32.toNat e
    rw [hsz] at this
    have : INVALID.toNat = 4294967295 := rfl
    unfold MAX_REF at hlt; omega
  · intro h2
    rw [hLA.size] at h2
    show k7.levels[clit k7.klauses (UInt32.ofNat k.klauses.size).toNat 1 / 2]! = jump' ∧ _
    rw [hLA.lit 1 (by omega), hL7, hK2i 1 (Nat.le_refl _)]
    refine ⟨hK.jump1 (by omega), ?_⟩
    have := hK2d 1 0 (by omega) (by omega) (by decide)
    rw [hK20, hK2i 1 (Nat.le_refl _)] at this
    exact this
  · intro h1 u hu'
    have h1' : K2.size ≠ 1 := by rw [← hLA.size]; exact h1
    have hu2 : u ∈ k.units := by
      have : u ∈ k7.units := hu'
      rw [hun7, ite_eq_right h1'] at this; exact this
    exact hunit u hu2
  · intro h1
    have h1' : K2.size = 1 := by rw [← hLA.size]; exact h1
    refine ⟨hK.jump0 (by rw [← hK2s]; exact h1'), fun u hu' => ?_⟩
    have : u ∈ k7.units := hu'
    rw [hun7, ite_eq_left h1'] at this
    rcases Array.mem_push.mp this with hu2 | hu2
    · exact Or.inr (hunit u hu2)
    · exact Or.inl hu2

end Kitten
end LeanKissat
