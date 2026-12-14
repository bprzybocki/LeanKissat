import LeanKissat.Proofs.KittenSem

/-!
# Kitten proofs: `assign` and the semantic invariants

Assigning an unassigned literal with a good reason in a search state keeps the semantic
invariant. Above the root level the arena does not change; at the root level a reason with more
than one literal is replaced by a learned unit clause, which follows from the reason and the unit
reasons of its other (false, root-level) literals, and also from these antecedents.
-/

namespace LeanKissat
namespace Kitten

/-! ### The antecedents of a root-level unit -/

/-- `pushOtherReasons` keeps the reasons already pushed. -/
theorem pushOtherReasons_mem_pre (k : Kitten) (c : Nat) (lit : UInt32) (i n : Nat) :
    ∀ y ∈ k.resolved, y ∈ (k.pushOtherReasons c lit i n).resolved := by
  obtain ⟨R, e, -, -⟩ := pushOtherReasons_eq k c lit i n
  intro y hy; rw [e]; exact Array.mem_append.mpr (Or.inl hy)

/-- `pushOtherReasons` pushes the reason of every other literal from position `i` on. -/
theorem pushOtherReasons_mem (k : Kitten) (c : Nat) (lit : UInt32) (n : Nat) :
    ∀ i j, i ≤ j → j < n → k.klit c j ≠ lit →
      k.reasons[(k.klit c j / 2).toNat]! ∈ (k.pushOtherReasons c lit i n).resolved := by
  intro i
  induction h : n - i generalizing k i with
  | zero => intro j h1 h2; omega
  | succ m ih =>
    intro j hij hjn hne
    rw [pushOtherReasons, ite_eq_left (show i < n by omega)]
    dsimp only
    by_cases ho : (k.klit c i != lit) = true
    · rw [ite_eq_left ho]
      by_cases hji : j = i
      · subst hji
        exact pushOtherReasons_mem_pre _ _ _ _ _ _ (Array.mem_push_self ..)
      · exact ih { k with resolved := k.resolved.push k.reasons[(k.klit c i / 2).toNat]! } (i + 1)
          (by omega) j (by omega) hjn hne
    · rw [ite_eq_right ho]
      have hji : j ≠ i := fun e => by subst e; simp [hne] at ho
      exact ih k (i + 1) (by omega) j (by omega) hjn hne

/-- With antecedent tracking, the antecedents of a root-level unit contain its reason and the
  reasons of the other literals of the reason. -/
theorem rootAntecedents_mem (k : Kitten) (lit reason : UInt32) (ha : k.antecedents = true) :
    reason ∈ (k.rootAntecedents lit reason).resolved ∧
      ∀ j, j < (k.ksize reason.toNat).toNat → k.klit reason.toNat j ≠ lit →
        k.reasons[(k.klit reason.toNat j / 2).toNat]! ∈ (k.rootAntecedents lit reason).resolved := by
  unfold rootAntecedents
  rw [ite_eq_left ha]
  exact ⟨pushOtherReasons_mem_pre _ _ _ _ _ _ (Array.mem_push_self ..), fun j hj hne =>
    pushOtherReasons_mem { k with resolved := k.resolved.push reason } reason.toNat lit _ 0 j
      (Nat.zero_le _) hj hne⟩

/-- The root-level part of `assign` with a reason of more than one literal, if the arena is not
  full: the learned unit with the antecedents of `rootAntecedents`. -/
theorem rootReason_learned (k : Kitten) (x r : UInt32) (hres : k.resolved = #[])
    (hkl : k.klause = #[]) (hgt : 1 < (k.ksize r.toNat).toNat) (hlt : k.klauses.size < MAX_REF) :
    ∃ E : Embedding, k.rootReason x r = (UInt32.ofNat k.klauses.size, { k with
        klauses := lArena k.antecedents k.klauses #[x] (k.rootAntecedents x r).resolved
        units := k.units.push (UInt32.ofNat k.klauses.size)
        learned := true
        kissat := E }) := by
  rw [rootReason_eq]
  split
  · obtain ⟨R, e, -, -, -⟩ := rootAntecedents_eq k x r
    dsimp only
    rw [e]
    generalize hk2 : ({ { k with resolved := k.resolved ++ R } with
      klause := ({ k with resolved := k.resolved ++ R } : Kitten).klause.push x } : Kitten) = k2
    have hk2kl : k2.klause = #[x] := by rw [← hk2]; simp [hkl]
    have hk2res : k2.resolved = R := by rw [← hk2]; simp [hres]
    have hlt2 : k2.klauses.size < MAX_REF := by rw [← hk2]; exact hlt
    refine ⟨{ k2.kissat with kitten_ticks := k2.kissat.kitten_ticks + 1 }, ?_⟩
    rw [newLearnedKlause_fst k2 hlt2, newLearnedKlause_snd' k2 hlt2 (by rw [hk2kl]; simp)]
    simp only [hk2kl, hk2res, List.size_toArray, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.one_ne_zero, false_and, ↓reduceIte, cW, or_true]
    rw [← hk2]
    simp [hres, hkl]
  · rename_i hle
    exact absurd (by simpa [UInt32.lt_iff_toNat_lt] using hgt) hle


/-! ### Extending the semantic invariant in status 0 -/

/-- The semantic invariant carries over in status 0 to a state with the same antecedent mode,
  inconsistent clause and end of the original clauses, whose arena keeps the clauses and adds
  learned clauses that are not empty, follow from the old arena and from their (non-empty)
  antecedents, without core clauses, and with root reasons. -/
theorem KSemU.extend0 {k k' : Kitten} (h : KSemU k) (hA : AntOK k.antecedents k.klauses)
    (hinc : k.inconsistent = INVALID ∨ IsClK k k.inconsistent.toNat)
    (hk : Keeps k.antecedents k.klauses k'.klauses) (hn : NewL k.antecedents k.klauses k'.klauses)
    (ha : k'.antecedents = k.antecedents) (hi : k'.inconsistent = k.inconsistent)
    (hst : k'.status = 0) (he : k'.endOriginalRef = k.endOriginalRef)
    (hsnd : ∀ c, IsCl k.antecedents k'.klauses c → ¬ IsClK k c →
      ∀ M, SatAll M k.antecedents k.klauses → SatC M k'.klauses c)
    (hant : ∀ c, IsCl k.antecedents k'.klauses c → ¬ IsClK k c → k.antecedents = true →
      ∀ M, SatAnts M k'.klauses c → SatC M k'.klauses c)
    (hane : ∀ c, IsCl k.antecedents k'.klauses c → ¬ IsClK k c → k.antecedents = true →
      ∀ j, j < k'.klauses[c]!.toNat → csize k'.klauses (antRef k'.klauses c j) ≠ 0)
    (hne : ∀ c, IsCl k.antecedents k'.klauses c → ¬ IsClK k c → csize k'.klauses c ≠ 0)
    (hcore : ∀ c, IsClK k' c → k'.isCore c = false)
    (hroot : ∀ v, v < k'.lits / 2 → k'.values[2 * v]! ≠ 0 → k'.levels[v]! = 0 → RootOK k' v) :
    KSemU k' := by
  refine ⟨?_, ?_, ?_, hroot, ?_, ?_, ?_, ?_, fun _ => hcore, ?_, ?_⟩
  · rw [ha]; exact h.sound.step hk hn hsnd
  · rw [ha]; exact h.antSound.step hA hk (fun c hc hn' ha' _ => hant c hc hn' ha')
  · rw [ha]; exact h.antNE.step hA hk (fun c hc hn' ha' _ => hane c hc hn' ha')
  · intro hne' M hm
    rw [hi] at hne'; rw [ha] at hm
    exact h.inc hne' M (hk.satAll hm)
  · intro ha' hne'
    rw [ha] at ha'; rw [hi] at hne' ⊢
    rcases hinc with e | hc
    · exact absurd e hne'
    · rw [hk.size _ hc]; exact h.incAnt ha' hne'
  · intro c hc hs
    have hc2 : IsCl k.antecedents k'.klauses c := by rw [← ha]; exact hc
    rw [hi]
    by_cases hc' : IsClK k c
    · exact h.empty c hc' (by rw [← hk.size c hc']; exact hs)
    · exact absurd hs (hne c hc2 hc')
  · intro c hc hlb
    have hc2 : IsCl k.antecedents k'.klauses c := by rw [← ha]; exact hc
    rw [he]
    by_cases hc' : IsClK k c
    · exact h.origLt c hc' (by rw [← hk.lbit c hc']; exact hlb)
    · rw [hn c hc2 hc'] at hlb; exact absurd hlb (by decide)
  · intro hs; rw [hst] at hs; exact absurd hs (by decide)
  · intro hs; rw [hst] at hs; exact absurd hs (by decide)

/-- At the root level, a literal `x` follows from a clause whose other literals are false and
  from the unit reasons of these literals. -/
theorem litT_of_reason {k : Kitten} (h : KS k) (hkt : KT k) (h0 : k.level = 0) {r x : Nat}
    (hneg : ∀ j, j < csize k.klauses r → clit k.klauses r j ≠ x →
      k.values[clit k.klauses r j]! = -1)
    {M : Nat → Bool} (hr : SatC M k.klauses r)
    (hu : ∀ j, j < csize k.klauses r → clit k.klauses r j ≠ x →
      SatC M k.klauses (k.reasons[clit k.klauses r j / 2]!).toNat) : LitT M x := by
  obtain ⟨i, hi, hl⟩ := hr
  by_cases hx : clit k.klauses r i = x
  · rw [← hx]; exact hl
  · exfalso
    have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
    have hvi := hneg i hi hx
    have hne0 : k.values[clit k.klauses r i]! ≠ 0 := by rw [hvi]; decide
    obtain ⟨hlt, hv2⟩ := h.vals.var hev hne0
    obtain ⟨_, _, hs1, hvar, hval⟩ := hkt.rootOK h0 (v := clit k.klauses r i / 2) (by omega) hv2
    obtain ⟨i', hi', hl'⟩ := hu i hi hx
    rw [hs1] at hi'
    rw [show i' = 0 by omega] at hl'
    rcases same_var hvar with e | e
    · rw [e, hvi] at hval; exact absurd hval (by decide)
    · rw [e] at hl'; exact (litT_xor M _).mp hl' hl

/-! ### The frame of `assign` -/

/-- The fields of the state `k'` after `assign x` with reason `r` in `k`, which sets reason
  `rr`: from them the semantic facts of `assign` follow. -/
structure AsgFrame (k k' : Kitten) (x r rr : UInt32) : Prop where
  values : k'.values = (k.values.set! x.toNat 1).set! (x ^^^ 1).toNat (-1)
  levels : k'.levels = k.levels.set! (x / 2).toNat k.level
  trail : k'.trail = k.trail.push x
  reasons : k'.reasons = k.reasons.set! (x / 2).toNat rr
  keeps : Keeps k.antecedents k.klauses k'.klauses
  newL : NewL k.antecedents k.klauses k'.klauses
  oldLit : ∀ c, IsClK k c → ∀ i, i < csize k.klauses c → clit k'.klauses c i = clit k.klauses c i
  hdr : ∀ c, IsClK k c → k'.klauses[c + 2]! = k.klauses[c + 2]!
  new : ∀ c, IsCl k.antecedents k'.klauses c → ¬ IsClK k c → k.level = 0 ∧
    csize k'.klauses c = 1 ∧ clit k'.klauses c 0 = x.toNat ∧ k'.klauses[c + 2]! = LEARNED_FLAG ∧
    (∀ M, SatAll M k.antecedents k.klauses → LitT M x.toNat) ∧
    (k.antecedents = true → ∀ M, SatAnts M k'.klauses c → LitT M x.toNat) ∧
    (k.antecedents = true → ∀ j, j < k'.klauses[c]!.toNat →
      csize k'.klauses (antRef k'.klauses c j) ≠ 0)
  units_old : ∀ u ∈ k.units, u ∈ k'.units
  units_new : ∀ u ∈ k'.units, u ∈ k.units ∨ (k.level = 0 ∧ u = rr)
  root0 : k.level = 0 → rr ∈ k'.units ∧ IsCl k.antecedents k'.klauses rr.toNat ∧
    csize k'.klauses rr.toNat = 1 ∧ clit k'.klauses rr.toNat 0 = x.toNat
  rrEq : k.level ≠ 0 → rr = r
  ant : k'.antecedents = k.antecedents
  inc : k'.inconsistent = k.inconsistent
  status : k'.status = k.status
  eor : k'.endOriginalRef = k.endOriginalRef
  lits : k'.lits = k.lits
  propagated : k'.propagated = k.propagated
  level : k'.level = k.level
  assumptions : k'.assumptions = k.assumptions

/-- The semantic facts of `assign` from its frame. -/
theorem AsgFrame.sem {k k' : Kitten} {x r rr : UInt32} (hF : AsgFrame k k' x r rr) (h : KS k)
    (hs : k.status = 0) (hkw : KW k) (hsem : KSemU k) (hx : x.toNat < k.lits)
    (hv : k.values[x.toNat]! = 0) :
    KSemU k' ∧ (∀ P E, WIcx k P E → WIcx k' P E) ∧ (UnitsTrue k → UnitsTrue k') ∧
      (AssumeOK k → AssumeOK k') ∧
      (DecAssm k → (k.level ≠ 0 → r = INVALID → k.level.toNat ≤ k.assumptions.size →
        x = k.assumptions[k.level.toNat - 1]!) → DecAssm k') := by
  have hxs : x.toNat < k.values.size := by rw [h.values_size]; have := h.lits_le; omega
  have hx1s : x.toNat ^^^ 1 < k.values.size :=
    xor_one_lt (by rw [h.values_size]; exact h.size_even) hxs
  have hvx1 : k.values[x.toNat ^^^ 1]! = 0 := by rw [h.vals.neg, hv]; rfl
  have hV : ∀ y, k'.values[y]! =
      if y = x.toNat then 1 else if y = x.toNat ^^^ 1 then -1 else k.values[y]! := by
    intro y; rw [hF.values, toNat_xor_one]; exact assign_vals_get _ y hxs hx1s
  have hfar : ∀ y, k.values[y]! ≠ 0 → y / 2 ≠ x.toNat / 2 := by
    intro y hy e
    rcases same_var e with e' | e' <;> rw [e'] at hy
    · exact hy hv
    · exact hy hvx1
  have hVfar : ∀ y, y / 2 ≠ x.toNat / 2 → k'.values[y]! = k.values[y]! := by
    intro y hy
    rw [hV, ite_eq_right (fun e => hy (by rw [e])), ite_eq_right (fun e => hy (by rw [e, xor_one_div]))]
  have hlvs : x.toNat / 2 < k.levels.size := by
    rw [h.levels_size]; have := h.lits_le; have := h.size_even; omega
  have hrss : x.toNat / 2 < k.reasons.size := by
    rw [h.reasons_size]; have := h.lits_le; have := h.size_even; omega
  have hLfar : ∀ v, v ≠ x.toNat / 2 → k'.levels[v]! = k.levels[v]! := by
    intro v hne; rw [hF.levels, toNat_div_two, gs_ne _ _ (Ne.symm hne)]
  have hLx : k'.levels[x.toNat / 2]! = k.level := by
    rw [hF.levels, toNat_div_two, gs_self _ _ _ hlvs]
  have hRfar : ∀ v, v ≠ x.toNat / 2 → k'.reasons[v]! = k.reasons[v]! := by
    intro v hne; rw [hF.reasons, toNat_div_two, gs_ne _ _ (Ne.symm hne)]
  have hRx : k'.reasons[x.toNat / 2]! = rr := by
    rw [hF.reasons, toNat_div_two, gs_self _ _ _ hrss]
  have hVx : k'.values[x.toNat]! = 1 := by rw [hV, ite_eq_left rfl]
  have hcl : ∀ c, IsClK k c → IsClK k' c := fun c hc => by
    show IsCl k'.antecedents k'.klauses c; rw [hF.ant]; exact hF.keeps.cl c hc
  have hT : ∀ i, i < k.trail.size → k'.trail[i]! = k.trail[i]! := fun i hi => by
    rw [hF.trail, gpush_lt _ _ hi]
  have hTx : k'.trail[k.trail.size]! = x := by rw [hF.trail, gpush_eq]
  have hTs : k'.trail.size = k.trail.size + 1 := by rw [hF.trail, Array.size_push]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply hsem.extend0 hkw.ant h.inc hF.keeps hF.newL hF.ant hF.inc (by rw [hF.status, hs]) hF.eor
    · intro c hc hn M hm
      obtain ⟨_, h1, h2, _, h4, _⟩ := hF.new c hc hn
      exact ⟨0, by omega, by rw [h2]; exact h4 M hm⟩
    · intro c hc hn ha M hm
      obtain ⟨_, h1, h2, _, _, h5, _⟩ := hF.new c hc hn
      exact ⟨0, by omega, by rw [h2]; exact h5 ha M hm⟩
    · intro c hc hn ha
      exact (hF.new c hc hn).2.2.2.2.2.2 ha
    · intro c hc hn
      rw [(hF.new c hc hn).2.1]; decide
    · intro c hc
      have hc2 : IsCl k.antecedents k'.klauses c := by rw [← hF.ant]; exact hc
      show (k'.klauses[c + 2]! &&& CORE_FLAG != 0) = false
      by_cases hc' : IsClK k c
      · rw [hF.hdr c hc']
        exact hsem.noCore (by rw [hs]; decide) c hc'
      · rw [(hF.new c hc2 hc').2.2.2.1]; decide
    · intro v hv1 hv2 hv3
      by_cases hvx : v = x.toNat / 2
      · subst hvx
        rw [hLx] at hv3
        obtain ⟨u1, u2, u3, u4⟩ := hF.root0 hv3
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hRx]
        · exact u1
        · show IsCl k'.antecedents _ _; rw [hF.ant]; exact u2
        · exact u3
        · rw [u4]
        · rw [u4]; exact hVx
      · rw [hF.lits] at hv1
        rw [hVfar _ (by omega)] at hv2
        rw [hLfar v hvx] at hv3
        obtain ⟨o1, o2, o3, o4, o5⟩ := hsem.root v hv1 hv2 hv3
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hRfar v hvx]
        · exact hF.units_old _ o1
        · exact hcl _ o2
        · rw [hF.keeps.size _ o2]; exact o3
        · rw [hF.oldLit _ o2 0 (by omega)]; exact o4
        · rw [hF.oldLit _ o2 0 (by omega), hVfar _ (by rw [o4]; exact hvx)]; exact o5
  · intro P E hw c hc hP h2 j hj hvj hpj hEj
    have hc2 : IsCl k.antecedents k'.klauses c := by rw [← hF.ant]; exact hc
    have hc' : IsClK k c := by
      refine Classical.byContradiction fun hn => ?_
      have := (hF.new c hc2 hn).2.1; omega
    have hsz := hF.keeps.size c hc'
    rw [hsz] at h2
    have hj' : j < csize k.klauses c := by omega
    rw [hF.oldLit c hc' j hj'] at hvj hpj hEj ⊢
    have hyx : clit k.klauses c j ≠ x.toNat := fun e => by
      rw [e, hVx] at hvj; exact absurd hvj (by decide)
    have hyx1 : clit k.klauses c j ≠ x.toNat ^^^ 1 := fun e => by
      have hp0 := hpj k.trail.size (by rw [hF.propagated]; exact h.propagated) (by omega)
      rw [hTx, e, xor_one_xor] at hp0; exact hp0 rfl
    have hyv : clit k.klauses c j / 2 ≠ x.toNat / 2 := fun e => by
      rcases same_var e with e' | e'
      · exact hyx e'
      · exact hyx1 e'
    rw [hVfar _ hyv] at hvj
    have hpk : Processed k (clit k.klauses c j) := fun i hi1 hi2 => by
      have := hpj i (by rw [hF.propagated]; exact hi1) (by omega)
      rwa [hT i hi2] at this
    obtain ⟨i, hi, hvi, hli⟩ := hw c hc' hP h2 j hj hvj hpk hEj
    have hfi := hfar _ (by rw [hvi]; decide)
    refine ⟨i, by rw [hsz]; exact hi, ?_, ?_⟩ <;> rw [hF.oldLit c hc' i hi]
    · rw [hVfar _ hfi]; exact hvi
    · rw [hLfar _ hfi, hLfar _ hyv]; exact hli
  · intro hu u hu'
    rcases hF.units_new u hu' with hu2 | ⟨h0, e⟩
    · obtain ⟨hm, hs1⟩ := h.units.mem u (by simpa using hu2)
      obtain ⟨t1, t2⟩ := hu u hu2
      have e := hF.oldLit _ hm 0 (by omega)
      have hfv := hfar _ (by rw [t1]; decide)
      unfold UnitTrue; rw [e, hVfar _ hfv, hLfar _ hfv]; exact ⟨t1, t2⟩
    · obtain ⟨_, _, _, u4⟩ := hF.root0 h0
      unfold UnitTrue; rw [e, u4, hVx, hLx, h0]; exact ⟨rfl, rfl⟩
  · intro ha i hi hl
    rw [hF.assumptions] at hi ⊢; rw [hF.level] at hl
    obtain ⟨a1, a2⟩ := ha i hi hl
    have hfv := hfar _ (by rw [a1]; decide)
    rw [hVfar _ hfv, hLfar _ hfv]; exact ⟨a1, a2⟩
  · intro hd hdx i hi hl hr hle
    rw [hTs] at hi
    rw [hF.assumptions] at hle ⊢
    by_cases hit : i < k.trail.size
    · rw [hT i hit] at hl hr hle ⊢
      have hfv := hfar _ (hkw.trail_lit i hit).2
      rw [hLfar _ hfv] at hl hle ⊢
      rw [hRfar _ hfv] at hr
      exact hd i hit hl hr hle
    · have hie : i = k.trail.size := by omega
      subst hie
      rw [hTx] at hl hr hle ⊢
      rw [hLx] at hl hle ⊢
      rw [hRx] at hr
      rw [hF.rrEq hl] at hr
      exact hdx hl hr hle


/-- The frame of `assign` of a literal with a good reason in a search state, if
  `outOfResources` stays unset. -/
theorem assign_asgFrame {k : Kitten} (h : KS k) (hkt0 : k.level = 0 → KT k) {x r : UInt32}
    (hr : GoodReason k x r) (hf : (k.assign x r).outOfResources = false) :
    ∃ rr, AsgFrame k (k.assign x r) x r rr := by
  have hp := h.arena.parse
  by_cases h0 : k.level = 0
  · have hkt := hkt0 h0
    rw [assign_eq0 k x r h0] at hf ⊢
    have hres : (assign0 k x).resolved = #[] := h.resolved
    have hkl : (assign0 k x).klause = #[] := h.klause
    rcases rootReason_cases (assign0 k x) x r hres hkl with ⟨hle, e⟩ | ⟨hgt, hlt, -⟩ | ⟨_, _, e⟩
    · rw [e]
      rcases hr.2 h0 with ⟨hc, hc1, hu, hl0⟩ | ⟨_, h2, _⟩
      · exact ⟨r,
          { values := rfl, levels := rfl, trail := rfl, reasons := rfl,
            keeps := Keeps.refl _ _, newL := NewL.refl _ _, oldLit := fun _ _ _ _ => rfl,
            hdr := fun _ _ => rfl, new := fun _ hc hn => absurd hc hn,
            units_old := fun _ hu => hu, units_new := fun _ hu => Or.inl hu,
            root0 := fun _ => ⟨hu, hc, hc1, hl0⟩, rrEq := fun h1 => absurd h0 h1,
            ant := rfl, inc := rfl, status := rfl, eor := rfl, lits := rfl, propagated := rfl,
            level := rfl, assumptions := rfl }⟩
      · exfalso; have : csize k.klauses r.toNat = ((assign0 k x).ksize r.toNat).toNat := rfl
        omega
    · obtain ⟨E, e⟩ := rootReason_learned (assign0 k x) x r hres hkl hgt hlt
      obtain ⟨R, eR, hRsz, -, hRm⟩ := rootAntecedents_eq (assign0 k x) x r
      have eR' : ((assign0 k x).rootAntecedents x r).resolved = R := by rw [eR]; simp [hres]
      rw [e, eR']
      have ecs : ((assign0 k x).ksize r.toNat).toNat = csize k.klauses r.toNat := rfl
      obtain ⟨hrc, hr2, hneg⟩ : IsClK k r.toNat ∧ 2 ≤ csize k.klauses r.toNat ∧
          ∀ j, j < csize k.klauses r.toNat → clit k.klauses r.toNat j ≠ x.toNat →
            k.values[clit k.klauses r.toNat j]! = -1 := by
        rcases hr.2 h0 with ⟨_, hc1, _⟩ | hb
        · exfalso; omega
        · exact hb
      have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
      have hlitR : ∀ j, j < csize k.klauses r.toNat → clit k.klauses r.toNat j ≠ x.toNat →
          RootOK k (clit k.klauses r.toNat j / 2) := by
        intro j hj hne
        have hne0 : k.values[clit k.klauses r.toNat j]! ≠ 0 := by rw [hneg j hj hne]; decide
        obtain ⟨hlt', hv2⟩ := h.vals.var hev hne0
        exact hkt.rootOK h0 (by omega) hv2
      have ekl : ∀ j, ((assign0 k x).klit r.toNat j).toNat = clit k.klauses r.toNat j :=
        fun _ => rfl
      have ekl2 : ∀ j, ((assign0 k x).klit r.toNat j / 2).toNat = clit k.klauses r.toNat j / 2 :=
        fun j => by rw [toNat_div_two]; rfl
      have hRcl : ∀ y ∈ R, IsClK k y.toNat ∧ csize k.klauses y.toNat ≠ 0 := by
        intro y hy
        rcases hRm y hy with rfl | ⟨j, hj, hne, rfl⟩
        · exact ⟨hrc, by omega⟩
        · rw [ecs] at hj
          have hne' : clit k.klauses r.toNat j ≠ x.toNat := fun e' =>
            hne (UInt32.toNat_inj.mp (by rw [ekl]; exact e'))
          obtain ⟨_, o2, o3, _⟩ := hlitR j hj hne'
          show IsClK k (k.reasons[((assign0 k x).klit r.toNat j / 2).toNat]!).toNat ∧ _
          rw [ekl2]; refine ⟨o2, ?_⟩
          show csize k.klauses (k.reasons[clit k.klauses r.toNat j / 2]!).toNat ≠ 0
          rw [o3]; decide
      have hK : (#[x] : Array UInt32).size < 2 ^ 32 := by simp
      have hRs : lAux k.antecedents R < 2 ^ 32 := by
        unfold lAux; split
        · have := h.toKSb.lits_le_pow
          have := h.toKSb.csize_le hrc
          omega
        · omega
      have hlt' : k.klauses.size < MAX_REF := hlt
      have hsz : (UInt32.ofNat k.klauses.size).toNat = k.klauses.size :=
        toNat_ofNat_lt (by unfold MAX_REF at hlt'; omega)
      have hcsn : csize (lArena k.antecedents k.klauses #[x] R) k.klauses.size = 1 := by
        rw [csize_lArena_new _ _ _ _ hK]; rfl
      have hclitn : clit (lArena k.antecedents k.klauses #[x] R) k.klauses.size 0 = x.toNat := by
        rw [clit_lArena_new _ _ _ _ (by simp)]; rfl
      have hKe := Keeps.lArena #[x] R hp hK hRs
      have hNe := NewL.lArena #[x] R hp hK hRs
      have hmem := rootAntecedents_mem (assign0 k x) x r
      rw [eR'] at hmem
      have hantR : k.antecedents = true → ∀ j,
          j < (lArena k.antecedents k.klauses #[x] R)[k.klauses.size]!.toNat →
          j < R.size ∧
            antRef (lArena k.antecedents k.klauses #[x] R) k.klauses.size j = R[j]!.toNat := by
        intro ha j hj
        have hl : lAux k.antecedents R = R.size := by unfold lAux; simp [ha]
        rw [lArena_aux, hl, toNat_ofNat_lt (by rw [← hl]; exact hRs)] at hj
        refine ⟨hj, ?_⟩
        unfold antRef
        rw [hcsn, show k.klauses.size + 3 + 1 + j =
            k.klauses.size + 3 + (#[x] : Array UInt32).size + j by simp,
          lArena_R _ _ _ _ (by rw [hl]; exact hj)]
      have hRsat : ∀ M, SatAnts M (lArena k.antecedents k.klauses #[x] R) k.klauses.size →
          k.antecedents = true → ∀ y ∈ R, SatC M k.klauses y.toNat := by
        intro M hm ha y hy
        obtain ⟨j, hj, hjy⟩ := Array.getElem_of_mem hy
        have hl : lAux k.antecedents R = R.size := by unfold lAux; simp [ha]
        have hjl : j < (lArena k.antecedents k.klauses #[x] R)[k.klauses.size]!.toNat := by
          rw [lArena_aux, hl, toNat_ofNat_lt (by rw [← hl]; exact hRs)]; exact hj
        have h1 := hm j hjl
        rw [(hantR ha j hjl).2, getElem!_pos R j hj, hjy] at h1
        exact (hKe.satC (hRcl y hy).1 M).mp h1
      refine ⟨UInt32.ofNat k.klauses.size,
        { values := rfl, levels := rfl, trail := rfl, reasons := rfl, keeps := hKe, newL := hNe,
          oldLit := fun c hc i hi => clit_lArena_old _ _ _ _ hp hc hi,
          hdr := fun c hc => header_lArena_old _ _ _ _ hp hc (by decide),
          new := ?_,
          units_old := fun u hu => Array.mem_push_of_mem _ hu,
          units_new := fun u hu => ?_,
          root0 := fun _ => ⟨Array.mem_push_self .., ?_, by rw [hsz]; exact hcsn,
            by rw [hsz]; exact hclitn⟩,
          rrEq := fun h1 => absurd h0 h1,
          ant := rfl, inc := rfl, status := rfl, eor := rfl, lits := rfl, propagated := rfl,
          level := rfl, assumptions := rfl }⟩
      · intro c hc hn
        rcases (isCl_lArena _ _ _ _ hp hK hRs c).mp hc with hc' | hc'
        · exact absurd hc' hn
        subst hc'
        have hmemR : k.antecedents = true → r ∈ R ∧ ∀ j, j < csize k.klauses r.toNat →
            clit k.klauses r.toNat j ≠ x.toNat → k.reasons[clit k.klauses r.toNat j / 2]! ∈ R := by
          intro ha
          obtain ⟨m1, m2⟩ := hmem ha
          refine ⟨m1, fun j hj hne => ?_⟩
          have hne' : (assign0 k x).klit r.toNat j ≠ x := fun e' => hne (by rw [← ekl, e'])
          have := m2 j (by rw [ecs]; exact hj) hne'
          rw [ekl2] at this; exact this
        refine ⟨h0, hcsn, hclitn, lArena_flags _ _ _ _, fun M hm => ?_, fun ha M hm => ?_,
          fun ha j hj => ?_⟩
        · exact litT_of_reason h hkt h0 hneg (hm _ hrc) fun j hj hne => hm _ (hlitR j hj hne).2.1
        · have hR := hRsat M hm ha
          obtain ⟨m1, m2⟩ := hmemR ha
          exact litT_of_reason h hkt h0 hneg (hR _ m1) fun j hj hne => hR _ (m2 j hj hne)
        · obtain ⟨hj', e'⟩ := hantR ha j hj
          have hy : R[j]! ∈ R := by rw [getElem!_pos R j hj']; exact Array.getElem_mem hj'
          show csize (lArena k.antecedents k.klauses #[x] R)
            (antRef (lArena k.antecedents k.klauses #[x] R) k.klauses.size j) ≠ 0
          rw [e', hKe.size _ (hRcl _ hy).1]
          exact (hRcl _ hy).2
      · rcases Array.mem_push.mp hu with hu | hu
        · exact Or.inl hu
        · exact Or.inr ⟨h0, hu⟩
      · rw [hsz]; exact (isCl_lArena _ _ _ _ hp hK hRs _).mpr (Or.inr rfl)
    · rw [e] at hf; simp at hf
  · obtain ⟨A, U, L, E, F, rr, e, _, hne⟩ := assign_shape k x r h.resolved h.klause
    obtain ⟨e1, e2, _, _, _, e6⟩ := hne h0
    rw [e]; subst e1 e2
    exact ⟨rr,
      { values := rfl, levels := rfl, trail := rfl, reasons := rfl,
        keeps := Keeps.refl _ _, newL := NewL.refl _ _, oldLit := fun _ _ _ _ => rfl,
        hdr := fun _ _ => rfl, new := fun _ hc hn => absurd hc hn,
        units_old := fun _ hu => hu, units_new := fun _ hu => Or.inl hu,
        root0 := fun h' => absurd h' h0, rrEq := fun _ => e6,
        ant := rfl, inc := rfl, status := rfl, eor := rfl, lits := rfl, propagated := rfl,
        level := rfl, assumptions := rfl }⟩



/-- `assign x` changes the value, level and reason of no assigned literal. -/
theorem AsgFrame.far {k k' : Kitten} {x r rr : UInt32} (hF : AsgFrame k k' x r rr) (h : KS k)
    (hx : x.toNat < k.lits) (hv : k.values[x.toNat]! = 0) {y : Nat} (hy : k.values[y]! ≠ 0) :
    k'.values[y]! = k.values[y]! ∧ k'.levels[y / 2]! = k.levels[y / 2]! ∧
      k'.reasons[y / 2]! = k.reasons[y / 2]! := by
  have hxs : x.toNat < k.values.size := by rw [h.values_size]; have := h.lits_le; omega
  have hx1s : x.toNat ^^^ 1 < k.values.size :=
    xor_one_lt (by rw [h.values_size]; exact h.size_even) hxs
  have hvx1 : k.values[x.toNat ^^^ 1]! = 0 := by rw [h.vals.neg, hv]; rfl
  have hyx : y / 2 ≠ x.toNat / 2 := by
    intro e
    rcases same_var e with e' | e' <;> rw [e'] at hy
    · exact hy hv
    · exact hy hvx1
  refine ⟨?_, ?_, ?_⟩
  · rw [hF.values, toNat_xor_one, assign_vals_get _ y hxs hx1s,
      ite_eq_right (fun e => hyx (by rw [e])),
      ite_eq_right (fun e => hyx (by rw [e, xor_one_div]))]
  · rw [hF.levels, toNat_div_two, gs_ne _ _ (Ne.symm hyx)]
  · rw [hF.reasons, toNat_div_two, gs_ne _ _ (Ne.symm hyx)]

/-- `assign x` makes `x` true at the current level with reason `rr`. -/
theorem AsgFrame.atX {k k' : Kitten} {x r rr : UInt32} (hF : AsgFrame k k' x r rr) (h : KS k)
    (hx : x.toNat < k.lits) :
    k'.values[x.toNat]! = 1 ∧ k'.levels[x.toNat / 2]! = k.level ∧
      k'.reasons[x.toNat / 2]! = rr := by
  have hxs : x.toNat < k.values.size := by rw [h.values_size]; have := h.lits_le; omega
  have hx1s : x.toNat ^^^ 1 < k.values.size :=
    xor_one_lt (by rw [h.values_size]; exact h.size_even) hxs
  have hlvs : x.toNat / 2 < k.levels.size := by
    rw [h.levels_size]; have := h.lits_le; have := h.size_even; omega
  have hrss : x.toNat / 2 < k.reasons.size := by
    rw [h.reasons_size]; have := h.lits_le; have := h.size_even; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hF.values, toNat_xor_one, assign_vals_get _ _ hxs hx1s, ite_eq_left rfl]
  · rw [hF.levels, toNat_div_two, gs_self _ _ _ hlvs]
  · rw [hF.reasons, toNat_div_two, gs_self _ _ _ hrss]

/-- `assign_sem` for a state with the trail invariant only at the root level (above it, the
  invariant between API calls suffices). -/
theorem assign_semW {k : Kitten} (h : KS k) (hs : k.status = 0) (hkw : KW k)
    (hkt0 : k.level = 0 → KT k) (hsem : KSemU k)
    {x r : UInt32} (hx : x.toNat < k.lits) (hv : k.values[x.toNat]! = 0) (hr : GoodReason k x r)
    (hf : (k.assign x r).outOfResources = false) :
    KSemU (k.assign x r) ∧ Keeps k.antecedents k.klauses (k.assign x r).klauses ∧
      NewL k.antecedents k.klauses (k.assign x r).klauses ∧ OrigEq k (k.assign x r) ∧
      (∀ P E, WIcx k P E → WIcx (k.assign x r) P E) ∧ (UnitsTrue k → UnitsTrue (k.assign x r)) ∧
      (AssumeOK k → AssumeOK (k.assign x r)) ∧
      (DecAssm k → (k.level ≠ 0 → r = INVALID → k.level.toNat ≤ k.assumptions.size →
        x = k.assumptions[k.level.toNat - 1]!) → DecAssm (k.assign x r)) := by
  obtain ⟨rr, hF⟩ := assign_asgFrame h hkt0 hr hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF.sem h hs hkw hsem hx hv
  exact ⟨h1, hF.keeps, hF.newL, OrigEq.of_keeps hF.ant hF.keeps hF.newL, h2, h3, h4, h5⟩

/-- `assign` of an unassigned literal `x` with a good reason `r` in a search state: if
  `outOfResources` stays unset, the semantic invariant holds, the arena keeps its clauses (at the
  root level a learned unit may be added), the original clauses are the same, and the watch
  invariant (for any clauses and exceptions), the true units, the true assumptions and (if a
  decision on an assumption level is that assumption) the decisions on assumptions are kept. -/
theorem assign_sem {k : Kitten} (h : KS k) (hs : k.status = 0) (hkt : KT k) (hsem : KSemU k)
    {x r : UInt32} (hx : x.toNat < k.lits) (hv : k.values[x.toNat]! = 0) (hr : GoodReason k x r)
    (hf : (k.assign x r).outOfResources = false) :
    KSemU (k.assign x r) ∧ Keeps k.antecedents k.klauses (k.assign x r).klauses ∧
      NewL k.antecedents k.klauses (k.assign x r).klauses ∧ OrigEq k (k.assign x r) ∧
      (∀ P E, WIcx k P E → WIcx (k.assign x r) P E) ∧ (UnitsTrue k → UnitsTrue (k.assign x r)) ∧
      (AssumeOK k → AssumeOK (k.assign x r)) ∧
      (DecAssm k → (k.level ≠ 0 → r = INVALID → k.level.toNat ≤ k.assumptions.size →
        x = k.assumptions[k.level.toNat - 1]!) → DecAssm (k.assign x r)) :=
  assign_semW h hs hkt.toKW (fun _ => hkt) hsem hx hv hr hf

end Kitten
end LeanKissat
