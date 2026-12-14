import LeanKissat.Proofs.KittenSemAssign

/-!
# Kitten proofs: propagation and the semantic invariants

Unit propagation keeps the semantic invariant and the original clauses, the true units, the
decisions on assumptions and the true assumptions. It keeps the watch invariant: without a
conflict for all literals, with a conflict except for the literals on the current level. The
unit loop at the root level keeps the semantic invariant and the watch invariant, and without a
falsified unit it makes all units true.
-/

namespace LeanKissat
namespace Kitten

/-! ### `assign` does not read the watches -/

private theorem pushOtherReasons_setW (k : Kitten) (W : Array (Array Katch)) (c : Nat)
    (lit : UInt32) (i n : Nat) :
    ({ k with watches := W } : Kitten).pushOtherReasons c lit i n =
      { k.pushOtherReasons c lit i n with watches := W } := by
  induction h : n - i generalizing k i with
  | zero =>
    conv => lhs; rw [pushOtherReasons, ite_eq_right (show ¬ i < n by omega)]
    conv => rhs; rw [pushOtherReasons, ite_eq_right (show ¬ i < n by omega)]
  | succ m ih =>
    conv => lhs; rw [pushOtherReasons, ite_eq_left (show i < n by omega)]
    conv => rhs; rw [pushOtherReasons, ite_eq_left (show i < n by omega)]
    dsimp only
    split <;> split
    · exact ih { k with resolved := k.resolved.push k.reasons[(k.klit c i / 2).toNat]! } (i + 1)
        (by omega)
    · rename_i h1 h2; exact absurd h1 h2
    · rename_i h1 h2; exact absurd h2 h1
    · exact ih k (i + 1) (by omega)

private theorem rootAntecedents_setW (k : Kitten) (W : Array (Array Katch)) (lit reason : UInt32) :
    ({ k with watches := W } : Kitten).rootAntecedents lit reason =
      { k.rootAntecedents lit reason with watches := W } := by
  unfold rootAntecedents
  dsimp only
  by_cases ha : k.antecedents = true
  · rw [ite_eq_left ha, ite_eq_left ha]
    exact pushOtherReasons_setW { k with resolved := k.resolved.push reason } W _ _ _ _
  · rw [ite_eq_right ha, ite_eq_right ha]

private theorem newLearnedKlause_setW (k : Kitten) (W : Array (Array Katch))
    (hk : k.klause.size = 1) :
    ({ k with watches := W } : Kitten).newLearnedKlause =
      (k.newLearnedKlause.1, { k.newLearnedKlause.2 with watches := W }) := by
  by_cases hlt : k.klauses.size < MAX_REF
  · refine Prod.ext ?_ ?_
    · show ({ k with watches := W } : Kitten).newLearnedKlause.1 = k.newLearnedKlause.1
      rw [newLearnedKlause_fst { k with watches := W } hlt, newLearnedKlause_fst k hlt]
    · show ({ k with watches := W } : Kitten).newLearnedKlause.2 =
        { k.newLearnedKlause.2 with watches := W }
      rw [newLearnedKlause_snd' { k with watches := W } hlt (by dsimp only; omega),
        newLearnedKlause_snd' k hlt (by omega)]
      simp only [cW, hk, Nat.one_ne_zero, false_or, ↓reduceIte]
  · rw [newLearnedKlause_full { k with watches := W } (by dsimp only; omega),
      newLearnedKlause_full k (by omega)]

private theorem rootReason_setW (k : Kitten) (W : Array (Array Katch)) (lit reason : UInt32)
    (hkl : k.klause = #[]) :
    ({ k with watches := W } : Kitten).rootReason lit reason =
      ((k.rootReason lit reason).1, { (k.rootReason lit reason).2 with watches := W }) := by
  rw [rootReason_eq, rootReason_eq]
  split <;> split
  · rename_i h1 _
    rw [rootAntecedents_setW]
    have hK : ({ k.rootAntecedents lit reason with
        klause := (k.rootAntecedents lit reason).klause.push lit } : Kitten).klause.size = 1 := by
      obtain ⟨R, e, _⟩ := rootAntecedents_eq k lit reason
      rw [e]; simp [hkl]
    have e := newLearnedKlause_setW _ W hK
    dsimp only at e ⊢
    rw [e]
  · rename_i h1 h2; exact absurd h1 h2
  · rename_i h1 h2; exact absurd h2 h1
  · rfl

private theorem assign_setW (k : Kitten) (W : Array (Array Katch)) (x r : UInt32)
    (hkl : k.klause = #[]) :
    ({ k with watches := W } : Kitten).assign x r = { k.assign x r with watches := W } := by
  rw [assign_eq, assign_eq]
  dsimp only
  split
  · have e := rootReason_setW (assign0 k x) W x r hkl
    unfold assign0 at e ⊢
    dsimp only at e ⊢
    rw [e]
  · rfl

private theorem KSemU.setW {k : Kitten} (h : KSemU k) (W : Array (Array Katch)) :
    KSemU { k with watches := W } :=
  { h with core := fun hs => { h.core hs with } }

private theorem KSemU.ofSetW {k : Kitten} {W : Array (Array Katch)}
    (h : KSemU { k with watches := W }) : KSemU k :=
  { h with core := fun hs => { h.core hs with } }

/-- `assign_sem` for a state whose watch lists can be replaced by those of a state with the
  structural invariant. -/
private theorem assign_sem_w {k : Kitten} (W : Array (Array Katch)) (h : KS { k with watches := W })
    (hs : k.status = 0) (hkt : KT k) (hsem : KSemU k) {x r : UInt32} (hx : x.toNat < k.lits)
    (hv : k.values[x.toNat]! = 0) (hr : GoodReason k x r)
    (hf : (k.assign x r).outOfResources = false) :
    KSemU (k.assign x r) ∧ Keeps k.antecedents k.klauses (k.assign x r).klauses ∧
      NewL k.antecedents k.klauses (k.assign x r).klauses ∧ OrigEq k (k.assign x r) ∧
      (∀ P E, WIcx k P E → WIcx (k.assign x r) P E) ∧ (UnitsTrue k → UnitsTrue (k.assign x r)) ∧
      (AssumeOK k → AssumeOK (k.assign x r)) ∧
      (DecAssm k → (k.level ≠ 0 → r = INVALID → k.level.toNat ≤ k.assumptions.size →
        x = k.assumptions[k.level.toNat - 1]!) → DecAssm (k.assign x r)) := by
  have e := assign_setW k W x r h.klause
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := assign_sem (k := { k with watches := W }) h hs
    (hkt.setW W) (hsem.setW W) hx hv hr (by rw [e]; exact hf)
  rw [e] at a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨a1.ofSetW, a2, a3, a4, a5, a6, a7, a8⟩

/-! ### Small facts -/

private theorem ValsP.pos_one {V : Array Int8} {lits : Nat} (h : ValsP V lits) {y : Nat}
    (hy : V[y]! > 0) : V[y]! = 1 := by
  rcases h.vals y with e | e | e <;> rw [e] at hy ⊢ <;> first | rfl | exact absurd hy (by decide)

/-- A clause reference is not `INVALID`. -/
private theorem ref_ne_invalid {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) {r : UInt32}
    (hc : IsClK k r.toNat) : r ≠ INVALID := fun e => by
  have := h.arena.ref_lt _ hc
  rw [e, toNat_INVALID] at this
  exact absurd this (by decide)

/-- `assign` makes its literal true. -/
private theorem assign_val_self {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) {x r : UInt32}
    (hres : k.resolved = #[]) (hkl : k.klause = #[]) (hx : x.toNat < k.lits) :
    (k.assign x r).values[x.toNat]! = 1 := by
  obtain ⟨A, U, L, E, F, rr, e, _, _⟩ := assign_shape k x r hres hkl
  have hs := h.values_size
  have hle := h.lits_le
  have hx' : x.toNat < k.values.size := by omega
  have hx1 : x.toNat ^^^ 1 < k.values.size := xor_one_lt (by rw [hs]; exact h.size_even) hx'
  rw [e]
  show ((k.values.set! x.toNat 1).set! (x ^^^ 1).toNat (-1))[x.toNat]! = 1
  rw [toNat_xor_one, assign_vals_get _ _ hx' hx1, ite_eq_left rfl]

/-- The watches kept before `q` in the watch loop are watches of `nl`. -/
private theorem PS.watch_lt {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : PS k nl ws p q) {i : Nat} (hi : i < q) :
    WatchOK k.antecedents k.klauses nl.toNat ws[i]! := by
  have hiw : i < ws.size := by have := h.qp; have := h.ps; omega
  apply h.ks.watch.ok nl.toNat
  unfold vwl
  rw [ite_eq_left rfl, getElem!_pos ws i hiw]
  apply List.mem_append_left
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp; omega, by simp⟩

/-- The state of the watch loop with the virtual watch list of `nl` attached. -/
private theorem PS.virt {k0 k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : PS k nl ws p q) (hf : PFrame k0 k) (hm : ∀ v : Nat, k0.marks[v]! = false)
    (han : k0.analyzed = #[]) (hnl : nl.toNat < k0.lits) :
    KS { k with
      watches := k.watches.set! nl.toNat (ws.toList.take q ++ ws.toList.drop p).toArray } := by
  have hn : nl.toNat < k.watches.size := by
    rw [h.ks.watches_size]; have := h.ks.lits_le; have := hf.lits; omega
  have e := wlOf_set k nl.toNat (ws.toList.take q ++ ws.toList.drop p).toArray hn
  dsimp only at e
  refine ⟨?_, ?_, ?_, h.res, h.kl⟩
  · rw [e]; exact h.ks.setWatches _ (by simp)
  · intro v; show k.marks[v]! = false; rw [hf.marks]; exact hm v
  · show k.analyzed = #[]; rw [hf.analyzed]; exact han

/-! ### The watch loop -/

/-- The semantic part of the invariant of the watch loop from `k0`: the semantic invariant, the
  original clauses of `k0`, the true units, the decisions on assumptions, the true assumptions,
  the watch invariant, and a true literal in the clause of every watch kept before `q`. -/
private def SemPL (k0 k : Kitten) (ws : Array Katch) (q : Nat) : Prop :=
  KSemU k ∧ OrigEq k0 k ∧ UnitsTrue k ∧ DecAssm k ∧ AssumeOK k ∧ WI k ∧
    ∀ i, i < q → ∃ x, InCl k.klauses ws[i]!.ref.toNat x ∧ k.values[x]! = 1

/-- The invariant of the watch loop with its semantic part. -/
private def PTS (k0 : Kitten) (nl : UInt32) (k : Kitten) (ws : Array Katch) (p q : Nat) : Prop :=
  PT k0 nl k ws p q ∧ (k.outOfResources = false → SemPL k0 k ws q)

private theorem PTS.keep {k0 k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : PTS k0 nl k ws p q) (hp : p < ws.size) (hb : k.values[ws[p].blit.toNat]! > 0) :
    PTS k0 nl k (ws.set! q ws[p]) (p + 1) (q + 1) := by
  obtain ⟨⟨hps, hf, hkt, hnl⟩, hs⟩ := h
  refine ⟨⟨hps.keep hp, hf, hkt, hnl⟩, fun hfl => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hs hfl
  refine ⟨a1, a2, a3, a4, a5, a6, fun i hi => ?_⟩
  have hq : q < ws.size := by have := hps.qp; omega
  by_cases hiq : i = q
  · subst hiq
    rw [gs_self _ _ _ hq]
    exact ⟨_, (hps.watch hp).blit, hps.ks.vals.pos_one hb⟩
  · rw [gs_ne _ _ (Ne.symm hiq)]
    exact a7 i (by omega)

private theorem PTS.blitOther {k0 k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : PTS k0 nl k ws p q) (hp : p < ws.size) (ho : k.values[(otherLit k nl ws[p]).toNat]! > 0) :
    PTS k0 nl k ((ws.set! q ws[p]).set! (q + 1 - 1) { ws[p] with blit := otherLit k nl ws[p] })
      (p + 1) (q + 1) := by
  obtain ⟨⟨hps, hf, hkt, hnl⟩, hs⟩ := h
  refine ⟨⟨hps.blitOther hp, hf, hkt, hnl⟩, fun hfl => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hs hfl
  refine ⟨a1, a2, a3, a4, a5, a6, fun i hi => ?_⟩
  have hq : q < ws.size := by have := hps.qp; omega
  rw [show q + 1 - 1 = q by omega]
  by_cases hiq : i = q
  · subst hiq
    rw [gs_self _ _ _ (by simp; omega)]
    have hw := hps.watch hp
    refine ⟨_, ?_, hps.ks.vals.pos_one ho⟩
    show InCl k.klauses ws[p].ref.toNat (otherLit k nl ws[p]).toNat
    have := hw.two
    rcases otherLit_spec hw with ⟨_, e⟩ | ⟨_, e⟩
    · exact ⟨1, by omega, e.symm⟩
    · exact ⟨0, by omega, e.symm⟩
  · rw [gs_ne _ _ (Ne.symm hiq), gs_ne _ _ (Ne.symm hiq)]
    exact a7 i (by omega)

private theorem PTS.assign {k0 k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : PTS k0 nl k ws p q) (hp : p < ws.size) (hm : ∀ v : Nat, k0.marks[v]! = false)
    (han : k0.analyzed = #[]) (hnl : nl.toNat < k0.lits) {x : UInt32}
    (hP : PS (k.assign x ws[p].ref) nl (ws.set! q ws[p]) (p + 1) (q + 1) ∧
      PFrame k (k.assign x ws[p].ref))
    (hx : x.toNat < k.lits) (hv : k.values[x.toNat]! = 0) (hg : GoodReason k x ws[p].ref)
    (hin : InCl k.klauses ws[p].ref.toNat x.toNat) :
    PTS k0 nl (k.assign x ws[p].ref) (ws.set! q ws[p]) (p + 1) (q + 1) := by
  refine ⟨h.1.assignStep hp hP hx hv hg, fun hf => ?_⟩
  obtain ⟨⟨hps, hfr, hkt, _⟩, hs⟩ := h
  have hf0 := assign_flag hps.res hps.kl x ws[p].ref hf
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hs hf0
  have hw := hps.watch hp
  obtain ⟨b1, b2, _, b4, b5, b6, b7, b8⟩ :=
    assign_sem_w _ (hps.virt hfr hm han hnl) hps.st (hkt hf0) a1 hx hv hg hf
  have href := ref_ne_invalid hps.ks hw.cl
  refine ⟨b1, a2.trans b4, b6 a3, b8 a4 (fun _ e => absurd e href), b7 a5, b5 _ _ a6,
    fun i hi => ?_⟩
  have hq : q < ws.size := by have := hps.qp; omega
  by_cases hiq : i = q
  · subst hiq
    rw [gs_self _ _ _ hq]
    exact ⟨_, (b2.lits _ hw.cl _).mpr hin, assign_val_self hps.ks hps.res hps.kl hx⟩
  · rw [gs_ne _ _ (Ne.symm hiq)]
    obtain ⟨y, hy1, hy2⟩ := a7 i (by omega)
    exact ⟨y, (b2.lits _ (hps.watch_lt (by omega)).cl _).mpr hy1,
      by rw [hP.2.mono y (by rw [hy2]; decide)]; exact hy2⟩

/-- Moving the watch of a clause to a non-false replacement keeps the semantic part. -/
private theorem semPL_move {k0 k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (hps : PS k nl ws p q) (hkt : KT k) (hs : SemPL k0 k ws q) (hp : p < ws.size) {r : Nat}
    {repl : UInt32} (hr2 : 2 ≤ r) (hrs : r < csize k.klauses ws[p].ref.toNat)
    (hrep : repl.toNat = clit k.klauses ws[p].ref.toNat r) (hrv : 0 ≤ k.values[repl.toNat]!)
    (h3 : 3 ≤ csize k.klauses ws[p].ref.toNat) (W : Array (Array Katch)) :
    SemPL k0 { k with
      klauses := mvA k.klauses ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r
      watches := W } (ws.set! q ws[p]) q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hs
  have hw := hps.watch hp
  have hpa := hps.ks.arena.parse
  have hK := Keeps.mvA (other := otherLit k nl ws[p]) (replacement := repl) (notLit := nl) hpa
    hw.cl hr2 hrs hrep (otherLit_spec hw)
  have hN := NewL.mvA (other := otherLit k nl ws[p]) (replacement := repl) (notLit := nl) hpa
    hw.cl hr2 hrs
  obtain ⟨hst, hcs⟩ := mvA_starts (other := otherLit k nl ws[p]) (replacement := repl)
    (notLit := nl) hpa hw.cl hr2 hrs
  have hcl : ∀ d,
      IsCl k.antecedents (mvA k.klauses ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r) d →
      IsClK k d := fun d hd => by
    unfold IsCl at hd; unfold IsClK IsCl; rw [hst] at hd; exact hd
  have hclit := fun (d i : Nat) (hd : IsClK k d) (hi : i < csize k.klauses d) =>
    mvA_clit (other := otherLit k nl ws[p]) (replacement := repl) (notLit := nl) hpa hw.cl hr2 hrs
      hd hi
  have hne : ∀ d i, IsClK k d → d ≠ ws[p].ref.toNat → i < csize k.klauses d →
      clit (mvA k.klauses ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r) d i =
        clit k.klauses d i := fun d i hd hdc hi => by
    rw [hclit _ _ hd hi]; simp [hdc]
  refine ⟨?_, a2.trans (OrigEq.of_keeps rfl hK hN), ?_, a4, a5, ?_, ?_⟩
  · refine a1.transfer hkt.ant hps.ks.inc (fun hs20 => ?_) hK hcl (fun d hd => ?_) rfl rfl rfl
      rfl (fun _ => Iff.rfl) rfl rfl rfl rfl rfl rfl rfl
    · rw [hps.st] at hs20; exact absurd hs20 (by decide)
    · unfold Kitten.isCore Kitten.kflags
      dsimp only
      have e0 := lit_ne_header hpa hw.cl hd (j := 0) (by omega)
      have e1 := lit_ne_header hpa hw.cl hd (j := 1) (by omega)
      have e2 := lit_ne_header hpa hw.cl hd (j := r) hrs
      rw [mvA_get_ne hpa hw.cl hr2 hrs (by omega) (by omega) (by omega)]
  · intro u hu
    have hu' := hps.ks.units.mem u (by simpa using hu)
    obtain ⟨v1, v2⟩ := a3 u hu
    have hun : u.toNat ≠ ws[p].ref.toNat := fun e => by
      have := hu'.2; rw [e] at this; omega
    unfold UnitTrue
    dsimp only
    rw [hne _ 0 hu'.1 hun (by rw [hu'.2]; omega)]
    exact ⟨v1, v2⟩
  · intro d hd _ h2 j hj hval hproc _
    have hd' := hcl d hd
    rw [hcs d hd'] at h2 ⊢
    by_cases hdc : d = ws[p].ref.toNat
    · subst hdc
      have e0 : clit (mvA k.klauses ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r)
          ws[p].ref.toNat 0 = (otherLit k nl ws[p]).toNat := by
        rw [hclit _ _ hw.cl (by omega), ite_eq_right (fun e => by omega),
          ite_eq_right (fun e => by omega), ite_eq_left ⟨rfl, rfl⟩]
      have e1 : clit (mvA k.klauses ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r)
          ws[p].ref.toNat 1 = repl.toNat := by
        rw [hclit _ _ hw.cl (by omega), ite_eq_right (fun e => by omega),
          ite_eq_left ⟨rfl, rfl⟩]
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [e0] at hval hproc ⊢
        obtain ⟨j', hj', ej'⟩ : ∃ j', j' < 2 ∧ clit k.klauses ws[p].ref.toNat j' =
            (otherLit k nl ws[p]).toNat := by
          rcases otherLit_spec hw with ⟨_, e⟩ | ⟨_, e⟩
          · exact ⟨1, by omega, e.symm⟩
          · exact ⟨0, by omega, e.symm⟩
        obtain ⟨i, hi, hi1, hi2⟩ := a6 _ hw.cl trivial (by omega) j' hj'
          (by rw [ej']; exact hval) (by rw [ej']; exact hproc) id
        rw [ej'] at hi2
        obtain ⟨i', hi', ei'⟩ := (hK.lits _ hw.cl _).mpr ⟨i, hi, rfl⟩
        refine ⟨i', by rw [← hcs _ hw.cl]; exact hi', ?_, ?_⟩
        · show k.values[_]! = 1
          rw [ei']; exact hi1
        · show k.levels[_]! ≤ _
          rw [ei']; exact hi2
      · rw [e1] at hval
        rw [hval] at hrv
        exact absurd hrv (by decide)
    · rw [hne d j hd' hdc (by omega)] at hval hproc ⊢
      obtain ⟨i, hi, hi1, hi2⟩ := a6 d hd' trivial h2 j hj hval hproc id
      exact ⟨i, hi, by rw [hne d i hd' hdc hi]; exact hi1,
        by rw [hne d i hd' hdc hi]; exact hi2⟩
  · intro i hi
    rw [gs_ne _ _ (show q ≠ i by omega)]
    obtain ⟨y, hy1, hy2⟩ := a7 i hi
    exact ⟨y, (hK.lits _ (hps.watch_lt hi).cl _).mpr hy1, hy2⟩

private theorem PTS.move {k0 k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : PTS k0 nl k ws p q) (hp : p < ws.size) (hb : ws[p].binary = false)
    (ho : ¬ k.values[(otherLit k nl ws[p]).toNat]! > 0) {r : Nat} {repl : UInt32} {v : Int8}
    (hf : k.findReplacement ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat INVALID (-1) =
      (r, repl, v)) (hv : v ≥ 0) :
    PTS k0 nl ((k.moveWatch ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r).watchKlause repl
      ws[p].ref) (ws.set! q ws[p]) (p + 1) (q + 1 - 1) := by
  obtain ⟨hpt, hs⟩ := h
  have hw := hpt.1.watch hp
  obtain ⟨h1, h2⟩ := hpt.1.move hp hb hf hv
  have hspec := findReplacement_spec k ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat
    INVALID (-1) (by decide)
  rw [hf] at hspec
  obtain ⟨hv0, hr2, hrs, hrep, hvv⟩ : 0 ≤ v ∧ 2 ≤ r ∧ r < (k.ksize ws[p].ref.toNat).toNat ∧
      repl = k.klit ws[p].ref.toNat r ∧ v = k.values[repl.toNat]! := by
    rcases hspec with h1 | ⟨h1, _⟩
    · exact h1
    · exact absurd h1 (Int8.not_lt.mpr hv)
  have h3 : 3 ≤ csize k.klauses ws[p].ref.toNat := by
    have := hw.two
    have : csize k.klauses ws[p].ref.toNat ≠ 2 := fun e => by
      have := hw.binary.mpr e; rw [hb] at this; exact absurd this (by decide)
    omega
  refine ⟨⟨h1, hpt.2.1.trans h2, fun hfl => ?_, ?_⟩, ?_⟩
  · have hfl' : k.outOfResources = false := by
      rw [moveWatch_watchKlause_eq] at hfl; exact hfl
    exact (hpt.2.2.1 hfl').move hpt.1.ks ws[p].ref hw.cl h3 hr2 hrs (fun j hj => by
      rcases otherLit_pos hw hj with e | e
      · rw [e, hpt.2.2.2]; decide
      · rw [e]; exact hpt.1.ks.vals.ne_one ho)
  · rw [moveWatch_watchKlause_eq]; exact hpt.2.2.2
  · rw [moveWatch_watchKlause_eq, show q + 1 - 1 = q by omega]
    intro hfl
    exact semPL_move hpt.1 (hpt.2.2.1 hfl) (hs hfl) hp hr2 hrs (by rw [hrep]; rfl)
      (by rw [← hvv]; exact hv0) h3 _

private theorem PTS.bin {k0 k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : PTS k0 nl k ws p q) (hp : p < ws.size) (hm : ∀ v : Nat, k0.marks[v]! = false)
    (han : k0.analyzed = #[]) (hnl : nl.toNat < k0.lits) (hb : ws[p].binary = true)
    (hv : k.values[ws[p].blit.toNat]! = 0) :
    PTS k0 nl (k.assign ws[p].blit ws[p].ref) (ws.set! q ws[p]) (p + 1) (q + 1) := by
  have hw := h.1.1.watch hp
  obtain ⟨hc2, hbl⟩ := hw.bin_lits h.1.1.ks hb
  obtain ⟨i, hi, ei⟩ := hw.blit
  have hneg : ∀ j, j < csize k.klauses ws[p].ref.toNat →
      clit k.klauses ws[p].ref.toNat j ≠ ws[p].blit.toNat →
      k.values[clit k.klauses ws[p].ref.toNat j]! = -1 := fun j hj hne => by
    rcases hbl j (by omega) with e | e
    · rw [e]; exact h.1.2.2.2
    · exact absurd e hne
  refine h.assign hp hm han hnl (h.1.1.bin hp hv) (by rw [← ei]; exact hw.lit_lt h.1.1.ks hi) hv
    ⟨?_, ?_⟩ hw.blit
  · intro _; right; exact ⟨hw.cl, ⟨i, by omega, hi, ei⟩, hneg⟩
  · intro _; right; exact ⟨hw.cl, hw.two, hneg⟩

private theorem PTS.unit {k0 k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : PTS k0 nl k ws p q) (hp : p < ws.size) (hm : ∀ v : Nat, k0.marks[v]! = false)
    (han : k0.analyzed = #[]) (hnl : nl.toNat < k0.lits)
    (hv : k.values[(otherLit k nl ws[p]).toNat]! = 0)
    (hall : ∀ j, 2 ≤ j → j < (k.ksize ws[p].ref.toNat).toNat →
      k.values[(k.klit ws[p].ref.toNat j).toNat]! < 0) :
    PTS k0 nl (k.assign (otherLit k nl ws[p]) ws[p].ref) (ws.set! q ws[p]) (p + 1) (q + 1) := by
  have hw := h.1.1.watch hp
  have hl : (otherLit k nl ws[p]).toNat < k.lits := by
    rcases otherLit_spec hw with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;>
      exact hw.lit_lt h.1.1.ks (by have := hw.two; omega)
  have hneg : ∀ j, j < csize k.klauses ws[p].ref.toNat →
      clit k.klauses ws[p].ref.toNat j ≠ (otherLit k nl ws[p]).toNat →
      k.values[clit k.klauses ws[p].ref.toNat j]! = -1 := fun j hj hne => by
    by_cases hj2 : j < 2
    · rcases otherLit_pos hw hj2 with e | e
      · rw [e]; exact h.1.2.2.2
      · exact absurd e hne
    · exact h.1.1.ks.vals.neg_one (hall j (by omega) hj)
  have hpos : ∃ j, j < 2 ∧ j < csize k.klauses ws[p].ref.toNat ∧
      clit k.klauses ws[p].ref.toNat j = (otherLit k nl ws[p]).toNat := by
    have := hw.two
    rcases otherLit_spec hw with ⟨_, e⟩ | ⟨_, e⟩
    · exact ⟨1, by omega, by omega, e.symm⟩
    · exact ⟨0, by omega, by omega, e.symm⟩
  have hin : InCl k.klauses ws[p].ref.toNat (otherLit k nl ws[p]).toNat := by
    obtain ⟨j0, _, hj0, ej0⟩ := hpos; exact ⟨j0, hj0, ej0⟩
  refine h.assign hp hm han hnl (h.1.1.unit hp hv) hl hv ⟨?_, ?_⟩ hin
  · intro _; right; exact ⟨hw.cl, hpos, hneg⟩
  · intro _; right; exact ⟨hw.cl, hw.two, hneg⟩

/-- `propLoop_induct` with the true blocking literal of a kept watch. -/
private theorem propLoop_induct' (nl : UInt32)
    (Inv : Kitten → Array Katch → Nat → Nat → Prop)
    (hle : ∀ k ws p q, Inv k ws p q → p ≤ ws.size)
    (keep : ∀ k ws p q (hp : p < ws.size), Inv k ws p q → k.values[ws[p].blit.toNat]! > 0 →
      Inv k (ws.set! q ws[p]) (p + 1) (q + 1))
    (bin : ∀ k ws p q (hp : p < ws.size), Inv k ws p q → ws[p].binary = true →
      k.values[ws[p].blit.toNat]! = 0 →
      Inv (k.assign ws[p].blit ws[p].ref) (ws.set! q ws[p]) (p + 1) (q + 1))
    (blit : ∀ k ws p q (hp : p < ws.size), Inv k ws p q →
      k.values[(otherLit k nl ws[p]).toNat]! > 0 →
      Inv k ((ws.set! q ws[p]).set! (q + 1 - 1) { ws[p] with blit := otherLit k nl ws[p] })
        (p + 1) (q + 1))
    (move : ∀ k ws p q (hp : p < ws.size), Inv k ws p q → ws[p].binary = false →
      ¬ k.values[(otherLit k nl ws[p]).toNat]! > 0 → ∀ r repl v,
      k.findReplacement ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat INVALID (-1) =
        (r, repl, v) → v ≥ 0 →
      Inv ((k.moveWatch ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r).watchKlause repl ws[p].ref)
        (ws.set! q ws[p]) (p + 1) (q + 1 - 1))
    (unit : ∀ k ws p q (hp : p < ws.size), Inv k ws p q →
      k.values[(otherLit k nl ws[p]).toNat]! = 0 →
      (∀ j, 2 ≤ j → j < (k.ksize ws[p].ref.toNat).toNat →
        k.values[(k.klit ws[p].ref.toNat j).toNat]! < 0) →
      Inv (k.assign (otherLit k nl ws[p]) ws[p].ref) (ws.set! q ws[p]) (p + 1) (q + 1))
    (k : Kitten) (ws : Array Katch) (p q : Nat) (ticks : UInt64) (h : Inv k ws p q) :
    (propLoop k nl ws p q ticks).conflict = INVALID ∧
      Inv (propLoop k nl ws p q ticks).k (propLoop k nl ws p q ticks).ws
        (propLoop k nl ws p q ticks).p (propLoop k nl ws p q ticks).q ∧
      (propLoop k nl ws p q ticks).p = (propLoop k nl ws p q ticks).ws.size ∨
    ∃ (ws' : Array Katch) (p' q' : Nat) (hp : p' < ws'.size),
      Inv (propLoop k nl ws p q ticks).k ws' p' q' ∧
      (propLoop k nl ws p q ticks).ws = ws'.set! q' ws'[p'] ∧
      (propLoop k nl ws p q ticks).p = p' + 1 ∧ (propLoop k nl ws p q ticks).q = q' + 1 ∧
      (propLoop k nl ws p q ticks).conflict = ws'[p'].ref := by
  induction hn : ws.size - p generalizing k ws p q ticks with
  | zero =>
    have hp : ¬ p < ws.size := by omega
    have := hle k ws p q h
    left
    rw [propLoop, dite_eq_right hp]
    exact ⟨rfl, h, by dsimp only; omega⟩
  | succ n ih =>
    have hp : p < ws.size := by omega
    have hs : ∀ (ws' : Array Katch) x, (ws'.set! q x).size = ws'.size := fun _ _ => by simp
    rw [propLoop, dite_eq_left hp]
    dsimp only
    split
    · rename_i hb
      exact ih _ _ _ _ _ (keep k ws p q hp h hb) (by rw [hs]; omega)
    · split
      · rename_i hbin
        split
        · right
          exact ⟨ws, p, q, hp, h, rfl, rfl, rfl, rfl⟩
        · rename_i hb hneg
          exact ih _ _ _ _ _ (bin k ws p q hp h hbin (int8_eq_zero hb hneg)) (by rw [hs]; omega)
      · rename_i hbin
        have hbin' : ws[p].binary = false := by simpa using hbin
        split
        · rename_i ho
          exact ih _ _ _ _ _ (blit k ws p q hp h ho) (by simp only [Array.size_set!]; omega)
        · rename_i ho
          have hspec := findReplacement_spec k ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat
            INVALID (-1) (by decide)
          generalize hf : k.findReplacement ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat
            INVALID (-1) = fr at hspec
          obtain ⟨r, repl, v⟩ := fr
          dsimp only at hspec ⊢
          split
          · rename_i hv
            exact ih _ _ _ _ _ (move k ws p q hp h hbin' ho r repl v hf hv) (by rw [hs]; omega)
          · rename_i hv
            have hall : ∀ j, 2 ≤ j → j < (k.ksize ws[p].ref.toNat).toNat →
                k.values[(k.klit ws[p].ref.toNat j).toNat]! < 0 := by
              rcases hspec with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1 hv
              · exact h2
            split
            · right
              exact ⟨ws, p, q, hp, h, rfl, rfl, rfl, rfl⟩
            · rename_i hneg
              exact ih _ _ _ _ _ (unit k ws p q hp h (int8_eq_zero ho hneg) hall)
                (by rw [hs]; omega)

/-- The result of the watch loop: the invariant, the semantic part (except the kept watches),
  and without a conflict all watches processed and a true literal in the clause of every kept
  watch. -/
private def PLRes (k0 : Kitten) (nl : UInt32) (R : WRes) : Prop :=
  PT k0 nl R.k R.ws R.p R.q ∧
    (R.k.outOfResources = false → KSemU R.k ∧ OrigEq k0 R.k ∧ UnitsTrue R.k ∧ DecAssm R.k ∧
      AssumeOK R.k ∧ WI R.k) ∧
    (R.conflict = INVALID → R.p = R.ws.size ∧ (R.k.outOfResources = false →
      ∀ i, i < R.q → ∃ x, InCl R.k.klauses R.ws[i]!.ref.toNat x ∧ R.k.values[x]! = 1))

private theorem propLoop_sem (k0 : Kitten) (nl : UInt32) (hm : ∀ v : Nat, k0.marks[v]! = false)
    (han : k0.analyzed = #[]) (hnl : nl.toNat < k0.lits) (k : Kitten) (ws : Array Katch)
    (p q : Nat) (ticks : UInt64) (h : PTS k0 nl k ws p q) :
    PLRes k0 nl (k.propLoop nl ws p q ticks) := by
  have := propLoop_induct' nl (PTS k0 nl) (fun _ _ _ _ h => h.1.1.ps)
    (fun _ _ _ _ hp h hb => h.keep hp hb) (fun _ _ _ _ hp h hb hv => h.bin hp hm han hnl hb hv)
    (fun _ _ _ _ hp h ho => h.blitOther hp ho)
    (fun _ _ _ _ hp h hb ho _ _ _ hf hv => h.move hp hb ho hf hv)
    (fun _ _ _ _ hp h hv hall => h.unit hp hm han hnl hv hall) k ws p q ticks h
  rcases this with ⟨_, ⟨h1, h2⟩, hpe⟩ | ⟨ws', p', q', hp, ⟨h1, h2⟩, e1, e2, e3, e4⟩
  · refine ⟨h1, fun hf => ?_, fun _ => ⟨hpe, fun hf => (h2 hf).2.2.2.2.2.2⟩⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, _⟩ := h2 hf
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  · refine ⟨?_, fun hf => ?_, fun hc => ?_⟩
    · rw [e1, e2, e3]; exact ⟨h1.1.keep hp, h1.2.1, h1.2.2.1, h1.2.2.2⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, _⟩ := h2 hf
      exact ⟨a1, a2, a3, a4, a5, a6⟩
    · rw [e4] at hc; exact absurd hc (ref_ne_invalid h1.1.ks (h1.1.watch hp).cl)

/-! ### Propagating one literal -/

/-- `propagate_literal` of a true literal keeps the semantic facts; without a conflict every
  clause watched by the negation of the literal has a true literal. -/
private theorem propagateLiteral_sem {k : Kitten} (h : KS k) (hs : k.status = 0) (hkt : KT k)
    (hsem : KSemU k) (hwi : WI k) (hu : UnitsTrue k) (hdec : DecAssm k) (has : AssumeOK k)
    {lit : UInt32} (hl : lit.toNat < k.lits) (hv : k.values[lit.toNat]! = 1) :
    (k.propagateLiteral lit).2.outOfResources = false →
      KSemU (k.propagateLiteral lit).2 ∧ OrigEq k (k.propagateLiteral lit).2 ∧
      UnitsTrue (k.propagateLiteral lit).2 ∧ DecAssm (k.propagateLiteral lit).2 ∧
      AssumeOK (k.propagateLiteral lit).2 ∧ WI (k.propagateLiteral lit).2 ∧
      ((k.propagateLiteral lit).1 = INVALID → ∀ c, IsClK (k.propagateLiteral lit).2 c →
        2 ≤ csize (k.propagateLiteral lit).2.klauses c → ∀ j, j < 2 →
        clit (k.propagateLiteral lit).2.klauses c j = (lit ^^^ 1).toNat →
        ∃ i, i < csize (k.propagateLiteral lit).2.klauses c ∧
          (k.propagateLiteral lit).2.values[clit (k.propagateLiteral lit).2.klauses c i]! = 1) := by
  have hnl : (lit ^^^ 1).toNat < k.lits := by
    rw [toNat_xor_one]; exact xor_one_lt (by rw [h.lits_eq]; omega) hl
  have hnw : (lit ^^^ 1).toNat < k.watches.size := by
    rw [h.watches_size]; have := h.lits_le; omega
  have hnv : k.values[(lit ^^^ 1).toNat]! = -1 := by
    rw [toNat_xor_one, h.vals.neg, hv]
  unfold Kitten.propagateLiteral
  dsimp only
  intro hfl
  have hpt : PTS { k with watches := k.watches.set! (lit ^^^ 1).toNat #[] } (lit ^^^ 1)
      { k with watches := k.watches.set! (lit ^^^ 1).toNat #[] } k.watches[(lit ^^^ 1).toNat]! 0 0 :=
    ⟨⟨PS.init h hs hnw, PFrame.refl _, fun _ => hkt.setW _, hnv⟩,
      fun _ => ⟨hsem.setW _, fun _ => Iff.rfl, hu, hdec, has, hwi,
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
  obtain ⟨⟨hps, _, _, _⟩, h2, h3⟩ := propLoop_sem
    ({ k with watches := k.watches.set! (lit ^^^ 1).toNat #[] } : Kitten) _ h.marks h.analyzed hnl
    _ _ 0 0
    (UInt64.ofNat ((8 * k.watches[(lit ^^^ 1).toNat]!.size) >>> 7) + 1) hpt
  generalize ({ k with watches := k.watches.set! (lit ^^^ 1).toNat #[] } : Kitten).propLoop
    (lit ^^^ 1) k.watches[(lit ^^^ 1).toNat]! 0 0
    (UInt64.ofNat ((8 * k.watches[(lit ^^^ 1).toNat]!.size) >>> 7) + 1) = r at hps h2 h3 hfl ⊢
  have hfl' : r.k.outOfResources = false := hfl
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2 hfl'
  refine ⟨{ a1 with core := fun hs => { a1.core hs with } }, a2, a3, a4, a5, a6,
    fun hc c hc' h2c j hj ej => ?_⟩
  obtain ⟨hpe, hkept⟩ := h3 hc
  have hw : ∃ w ∈ vwl r.k (lit ^^^ 1).toNat (r.ws.toList.take r.q ++ r.ws.toList.drop r.p)
      (clit r.k.klauses c j), w.ref.toNat = c := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (hps.ks.watch.complete c hc' h2c).1
    · exact (hps.ks.watch.complete c hc' h2c).2
  rw [show clit r.k.klauses c j = (lit ^^^ 1).toNat from ej] at hw
  obtain ⟨w, hm, hr⟩ := hw
  unfold vwl at hm
  rw [ite_eq_left rfl, hpe, List.drop_eq_nil_of_le (by simp), List.append_nil,
    List.mem_iff_getElem] at hm
  obtain ⟨i, hi, ei⟩ := hm
  simp only [List.length_take, Array.length_toList] at hi
  have hiq : i < r.q := by omega
  have hiw : i < r.ws.size := by omega
  obtain ⟨x, hx1, hx2⟩ := hkept hfl' i hiq
  have e : r.ws[i]! = w := by
    rw [← ei, getElem!_pos r.ws i hiw]; simp
  rw [e, hr] at hx1
  obtain ⟨i', hi', ei'⟩ := hx1
  exact ⟨i', hi', by rw [ei']; exact hx2⟩

/-- Advancing the propagated position past `trail[propagated]` keeps the watch invariant if the
  clauses watched by the negation of that literal (unless it is an exception) have a true literal
  at a level not above its own. -/
private theorem WI.advance {k : Kitten} (hwi : WI k) {P : UInt32}
    (hP : P.toNat = k.propagated.toNat + 1) {E : Nat → Prop}
    (hnl : ¬ E (k.trail[k.propagated.toNat]!.toNat ^^^ 1) → ∀ c, IsClK k c →
      2 ≤ csize k.klauses c → ∀ j, j < 2 →
      clit k.klauses c j = k.trail[k.propagated.toNat]!.toNat ^^^ 1 →
      ∃ i, i < csize k.klauses c ∧ k.values[clit k.klauses c i]! = 1 ∧
        k.levels[clit k.klauses c i / 2]! ≤ k.levels[clit k.klauses c j / 2]!) :
    WIx { k with propagated := P } E := by
  intro c hc _ h2 j hj hval hproc hE
  by_cases e : clit k.klauses c j = k.trail[k.propagated.toNat]!.toNat ^^^ 1
  · exact hnl (by rw [← e]; exact hE) c hc h2 j hj e
  · refine hwi c hc trivial h2 j hj hval (fun i hi1 hi2 => ?_) id
    by_cases hi : i = k.propagated.toNat
    · subst hi
      intro e'
      apply e
      rw [e', xor_one_xor]
    · exact hproc i (by show P.toNat ≤ i; omega) hi2

/-- One step of `propagate` keeps the semantic facts and the watch invariant, except for the
  literals on the current level after a conflict. -/
private theorem prop_step_sem {s : Kitten × UInt32 × UInt32} (hc : propCont s = true)
    (h : KS s.1) (hs : s.1.status = 0) (hkt : KT s.1) (hsem : KSemU s.1) (hwi : WI s.1)
    (hu : UnitsTrue s.1) (hdec : DecAssm s.1) (has : AssumeOK s.1) :
    (propBody s hc).1.outOfResources = false →
      KT (propBody s hc).1 ∧ KSemU (propBody s hc).1 ∧ OrigEq s.1 (propBody s hc).1 ∧
      UnitsTrue (propBody s hc).1 ∧ DecAssm (propBody s hc).1 ∧ AssumeOK (propBody s hc).1 ∧
      ((propBody s hc).2.1 = INVALID → WI (propBody s hc).1) ∧
      ((propBody s hc).2.1 ≠ INVALID → WIx (propBody s hc).1
        (fun y => (propBody s hc).1.levels[y / 2]! = (propBody s hc).1.level)) := by
  obtain ⟨k0, c0, n0⟩ := s
  simp only [propCont, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  dsimp only at h hs hkt hsem hwi hu hdec has ⊢
  have hl := h.trail_lt k0.propagated.toNat hc.2
  have hv0 := hkt.trail_true _ hc.2
  have hpt := KT.propagateLiteral h hs (fun _ => hkt) hl (fun _ => hv0)
  obtain ⟨hks', hpf, _⟩ := h.propagateLiteral hs hl
  have hsm := propagateLiteral_sem h hs hkt hsem hwi hu hdec has hl hv0
  have hpow := h.trail_lt_pow
  unfold Kitten.propBody
  dsimp only
  generalize k0.propagateLiteral k0.trail[k0.propagated.toNat]! = r at hpt hpf hks' hsm
  obtain ⟨c, k'⟩ := r
  dsimp only at hpt hpf hks' hsm ⊢
  intro hfl
  have hfl' : k'.outOfResources = false := hfl
  obtain ⟨hk1, _⟩ := hpt hfl'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hsm hfl'
  have hp' : (k'.propagated + 1).toNat = k'.propagated.toNat + 1 := by
    rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; rw [hpf.propagated]; omega
  have htr : k'.trail[k'.propagated.toNat]! = k0.trail[k0.propagated.toNat]! := by
    rw [hpf.propagated]; exact hpf.trail_pre _ hc.2
  have hlev : k'.levels[(k0.trail[k0.propagated.toNat]!.toNat ^^^ 1) / 2]! = k'.level := by
    rw [xor_one_div, hpf.level]
    have hne : k0.values[2 * (k0.trail[k0.propagated.toNat]!.toNat / 2)]! ≠ 0 := by
      rcases same_var (x := 2 * (k0.trail[k0.propagated.toNat]!.toNat / 2))
        (y := k0.trail[k0.propagated.toNat]!.toNat) (by omega) with e' | e'
      · rw [e', hv0]; decide
      · rw [e', h.vals.neg, hv0]; decide
    rw [hpf.levels_mono _ hne]
    exact hkt.pending _ (Nat.le_refl _) hc.2
  refine ⟨hk1.setP _ (by rw [hp']; omega), { b1 with core := fun hs => { b1.core hs with } },
    b2, b3, b4, b5, fun hcI => ?_, fun _ => ?_⟩
  · refine WI.advance b6 hp' (E := fun _ => False) (fun _ d hd h2 j hj ej => ?_)
    rw [htr] at ej
    obtain ⟨i, hi, hi1⟩ := b7 hcI d hd h2 j hj (by rw [ej, toNat_xor_one])
    refine ⟨i, hi, hi1, ?_⟩
    rw [ej, hlev]
    exact KT.lit_level_le hks' hk1 (by rw [hi1]; decide)
  · refine WI.advance b6 hp' (fun hE => absurd ?_ hE)
    show k'.levels[(k'.trail[k'.propagated.toNat]!.toNat ^^^ 1) / 2]! = k'.level
    rw [htr]; exact hlev

/-! ### Propagation -/

/-- `propagate` keeps the semantic invariant, the original clauses, the true units, the decisions
  on assumptions and the true assumptions (while the arena is not full). Without a conflict it
  keeps the watch invariant, with a conflict the watch invariant except for the literals on the
  current level. -/
theorem propagate_sem {k : Kitten} (h : KS k) (hs : k.status = 0) (hkt : KT k)
    (hsem : KSemU k) (hp : Acc (WhileR propCont propBody) (k, INVALID, 0))
    (hwi : WI k) (hu : UnitsTrue k) (hdec : DecAssm k) (has : AssumeOK k) :
    (k.propagate hp).2.outOfResources = false →
      KSemU (k.propagate hp).2 ∧ OrigEq k (k.propagate hp).2 ∧
      UnitsTrue (k.propagate hp).2 ∧ DecAssm (k.propagate hp).2 ∧ AssumeOK (k.propagate hp).2 ∧
      ((k.propagate hp).1 = INVALID → WI (k.propagate hp).2) ∧
      ((k.propagate hp).1 ≠ INVALID →
        WIx (k.propagate hp).2 (fun y => (k.propagate hp).2.levels[y / 2]! = (k.propagate hp).2.level)) := by
  have := kwhile_inv propCont propBody
    (fun s => KS s.1 ∧ s.1.status = 0 ∧
      (s.1.outOfResources = false → KT s.1 ∧ KSemU s.1 ∧ OrigEq k s.1 ∧ UnitsTrue s.1 ∧
        DecAssm s.1 ∧ AssumeOK s.1 ∧ (s.2.1 = INVALID → WI s.1) ∧
        (s.2.1 ≠ INVALID → WIx s.1 (fun y => s.1.levels[y / 2]! = s.1.level))))
    (fun s hc hi => by
      obtain ⟨h1, h2, _, _, _⟩ := KS.prop_step hc hi.1 hi.2.1
      refine ⟨h1, h2.status.trans hi.2.1, fun hfl => ?_⟩
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, _⟩ := hi.2.2 (flag_of_frame h2 hfl)
      have hcI : s.2.1 = INVALID := by
        have := hc; simp only [propCont, Bool.and_eq_true, beq_iff_eq] at this; exact this.1
      obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ :=
        prop_step_sem hc hi.1 hi.2.1 c1 c2 (c7 hcI) c4 c5 c6 hfl
      exact ⟨d1, d2, c3.trans d3, d4, d5, d6, d7, d8⟩)
    (k, INVALID, 0) hp ⟨h, hs, fun _ => ⟨hkt, hsem, OrigEq.refl k, hu, hdec, has, fun _ => hwi,
      fun e => absurd rfl e⟩⟩
  unfold Kitten.propagate
  generalize kwhile propCont propBody (k, INVALID, 0) hp = s at this
  obtain ⟨k', c, n⟩ := s
  obtain ⟨⟨_, _, h3⟩, _⟩ := this
  dsimp only at h3 ⊢
  intro hf
  obtain ⟨_, e2, e3, e4, e5, e6, e7, e8⟩ := h3 hf
  exact ⟨{ e2 with core := fun hs => { e2.core hs with } }, e3, e4, e5, e6, e7, e8⟩

/-! ### The unit loop -/

/-- A true unit stays true when the arena is the same and assigned values and levels stay. -/
private theorem UnitTrue.frame {k k' : Kitten} {u : UInt32} (h : UnitTrue k u)
    (hv : ValsP k.values k.lits) (hf : QFrame k k') (hA : k'.klauses = k.klauses) :
    UnitTrue k' u := by
  obtain ⟨h1, h2⟩ := h
  unfold UnitTrue
  rw [hA]
  refine ⟨by rw [hf.mono _ (by rw [h1]; decide)]; exact h1, ?_⟩
  have hne : k.values[2 * (clit k.klauses u.toNat 0 / 2)]! ≠ 0 := by
    rcases same_var (x := 2 * (clit k.klauses u.toNat 0 / 2)) (y := clit k.klauses u.toNat 0)
      (by omega) with e | e
    · rw [e, h1]; decide
    · rw [e, hv.neg, h1]; decide
  rw [hf.levels_mono _ hne]
  exact h2

/-- `assign` puts its variable on the current level. -/
private theorem assign_level_self {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl)
    {x r : UInt32} (hres : k.resolved = #[]) (hkl : k.klause = #[]) (hx : x.toNat < k.lits) :
    (k.assign x r).levels[x.toNat / 2]! = k.level := by
  obtain ⟨A, U, L, E, F, rr, e, _, _⟩ := assign_shape k x r hres hkl
  rw [e]
  show (k.levels.set! (x / 2).toNat k.level)[x.toNat / 2]! = k.level
  have := h.levels_size
  have := h.lits_le
  have := h.size_even
  rw [toNat_div_two, gs_self k.levels (x.toNat / 2) k.level (by omega)]

/-- At the root level, `assign` with a unit reason keeps the arena and the units. -/
private theorem assign_unit_same {k : Kitten} (h0 : k.level = 0) (hres : k.resolved = #[])
    (hkl : k.klause = #[]) {x r : UInt32} (hr : csize k.klauses r.toNat = 1) :
    (k.assign x r).units = k.units ∧ (k.assign x r).klauses = k.klauses := by
  rw [assign_eq0 k x r h0]
  rcases rootReason_cases (assign0 k x) x r hres hkl with ⟨_, e⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [e]; exact ⟨rfl, rfl⟩
  · exact absurd h1 (by show ¬ 1 < csize k.klauses r.toNat; omega)
  · exact absurd h1 (by show ¬ 1 < csize k.klauses r.toNat; omega)

/-- The unit loop at the root level keeps the semantic invariant, the original clauses and the
  watch invariant (while the arena is not full); if the units before `next` are true and no unit
  is falsified, all units are true at the end. -/
theorem unitsLoop_sem (k : Kitten) (next : Nat) (h : KS k) (hs : k.status = 0) (h0 : k.level = 0)
    (hkt : KT k) (hsem : KSemU k) (hwi : WI k)
    (hu : ∀ i, i < next → i < k.units.size → UnitTrue k k.units[i]!) :
    (k.unitsLoop next).1.outOfResources = false →
      KSemU (k.unitsLoop next).1 ∧ OrigEq k (k.unitsLoop next).1 ∧ WI (k.unitsLoop next).1 ∧
      ((k.unitsLoop next).2 = INVALID → UnitsTrue (k.unitsLoop next).1) := by
  induction k, next using Kitten.unitsLoop.induct with
  | case1 k next hn _ _ _ hv ih =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_left hv]
    refine ih h hs h0 hkt hsem hwi (fun i hi hi' => ?_)
    by_cases hin : i = next
    · rw [hin, getElem!_pos k.units next hn]
      have h1 : k.values[clit k.klauses k.units[next].toNat 0]! = 1 := h.vals.pos_one hv
      have := KT.lit_level_le h hkt (l := clit k.klauses k.units[next].toNat 0) (by rw [h1]; decide)
      rw [h0] at this
      exact ⟨h1, UInt32.le_zero_iff.mp this⟩
    · exact hu i (by omega) hi'
  | case2 k next hn _ _ _ hv hneg =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_right hv, ite_eq_left hneg]
    intro _
    have hu1 := h.units.mem k.units[next] (by simp)
    exact ⟨hsem, OrigEq.refl k, hwi, fun e => absurd e (ref_ne_invalid h.toKSb hu1.1)⟩
  | case3 k next hn _ _ _ hv hneg ih =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_right hv, ite_eq_right hneg]
    have hu1 := h.units.mem k.units[next] (by simp)
    have hl : (k.klit k.units[next].toNat 0).toNat < k.lits :=
      h.arena.lit_lt _ hu1.1 0 (by rw [hu1.2]; omega)
    have hv0 := int8_eq_zero hv hneg
    obtain ⟨h1, h2⟩ := h.assign hs hl hv0
      (fun _ => Or.inr (Or.inl (by show csize k.klauses k.units[next].toNat ≤ 1; omega)))
    intro hf
    have hf1 := flag_of_frame (KS.unitsLoop _ (next + 1) h1 (h2.status.trans hs)).2.1.toQFrame hf
    have hg : GoodReason k (k.klit k.units[next].toNat 0) k.units[next] :=
      ⟨fun h' => absurd h0 h', fun _ => Or.inl ⟨hu1.1, hu1.2, Array.getElem_mem _, rfl⟩⟩
    have hkt1 := hkt.assign h.toKSb h.resolved h.klause hl hv0 hg hf1
    obtain ⟨b1, _, _, b4, b5, _, _, _⟩ := assign_sem h hs hkt hsem hl hv0 hg hf1
    obtain ⟨hU, hA⟩ := assign_unit_same (x := k.klit k.units[next].toNat 0) h0 h.resolved
      h.klause hu1.2
    have hu' : ∀ i, i < next + 1 →
        i < (k.assign (k.klit k.units[next].toNat 0) k.units[next]).units.size →
        UnitTrue (k.assign (k.klit k.units[next].toNat 0) k.units[next])
          (k.assign (k.klit k.units[next].toNat 0) k.units[next]).units[i]! := by
      intro i hi hi'
      rw [hU] at hi' ⊢
      by_cases hin : i = next
      · rw [hin, getElem!_pos k.units next hn]
        unfold UnitTrue
        rw [hA]
        exact ⟨assign_val_self h.toKSb h.resolved h.klause hl,
          (assign_level_self h.toKSb h.resolved h.klause hl).trans h0⟩
      · exact (hu i (by omega) hi').frame h.vals h2.toQFrame hA
    obtain ⟨i1, i2, i3, i4⟩ := ih h1 (h2.status.trans hs) (h2.level.trans h0) hkt1 b1
      (b5 _ _ hwi) hu' hf
    exact ⟨i1, b4.trans i2, i3, i4⟩
  | case4 k next hn =>
    rw [Kitten.unitsLoop, dite_eq_right hn]
    intro _
    refine ⟨hsem, OrigEq.refl k, hwi, fun _ u hu' => ?_⟩
    dsimp only at hu' ⊢
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hu'
    have := hu i (by omega) hi
    rwa [getElem!_pos k.units i hi] at this

end Kitten
end LeanKissat
