import LeanKissat.Proofs.TrailSem
import LeanKissat.Proofs.ArenaSeg

/-!
# The uniform lucky assignment

`kissat_lucky` first tries to assign all variables to the same polarity `pos` (`true` after
`no_all_negative_clauses`, `false` after `no_all_positive_clauses`) and asserts that propagation
finds no conflict. With `β` the assignment that agrees with the root level and is `pos`
elsewhere, every database clause and every root literal of the start state `s0` is satisfied
(`luckyModel_sat`), so `β` is a model of `Φ0 = LModels s0`, and `SearchInv Φ0` holds at the
start. Along the loop every decision is of polarity `pos` on a variable unassigned in `s0`
(`DecT`), so every assigned literal is true under `β` (`false_model`, from `ana_sem`) and no
clause is falsified (`not_all_false`, `no_conflict`).
-/

namespace LeanKissat
namespace Solver

/-! ### False literals under a model of the trail -/

/-- Every false literal is false under an assignment that satisfies the database, the root
  units, the binary reasons and the decisions. -/
theorem false_model {Φ : (Nat → Bool) → Prop} {t : Solver} (hs : SInv Φ t) {β : Nat → Bool} (hβ : Φ β)
    (hdec : ∀ l, t.IsTrue l → 0 < t.lvl l → t.binOf l = false → t.reasonOf l = DECISION_REASON →
      litVal β l = true) :
    ∀ y, t.IsFalse y → litVal β y = false := by
  have hc := hs.core
  have hnt : ∀ y, t.IsFalse y → t.IsTrue (NOT y) := fun y hy =>
    (hc.valCons (NOT y)).1.mpr (by rw [NOT_NOT]; exact hy)
  have hroot : ∀ y, t.IsFalse y → t.lvl y = 0 → litVal β y = false := by
    intro y hy h0
    obtain ⟨x, hx, hv⟩ := hs.roots (NOT y) (hnt y hy) (by rw [hc.lvlVar]; exact h0) β hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; rw [litVal_NOT] at hv; simpa using hv
  generalize hA : (t.trailL.filter (fun l => Decidable.decide (0 < t.lvl l))).map NOT = A
  have hmemA : ∀ y, t.IsFalse y → 0 < t.lvl y → y ∈ A := by
    intro y hy hy0
    have hl : 0 < t.lvl (NOT y) := by rw [hc.lvlVar]; exact hy0
    rcases hc.trueOnTrail (NOT y) (hnt y hy) with hm | h0
    · rw [← hA]
      exact List.mem_map.mpr ⟨NOT y, List.mem_filter.mpr ⟨hm, by simpa using hl⟩, NOT_NOT y⟩
    · omega
  have hAf : ∀ x ∈ A, t.IsFalse x ∧ 0 < t.lvl x := by
    intro x hx
    rw [← hA] at hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hm, hp⟩ := List.mem_filter.mp hl
    exact ⟨(hc.valCons l).1.mp (hc.trailTrue l hm), by rw [hc.lvlVar]; simpa using hp⟩
  have hR : ∀ x ∈ A, t.ReasonAt (NOT x) := fun x hx =>
    hs.reasons (NOT x) (hnt x (hAf x hx).1) (by rw [hc.lvlVar]; exact (hAf x hx).2)
  have hcl : AnaClosed t A := by
    intro x hx
    refine ⟨fun hb => ?_, fun hb hnd y hy hne => ?_⟩
    · rcases hR x hx with ⟨hb', _⟩ | ⟨_, hante, hr0, _⟩ | ⟨hb', _⟩
      · rw [hb] at hb'; simp at hb'
      · exact ⟨_, hmemA _ hante.1 hr0, rfl⟩
      · rw [hb] at hb'; simp at hb'
    · rcases hR x hx with ⟨_, hr⟩ | ⟨hb', _⟩ | ⟨_, _, _, hall, _⟩
      · exact absurd hr hnd
      · rw [hb] at hb'; simp at hb'
      · have hante := hall y hy hne
        by_cases h0 : t.lvl y = 0
        · exact Or.inl h0
        · exact Or.inr ⟨y, hmemA y hante.1 (Nat.pos_of_ne_zero h0), rfl⟩
  have key := ana_sem hs hAf hcl (litVal β) (litVal_NOT β)
    (fun x hx hb hr => by
      have := hdec (NOT x) (hnt x (hAf x hx).1) (by rw [hc.lvlVar]; exact (hAf x hx).2) hb hr
      rw [litVal_NOT] at this; simpa using this)
    (fun x hx hb => by
      obtain ⟨z, hz, hv⟩ := hs.binImp (NOT x) (hnt x (hAf x hx).1) (by rw [hc.lvlVar]; exact (hAf x hx).2) hb β hβ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl hv
      · exact Or.inr hv)
    (fun x hx hb hnd => by
      rcases hR x hx with ⟨_, hr⟩ | ⟨hb', _⟩ | ⟨_, hlive, _⟩
      · exact absurd hr hnd
      · rw [hb] at hb'; simp at hb'
      · exact hs.db _ (Or.inl ⟨_, hlive, rfl⟩) β hβ)
    hroot
  intro y hy
  by_cases h0 : t.lvl y = 0
  · exact hroot y hy h0
  · exact key y (hmemA y hy (Nat.pos_of_ne_zero h0))

/-- No database clause is falsified under the hypotheses of `false_model`. -/
theorem not_all_false {Φ : (Nat → Bool) → Prop} {t : Solver} (hs : SInv Φ t) {β : Nat → Bool} (hβ : Φ β)
    (hdec : ∀ l, t.IsTrue l → 0 < t.lvl l → t.binOf l = false → t.reasonOf l = DECISION_REASON →
      litVal β l = true) {c : List Lit} (hc : t.InDB c) : ¬ ∀ x ∈ c, t.IsFalse x := by
  intro hall
  obtain ⟨x, hx, hv⟩ := hs.db c hc β hβ
  rw [false_model hs hβ hdec x (hall x hx)] at hv; simp at hv

/-- The decisions are true under `β`. -/
def DecT (β : Nat → Bool) (t : Solver) : Prop :=
  ∀ L f l, 0 < L → L ≤ t.level.toNat → t.framesL[L - 1]? = some f → t.trailL[f]? = some l →
    litVal β l = true

theorem DecT.dec {β : Nat → Bool} {t : Solver} (hL : t.LevelOK) (h : DecT β t) :
    ∀ l, t.IsTrue l → 0 < t.lvl l → t.binOf l = false → t.reasonOf l = DECISION_REASON →
      litVal β l = true := by
  intro l ht hl hb hr
  obtain ⟨f, hf, hfl⟩ := hL.dec.1 l ht hl hb hr
  exact h _ f l hl (hL.trueLe l ht) hf hfl

/-- A conflict contradicts a model of the database whose decisions are true. -/
theorem no_conflict {Φ : (Nat → Bool) → Prop} {t : Solver} (hs : SInv Φ t) {β : Nat → Bool} (hβ : Φ β)
    (hD : DecT β t) {c : CRef} (h : ConflictOK t t c) : False := by
  have hdec := hD.dec hs.levelOK
  cases c with
  | binConflict =>
    obtain ⟨hb, h0, h1⟩ := h
    apply not_all_false hs hβ hdec (Or.inr ⟨_, _, hb, rfl⟩)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact h1
  | large r =>
    obtain ⟨hr, hall⟩ := h
    exact not_all_false hs hβ hdec (Or.inl ⟨r, hr, rfl⟩) hall

/-! ### The polarity checks -/

/-- `x` has the polarity of the uniform phase `pos` (positive for `pos = true`). -/
def PolOK (pos : Bool) (x : Lit) : Prop := (if pos then !NEGATED x else NEGATED x) = true

theorem largeHasOtherPolarity_spec (s : Solver) (neg : Bool) (r : Ref) (n : Nat) (i : Nat)
    (h : s.largeHasOtherPolarity neg r n i = true) :
    ∃ j, j < n ∧ PolOK neg (s.arena.lit r j) ∧ vFalse (s.value (s.arena.lit r j)) = false := by
  unfold largeHasOtherPolarity at h
  by_cases hi : i < n
  · rw [ite_eq_left hi] at h
    dsimp only at h
    generalize hw : (if neg then !NEGATED (s.arena.lit r i) else NEGATED (s.arena.lit r i)) = w at h
    by_cases hc : (w && !vFalse (s.value (s.arena.lit r i))) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨i, hi, by unfold PolOK; rw [hw]; exact hc.1, hc.2⟩
    · rw [ite_eq_right hc] at h
      exact largeHasOtherPolarity_spec s neg r n (i + 1) h
  · rw [ite_eq_right hi] at h; simp at h
termination_by n - i

theorem existsLargeL_spec (s : Solver) (neg : Bool) (last : Ref) :
    ∀ refs : List Ref, refs.Pairwise (fun x y => x.toNat < y.toNat) →
      s.existsLargeAllPolarityL neg last refs = false →
      ∀ r ∈ refs, (last = INVALID_REF ∨ r ≤ last) → s.arena.redundant r = false →
        s.arena.garbage r = false → s.largeHasOtherPolarity neg r (s.arena.size r).toNat 0 = true := by
  intro refs
  induction refs with
  | nil => intro _ _ r hr; simp at hr
  | cons c cs ih =>
    intro hsort h r hr hl hred hg
    have hcs := List.pairwise_cons.mp hsort
    unfold existsLargeAllPolarityL at h
    split at h
    · next hb =>
      exfalso
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hb
      rcases hl with hl | hl
      · exact hb.1 hl
      · have h1 : last.toNat < c.toNat := UInt32.lt_iff_toNat_lt.mp hb.2
        have h2 : r.toNat ≤ last.toNat := UInt32.le_iff_toNat_le.mp hl
        rcases List.mem_cons.mp hr with rfl | hr'
        · omega
        · have := hcs.1 r hr'; omega
    split at h
    · next hb hrg =>
      rcases List.mem_cons.mp hr with rfl | hr'
      · simp [hred, hg] at hrg
      · exact ih hcs.2 h r hr' hl hred hg
    split at h
    · simp at h
    · next hb hrg hho =>
      rcases List.mem_cons.mp hr with rfl | hr'
      · simpa using hho
      · exact ih hcs.2 h r hr' hl hred hg

theorem luckyBinScan_spec (s : Solver) (neg : Bool) (ws : WVec) (p : Nat)
    (h : s.luckyBinScan neg ws p = false) (hw : WordsOK (ws.data.toList.drop p)) (b : Lit)
    (hb : WEntry.bin b ∈ parseWatches (ws.data.toList.drop p)) :
    ¬ (NEGATED b = neg ∧ s.isActive (IDX b) = true) := by
  unfold luckyBinScan at h
  split at h
  · next hp =>
    have hlen : p < ws.data.toList.length := by rw [← wvec_size_toList]; exact hp
    have hd := List.drop_eq_getElem_cons hlen
    dsimp only at h
    rw [wvec_get!_toList ws p hlen] at h
    rw [hd] at hw hb
    have hlen2 : ¬ p + 1 < ws.data.toList.length → ws.data.toList.drop (p + 1) = [] :=
      fun hc => List.drop_eq_nil_of_le (by omega)
    have hd2 : ∀ h2 : p + 1 < ws.data.toList.length,
        ws.data.toList.drop (p + 1) = ws.data.toList[p + 1] :: ws.data.toList.drop (p + 2) :=
      fun h2 => List.drop_eq_getElem_cons h2
    generalize ws.data.toList[p] = w at h hw hb
    by_cases hbin : watchIsBinary w = true
    · rw [ite_eq_left hbin] at h
      have hw' : WordsOK (ws.data.toList.drop (p + 1)) := by
        unfold WordsOK at hw; rw [ite_eq_left hbin] at hw; exact hw
      have hb' : WEntry.bin b ∈ WEntry.bin (watchLit w) :: parseWatches (ws.data.toList.drop (p + 1)) := by
        unfold parseWatches at hb; rw [ite_eq_left hbin] at hb; exact hb
      by_cases hc : (NEGATED (watchLit w) == neg && s.isActive (IDX (watchLit w))) = true
      · rw [ite_eq_left hc] at h; simp at h
      · rw [ite_eq_right hc] at h
        rcases List.mem_cons.mp hb' with e | hb''
        · cases e
          intro ⟨h1, h2⟩; apply hc; simp [h1, h2]
        · exact luckyBinScan_spec s neg ws (p + 1) h hw' b hb''
    · rw [ite_eq_right hbin] at h
      have hlen3 : p + 1 < ws.data.toList.length := by
        apply Classical.byContradiction; intro hc
        rw [hlen2 hc] at hw; unfold WordsOK at hw; rw [ite_eq_right hbin] at hw; exact hw
      rw [hd2 hlen3] at hw hb
      generalize ws.data.toList[p + 1] = t at hw hb
      unfold WordsOK at hw; rw [ite_eq_right hbin] at hw
      unfold parseWatches at hb; rw [ite_eq_right hbin] at hb
      rcases List.mem_cons.mp hb with e | hb'
      · cases e
      · exact luckyBinScan_spec s neg ws (p + 2) h hw.2 b hb'
  · next hp =>
    have e : ws.data.toList.drop p = [] := List.drop_eq_nil_of_le (by rw [← wvec_size_toList]; omega)
    rw [e] at hb; simp [parseWatches] at hb
termination_by ws.size - p

theorem luckyBinAny_spec (s : Solver) (neg : Bool) (n : Nat) (i : Nat) (h : s.luckyBinAny neg n i = false)
    (v : Nat) (hi : i ≤ v) (hv : v < n) (ha : s.isActive (UInt32.ofNat v) = true) :
    s.luckyBinScan neg (s.watchesOf (if neg then NOT (LIT (UInt32.ofNat v)) else LIT (UInt32.ofNat v))) 0 = false := by
  unfold luckyBinAny at h
  by_cases hin : i < n
  · rw [ite_eq_left hin] at h
    dsimp only at h
    generalize hW : s.luckyBinScan neg (s.watchesOf (if neg then NOT (LIT (UInt32.ofNat i)) else LIT (UInt32.ofNat i))) 0
      = W at h
    by_cases hc : (s.isActive (UInt32.ofNat i) && W) = true
    · rw [ite_eq_left hc] at h; simp at h
    · rw [ite_eq_right hc] at h
      by_cases e : v = i
      · subst e
        rw [ha] at hc; simp at hc; rw [hW, hc]
      · exact luckyBinAny_spec s neg n (i + 1) h v (by omega) hv ha
  · omega
termination_by n - i

/-! ### The uniform assignment satisfies the start state -/

/-- The models of the database and of the root literals of `s0`. -/
def LModels (s0 : Solver) : (Nat → Bool) → Prop := fun β =>
  (∀ c, s0.InDB c → ∃ x ∈ c, litVal β x = true) ∧ (∀ l, s0.IsTrue l → litVal β l = true)

/-- The uniform lucky assignment: the values of `s0` on its assigned variables, `pos` elsewhere. -/
def luckyModel (s0 : Solver) (pos : Bool) (v : Nat) : Bool :=
  if s0.asg.values.get! (LIT (UInt32.ofNat v)).toNat = VAL_TRUE then true
  else if s0.asg.values.get! (LIT (UInt32.ofNat v)).toNat = VAL_FALSE then false else pos

theorem luckyModel_true {s0 : Solver} (hc : s0.Core) (pos : Bool) {l : Lit} (h : s0.IsTrue l) :
    litVal (luckyModel s0 pos) l = true := by
  unfold litVal luckyModel
  rw [UInt32.ofNat_toNat]
  have hneg : (l &&& 1 != 0) = NEGATED l := rfl
  rw [hneg]
  rcases lit_cases l with ⟨hn, he⟩ | ⟨hn, he⟩
  · rw [← he, hn]
    have h' : s0.asg.values.get! l.toNat = VAL_TRUE := h
    simp [h']
  · have he' : LIT (IDX l) = NOT l := by rw [he, NOT_NOT, ← he]
    rw [he', hn]
    have h' : s0.asg.values.get! (NOT l).toNat = VAL_FALSE := (hc.valCons l).1.mp h
    simp [h', VAL_FALSE, VAL_TRUE]

theorem luckyModel_false {s0 : Solver} (hc : s0.Core) (pos : Bool) {l : Lit} (h : s0.IsFalse l) :
    litVal (luckyModel s0 pos) l = false := by
  have := luckyModel_true hc pos (l := NOT l) ((hc.valCons (NOT l)).1.mpr (by rw [NOT_NOT]; exact h))
  rw [litVal_NOT] at this; simpa using this

theorem luckyModel_unassigned {s0 : Solver} (hc : s0.Core) (pos : Bool) {l : Lit} (ht : ¬ s0.IsTrue l)
    (hf : ¬ s0.IsFalse l) : litVal (luckyModel s0 pos) l = (pos ^^ NEGATED l) := by
  unfold litVal luckyModel
  rw [UInt32.ofNat_toNat]
  have hneg : (l &&& 1 != 0) = NEGATED l := rfl
  rw [hneg]
  rcases lit_cases l with ⟨hn, he⟩ | ⟨hn, he⟩
  · rw [← he, hn]
    have h1 : ¬ s0.asg.values.get! l.toNat = VAL_TRUE := ht
    have h2 : ¬ s0.asg.values.get! l.toNat = VAL_FALSE := hf
    simp [h1, h2]
  · have he' : LIT (IDX l) = NOT l := by rw [he, NOT_NOT, ← he]
    rw [he', hn]
    have h1 : ¬ s0.asg.values.get! (NOT l).toNat = VAL_TRUE := fun e =>
      hf (by have := (hc.valCons (NOT l)).1.mp e; rw [NOT_NOT] at this; exact this)
    have h2 : ¬ s0.asg.values.get! (NOT l).toNat = VAL_FALSE := fun e => ht ((hc.valCons l).1.mpr e)
    simp [h1, h2]

theorem luckyModel_pol {s0 : Solver} (hc : s0.Core) {pos : Bool} {l : Lit} (hp : PolOK pos l)
    (hf : ¬ s0.IsFalse l) : litVal (luckyModel s0 pos) l = true := by
  by_cases h1 : s0.IsTrue l
  · exact luckyModel_true hc pos h1
  · rw [luckyModel_unassigned hc pos h1 hf]
    unfold PolOK at hp
    cases pos <;> simp_all

/-- `no_all_negative_clauses` (`pos`) or `no_all_positive_clauses`: the uniform assignment satisfies
  the root literals and the database (without redundant large clauses) of a propagated root state. -/
theorem luckyModel_sat {Φ : (Nat → Bool) → Prop} {s0 : Solver} (h : SearchInv Φ s0) (h0 : s0.level = 0)
    (hp : s0.propagate = s0.trailL.length) (hnr : ∀ r, s0.LiveRef r → s0.arena.redundant r = false)
    {pos : Bool} (hL : s0.existsLargeAllPolarity pos = false) (hB : s0.luckyBinAny pos s0.vars.toNat 0 = false) :
    LModels s0 (luckyModel s0 pos) := by
  have hc := h.inv.core
  have hLv := h.inv.levelOK
  refine ⟨fun c hcdb => ?_, fun l hl => luckyModel_true hc pos hl⟩
  rcases hcdb with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
  · -- a large clause: a literal of polarity `pos` that is not false
    have hred := hnr r hr
    have hlast : s0.lastIrredundant = INVALID_REF ∨ r ≤ s0.lastIrredundant := by
      rcases h.x.li r hr hred with ⟨-, hle⟩ | ⟨hi, -⟩
      · exact Or.inr hle
      · exact Or.inl hi
    have hsort : (s0.arena.clauseRefsFrom 0).toList.Pairwise (fun x y => x.toNat < y.toNat) := by
      rw [Arena.clauseRefsFrom_eq0 h.inv.layout, List.toList_toArray]
      exact Arena.LayoutTo.sorted (Arena.layoutFrom_iff.mp h.inv.layout.chain)
    have hmem : r ∈ (s0.arena.clauseRefsFrom 0).toList := by
      rw [Arena.clauseRefsFrom_eq0 h.inv.layout, List.toList_toArray]; exact hr.1
    have := existsLargeL_spec s0 pos _ _ hsort hL r hmem hlast hred hr.2
    obtain ⟨j, hj, hpol, hnf⟩ := largeHasOtherPolarity_spec s0 pos r _ 0 this
    refine ⟨s0.arena.lit r j, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, luckyModel_pol hc hpol ?_⟩
    intro hf; unfold IsFalse at hf; unfold value at hnf; rw [hf] at hnf; simp [vFalse, VAL_FALSE] at hnf
  · -- a binary clause
    obtain ⟨hba, hva, hvb, -⟩ := h.inv.ws.bin a b hab
    have hnb : ∀ x, ¬ (s0.IsTrue x ∧ s0.IsFalse x) := fun x => (hc.valCons x).2
    -- a false literal of a binary clause at the propagated root forces the other one true
    have hforce : ∀ x y, s0.BinWatched x y → s0.IsFalse y → s0.IsTrue x := by
      intro x y hxy hy
      have hny : s0.IsTrue (NOT y) := by
        have := (hc.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hy
      have hly : s0.lvl y = 0 := by
        have := hLv.trueLe _ hny; rw [hc.lvlVar, h0] at this; simpa using this
      have hpf : ∃ k, s0.PropFalseAt s0.propagate y k := by
        by_cases hm : NOT y ∈ s0.trailL
        · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hm
          have hql : q < s0.trailL.length := (List.getElem?_eq_some_iff.mp hq).1
          exact ⟨_, hy, Or.inl ⟨q, hq, by rw [hp]; exact hql, rfl⟩⟩
        · exact ⟨0, hy, Or.inr ⟨hm, hly, rfl⟩⟩
      obtain ⟨k, hk⟩ := hpf
      obtain ⟨t, ht, htt, -⟩ := (h.invS [x, y] (Or.inr ⟨x, y, hxy, rfl⟩)).2 x y rfl k hk hly
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact htt
      · exact absurd ⟨htt, hy⟩ (hnb _)
    by_cases ha : s0.IsTrue a
    · exact ⟨a, by simp, luckyModel_true hc pos ha⟩
    by_cases hb : s0.IsTrue b
    · exact ⟨b, by simp, luckyModel_true hc pos hb⟩
    by_cases hfa : s0.IsFalse a
    · exact absurd (hforce b a hba hfa) hb
    by_cases hfb : s0.IsFalse b
    · exact absurd (hforce a b hab hfb) ha
    by_cases hpa : PolOK pos a
    · exact ⟨a, by simp, luckyModel_pol hc hpa hfa⟩
    by_cases hpb : PolOK pos b
    · exact ⟨b, by simp, luckyModel_pol hc hpb hfb⟩
    -- both literals unassigned and of the other polarity: an all-negative binary clause
    exfalso
    have hact : ∀ x, x = a ∨ x = b → s0.ValidLit x → ¬ s0.IsTrue x → ¬ s0.IsFalse x →
        s0.isActive (IDX x) = true := by
      intro x hx hv ht hf
      have hn := h.act.db [a, b] (Or.inr ⟨a, b, hab, rfl⟩) x (by rcases hx with rfl | rfl <;> simp) hv
      have hasg := asgF_of_unassigned hc ⟨ht, hf⟩
      unfold nvF at hn; rw [hasg] at hn
      simpa [isActive, varFlags, actF] using hn
    have hneg : ∀ x, ¬ PolOK pos x → NEGATED x = pos := by
      intro x hx; unfold PolOK at hx; cases pos <;> simp_all
    have haA := hact a (Or.inl rfl) hva ha hfa
    have hbA := hact b (Or.inr rfl) hvb hb hfb
    have hia : (IDX a).toNat < s0.vars.toNat := hva
    have hscan := luckyBinAny_spec s0 pos _ 0 hB (IDX a).toNat (Nat.zero_le _) hia
      (by rw [UInt32.ofNat_toNat]; exact haA)
    rw [UInt32.ofNat_toNat] at hscan
    have hwl : (if pos then NOT (LIT (IDX a)) else LIT (IDX a)) = a := by
      rcases lit_cases a with ⟨hn, he⟩ | ⟨hn, he⟩
      · rw [hneg a hpa] at hn; subst hn; simp only [Bool.false_eq_true, ite_false]; exact he.symm
      · rw [hneg a hpa] at hn; subst hn; simp only [ite_true]; exact he.symm
    rw [hwl] at hscan
    have hw := h.inv.ws.words a
    exact luckyBinScan_spec s0 pos _ 0 hscan (by simpa using hw) b (by simpa [BinWatched, entries] using hab)
      ⟨hneg b hpb, hbA⟩

/-- At a consistent root state the search invariant holds for the models of the state. -/
theorem SearchInv.lmodels {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (h0 : s.level = 0)
    (hi : s.inconsistent = false) : SearchInv (LModels s) s :=
  { h with
    inv := { h.inv with
      roots := fun l hl _ β hβ => ⟨l, by simp, hβ.2 l hl⟩
      db := fun c hc β hβ => hβ.1 c hc
      binImp := fun l hl hl0 => by have := h.inv.levelOK.trueLe l hl; rw [h0] at this; simp at this; omega }
    incons := fun e => by rw [hi] at e; simp at e }

end Solver
end LeanKissat
