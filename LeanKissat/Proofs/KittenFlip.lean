import LeanKissat.Proofs.KittenDecide

/-!
# Kitten proofs: `kitten_flip_literal` keeps the invariant

The watch loop of `flip_literal` (kitten.c) is the watch loop of `propagate_literal` without
assignments: a watch is kept, or moved to a true replacement literal, or the loop stops. The
invariant is stated for the virtual watch lists (`vwl`) as for propagation.
-/

namespace LeanKissat
namespace Kitten

/-! ### The search for a true replacement -/

private theorem findTrue_spec (k : Kitten) (c : Nat) (i n : Nat) (repl : UInt32) (v : Int8)
    (hv : ¬ v > 0) :
    let r := k.findTrue c i n repl v
    r.2.2 > 0 → i ≤ r.1 ∧ r.1 < n ∧ r.2.1 = k.klit c r.1 := by
  induction hn : n - i generalizing i repl v with
  | zero =>
    rw [findTrue, ite_eq_right (by omega)]
    dsimp only
    intro h; exact absurd h hv
  | succ m ih =>
    rw [findTrue, ite_eq_left (by omega)]
    dsimp only
    split
    · intro _; exact ⟨Nat.le_refl _, by omega, rfl⟩
    · rename_i hlt
      intro h
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) _ _ hlt (by omega) h
      exact ⟨by omega, h2, h3⟩

/-! ### Moving a watch keeps the invariant between API calls -/

private theorem KW.flipMove {k : Kitten} {wl : Nat → List Katch} (h : KW k) (hk : KSb k wl)
    {c : Nat} {other repl nl : UInt32} {r : Nat} (ref : UInt32) (hc : IsClK k c)
    (h3 : 3 ≤ csize k.klauses c) (hr : 2 ≤ r) (hrs : r < csize k.klauses c) :
    KW ((k.moveWatch c other repl nl r).watchKlause repl ref) := by
  rw [moveWatch_watchKlause_eq]
  have hp := hk.arena.parse
  obtain ⟨hst, hcs⟩ := mvA_starts (other := other) (replacement := repl) (notLit := nl)
    hp hc hr hrs
  have hcl : ∀ d, IsCl k.antecedents (mvA k.klauses c other repl nl r) d ↔ IsClK k d :=
    fun d => by unfold IsCl IsClK IsCl; rw [hst]
  have hclit : ∀ d i, IsClK k d → d ≠ c → i < csize k.klauses d →
      clit (mvA k.klauses c other repl nl r) d i = clit k.klauses d i := fun d i hd hdc hi => by
    rw [mvA_clit hp hc hr hrs hd hi]; simp [hdc]
  refine { h with assigned := ?_, ant := ?_ }
  · intro v hv ha
    rcases h.assigned v hv ha with h1 | ⟨h1, r1, r2, r3, r4, r5⟩
    · exact Or.inl h1
    · right
      have hne : k.reasons[v]!.toNat ≠ c := fun e => by rw [e] at r3; omega
      have e0 := hclit _ 0 r2 hne (by omega)
      refine ⟨h1, ?_⟩
      unfold RootOK IsClK
      dsimp only
      rw [hcs _ r2, e0]
      exact ⟨r1, (hcl _).mpr r2, r3, r4, r5⟩
  · exact AntOK.move hp h.ant hc hr hrs

/-! ### The watch loop of `flip_literal` -/

/-- The invariant of the watch loop of `flip_literal`. -/
private structure FS (k : Kitten) (nl : UInt32) (ws : Array Katch) (p q : Nat) : Prop where
  ks : KSb k (vwl k nl.toNat (ws.toList.take q ++ ws.toList.drop p))
  qp : q ≤ p
  ps : p ≤ ws.size
  empty : wlOf k nl.toNat = []
  kw : KW k

private theorem FS.watch {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : FS k nl ws p q) (hp : p < ws.size) : WatchOK k.antecedents k.klauses nl.toNat ws[p] :=
  h.ks.watch.ok nl.toNat ws[p] (by unfold vwl; rw [ite_eq_left rfl]; exact mem_vlist ws hp)

private theorem FS.keep {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : FS k nl ws p q) (hp : p < ws.size) : FS k nl (ws.set! q ws[p]) (p + 1) (q + 1) := by
  refine ⟨?_, by have := h.qp; omega, by simp; omega, h.empty, h.kw⟩
  rw [vlist_keep ws h.qp hp]; exact h.ks

private theorem FS.move {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : FS k nl ws p q) (hp : p < ws.size) {r : Nat} {repl : UInt32} {v : Int8}
    (hf : k.findTrue ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat INVALID (-1) =
      (r, repl, v)) (hv : v > 0) :
    FS ((k.moveWatch ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r).watchKlause repl ws[p].ref)
      nl (ws.set! q ws[p]) (p + 1) (q + 1 - 1) := by
  have hw := h.watch hp
  have hspec := findTrue_spec k ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat
    INVALID (-1) (by decide)
  rw [hf] at hspec
  obtain ⟨hr2, hrs, hrep⟩ := hspec hv
  dsimp only at hr2 hrs hrep
  have hrs' : r < csize k.klauses ws[p].ref.toNat := hrs
  have h3 : 3 ≤ csize k.klauses ws[p].ref.toNat := by omega
  have hks : KSb k (vwl k nl.toNat (ws.toList.take q ++ ws[p] :: ws.toList.drop (p + 1))) := by
    rw [← toList_drop_cons ws hp]; exact h.ks
  obtain ⟨hk', hwl⟩ := hks.move (other := otherLit k nl ws[p]) (replacement := repl) hw.cl h3 hr2
    hrs' (by rw [hrep]; rfl) (otherLit_spec hw)
  refine ⟨?_, by have := h.qp; omega, by simp; omega, ?_, ?_⟩
  · rw [show q + 1 - 1 = q by omega, vlist_drop ws _ h.qp hp]; exact hk'
  · rw [hwl]; exact h.empty
  · exact h.kw.flipMove h.ks ws[p].ref hw.cl h3 hr2 hrs'

/-- What holds at the end of the watch loop of `flip_literal` started from a state that differs
  from `k0` only in the arena and the watches. -/
private def FPost (k0 : Kitten) (nl : UInt32) (r : WRes) : Prop :=
  FS r.k nl r.ws r.p r.q ∧ ∃ A W, r.k = { k0 with klauses := A, watches := W }

private theorem flipLoop_spec (k0 : Kitten) (nl : UInt32) (n : Nat) :
    ∀ (k : Kitten) (ws : Array Katch) (p q : Nat) (ticks : UInt64), ws.size - p = n →
      FS k nl ws p q → (∃ A W, k = { k0 with klauses := A, watches := W }) →
      FPost k0 nl (flipLoop k nl ws p q ticks) := by
  induction n with
  | zero =>
    intro k ws p q ticks hn h hfr
    have hp : ¬ p < ws.size := by omega
    rw [flipLoop, dite_eq_right hp]
    exact ⟨h, hfr⟩
  | succ n ih =>
    intro k ws p q ticks hn h hfr
    have hp : p < ws.size := by omega
    have hs : (ws.set! q ws[p]).size - (p + 1) = n := by simp only [Array.size_set!]; omega
    rw [flipLoop, dite_eq_left hp]
    dsimp only
    split
    · exact ih _ _ _ _ _ hs (h.keep hp) hfr
    · split
      · exact ih _ _ _ _ _ hs (h.keep hp) hfr
      · generalize hf : k.findTrue ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat
          INVALID (-1) = fr
        obtain ⟨r, repl, v⟩ := fr
        dsimp only
        split
        · rename_i hv
          refine ih _ _ _ _ _ hs (h.move hp hf hv) ?_
          obtain ⟨A, W, rfl⟩ := hfr
          rw [moveWatch_watchKlause_eq]
          exact ⟨_, _, rfl⟩
        · exact ⟨h.keep hp, hfr⟩

/-! ### Flipping the values of a variable -/

private theorem flip_get (V : Array Int8) {a : Nat} (x : Nat) (ha : a < V.size)
    (ha1 : a ^^^ 1 < V.size) :
    ((V.set! a (-1)).set! (a ^^^ 1) 1)[x]! = if x = a ^^^ 1 then 1 else if x = a then -1 else V[x]! := by
  have hne := xor_one_ne a
  rw [gs _ _ x, gs V a x]
  simp only [Array.size_set!]
  by_cases e1 : x = a ^^^ 1
  · subst e1; simp [ha1]
  · by_cases e2 : x = a
    · subst e2; simp [ha, hne, hne.symm]
    · simp [Ne.symm e1, Ne.symm e2, e1, e2]

private theorem ValsP.congr {V V' : Array Int8} {lits : Nat} (h : ValsP V lits)
    (e : ∀ x : Nat, V'[x]! = V[x]!) : ValsP V' lits :=
  ⟨fun (x : Nat) => by rw [e]; exact h.vals x, fun (x : Nat) => by rw [e, e]; exact h.neg x,
    fun (x : Nat) hx => by rw [e]; exact h.inactive x hx⟩

private theorem countU_congr0 (V V' : Array Int8) (n : Nat)
    (h : ∀ v, v < n → (V'[2 * v]! = 0 ↔ V[2 * v]! = 0)) : countU V' n = countU V n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [countU]
    rw [ih (fun v hv => h v (by omega))]
    by_cases e : V[2 * m]! = 0
    · rw [ite_eq_left e, ite_eq_left ((h m (by omega)).mpr e)]
    · rw [ite_eq_right e, ite_eq_right (fun e' => e ((h m (by omega)).mp e'))]

private theorem countU_zero (V : Array Int8) :
    ∀ n, countU V n = 0 → ∀ v, v < n → V[2 * v]! ≠ 0
  | 0 => fun _ v hv => absurd hv (Nat.not_lt_zero v)
  | n + 1 => fun h v hv => by
    simp only [countU] at h
    by_cases e : v = n
    · subst e; intro e0; rw [ite_eq_left e0] at h; omega
    · exact countU_zero V n (by omega) v (by omega)

private theorem QOK.nz {k k' : Kitten} (h : QOK k) (hl : k'.lits = k.lits)
    (hf : k'.qfirst = k.qfirst) (hla : k'.qlast = k.qlast) (hn : k'.lnext = k.lnext)
    (hp : k'.lprev = k.lprev) (hs : k'.lstamp = k.lstamp) (hq : k'.qstamp = k.qstamp)
    (hse : k'.qsearch = k.qsearch) (hv : ∀ y : Nat, k.values[y]! ≠ 0 → k'.values[y]! ≠ 0) :
    QOK k' := by
  obtain ⟨Q, h1, h2⟩ := h
  refine ⟨Q, ?_, ?_⟩
  · rw [hl, hf, hla, hn, hp]; exact h1
  · rw [hs, hq, hse]
    refine ⟨h2.inc, h2.lt, fun hQ => ?_⟩
    obtain ⟨e1, e2⟩ := h2.search hQ
    exact ⟨e1, fun x hx hlt => hv _ (e2 x hx hlt)⟩

/-- Facts about the flipped values of a literal `l` with value 1. -/
private theorem flip_facts {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) {l : UInt32}
    (hl : l.toNat < k.lits) (h1 : k.values[l.toNat]! = 1) :
    (∀ x : Nat, ((k.values.set! l.toNat (-1)).set! (l ^^^ 1).toNat 1)[x]! =
      if x = l.toNat ^^^ 1 then 1 else if x = l.toNat then -1 else k.values[x]!) ∧
    (∀ x : Nat, ((k.values.set! l.toNat (-1)).set! (l ^^^ 1).toNat 1)[x]! = 0 ↔ k.values[x]! = 0) ∧
    ValsP ((k.values.set! l.toNat (-1)).set! (l ^^^ 1).toNat 1) k.lits ∧
    zeros ((k.values.set! l.toNat (-1)).set! (l ^^^ 1).toNat 1) = zeros k.values := by
  have hs := h.values_size
  have hle := h.lits_le
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  have ha : l.toNat < k.values.size := by omega
  have ha1 : l.toNat ^^^ 1 < k.values.size := xor_one_lt (by rw [hs]; exact h.size_even) ha
  have hv1 : k.values[l.toNat ^^^ 1]! = -1 := by rw [h.vals.neg, h1]
  have hne := xor_one_ne l.toNat
  rw [toNat_xor_one]
  have hg := fun x : Nat => flip_get k.values (a := l.toNat) x ha ha1
  refine ⟨hg, fun x => ?_, ?_, ?_⟩
  · rw [hg]
    by_cases e1 : x = l.toNat ^^^ 1
    · subst e1; rw [ite_eq_left rfl, hv1]; decide
    · rw [ite_eq_right e1]
      by_cases e2 : x = l.toNat
      · subst e2; rw [ite_eq_left rfl, h1]; decide
      · rw [ite_eq_right e2]
  · have hA := h.vals.assign (a := l.toNat ^^^ 1) (by rw [hs]; exact h.size_even)
      (xor_one_lt hev hl) (by omega) hev
    refine hA.congr (fun x => ?_)
    rw [hg, assign_vals_get _ x ha1 (by rw [xor_one_xor]; exact ha), xor_one_xor]
  · have e1 := zeros_set k.values l.toNat (-1) ha
    have e2 := zeros_set (k.values.set! l.toNat (-1)) (l.toNat ^^^ 1) 1 (by simp; omega)
    rw [gs_ne _ _ hne.symm, hv1] at e2
    rw [h1] at e1
    rw [ite_eq_right (by decide), ite_eq_right (by decide)] at e1 e2
    omega

private theorem KS.flipVals {k : Kitten} (h : KS k) {l : UInt32} (hl : l.toNat < k.lits)
    (h1 : k.values[l.toNat]! = 1) :
    KS { k with values := (k.values.set! l.toNat (-1)).set! (l ^^^ 1).toNat 1 } := by
  obtain ⟨_, _, hV, hz⟩ := flip_facts h.toKSb hl h1
  exact { h with
    values_size := by show (_ : Array Int8).size = _; simp only [Array.size_set!]; exact h.values_size
    vals := hV
    trail_bound := by
      show 2 * k.trail.size + zeros ((k.values.set! l.toNat (-1)).set! (l ^^^ 1).toNat 1) ≤ k.size
      rw [hz]; exact h.trail_bound }

private theorem KW.flipVals {k : Kitten} (h : KW k) (hks : KS k) {l : UInt32}
    (hl : l.toNat < k.lits) (h1 : k.values[l.toNat]! = 1) (hlev : k.levels[l.toNat / 2]! ≠ 0) :
    KW { k with values := (k.values.set! l.toNat (-1)).set! (l ^^^ 1).toNat 1 } := by
  obtain ⟨hg, hz, _, _⟩ := flip_facts hks.toKSb hl h1
  have hnz : ∀ x : Nat, k.values[x]! ≠ 0 →
      ((k.values.set! l.toNat (-1)).set! (l ^^^ 1).toNat 1)[x]! ≠ 0 :=
    fun x hx e => hx ((hz x).mp e)
  refine ⟨?_, h.trail_nodup, ?_, ?_, ?_, h.ant⟩
  · intro i hi
    obtain ⟨a1, a2⟩ := h.trail_lit i hi
    exact ⟨a1, hnz _ a2⟩
  · intro v hv ha
    have ha' : k.values[2 * v]! ≠ 0 := fun e => ha ((hz _).mpr e)
    rcases h.assigned v hv ha' with h2 | ⟨h2, r1, r2, r3, r4, r5⟩
    · exact Or.inl h2
    · right
      refine ⟨h2, r1, r2, r3, r4, ?_⟩
      show ((k.values.set! l.toNat (-1)).set! (l ^^^ 1).toNat 1)[_]! = 1
      have hvl : v ≠ l.toNat / 2 := fun e => hlev (by rw [← e]; exact h2)
      rw [hg]
      rw [ite_eq_right (fun e => hvl (by rw [← r4, e, xor_one_div])),
        ite_eq_right (fun e => hvl (by rw [← r4, e]))]
      exact r5
  · show k.unassigned.toNat = countU ((k.values.set! l.toNat (-1)).set! (l ^^^ 1).toNat 1) (k.lits / 2)
    rw [countU_congr0 _ _ _ (fun v _ => hz (2 * v))]
    exact h.counter
  · exact QOK.nz h.qok rfl rfl rfl rfl rfl rfl rfl rfl hnz

/-! ### `flip_literal` -/

/-- The watch loop of `flip_literal` starts with the watches of `nl` detached. -/
private theorem FS.init {k : Kitten} (h : KS k) (hkw : KW k) {nl : UInt32}
    (hnw : nl.toNat < k.watches.size) :
    FS { k with watches := k.watches.set! nl.toNat #[] } nl k.watches[nl.toNat]! 0 0 := by
  refine ⟨?_, Nat.le_refl _, Nat.zero_le _, ?_, { hkw with }⟩
  · have e : vwl { k with watches := k.watches.set! nl.toNat #[] } nl.toNat
        ((k.watches[nl.toNat]!).toList.take 0 ++ (k.watches[nl.toNat]!).toList.drop 0) =
        wlOf k := by
      funext l
      unfold vwl
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      by_cases e : l = nl.toNat
      · subst e; rw [ite_eq_left rfl]; rfl
      · rw [ite_eq_right e]; unfold wlOf; dsimp only; rw [gs_ne _ _ (Ne.symm e)]
    rw [e]
    exact h.toKSb.setWatches _ (by simp)
  · unfold wlOf; dsimp only; rw [gs_self _ _ _ hnw]

/-- The literal of the variable of `lit` that is true. -/
private theorem flip_lit {k : Kitten} (h : KS k) {lit : UInt32} (hl : lit.toNat < k.lits)
    (hv : k.values[lit.toNat]! ≠ 0) :
    (if k.values[lit.toNat]! < 0 then lit ^^^ 1 else lit).toNat < k.lits ∧
      k.values[(if k.values[lit.toNat]! < 0 then lit ^^^ 1 else lit).toNat]! = 1 ∧
      (if k.values[lit.toNat]! < 0 then lit ^^^ 1 else lit).toNat / 2 = lit.toNat / 2 := by
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  have hvals := h.vals.vals lit.toNat
  by_cases hn : k.values[lit.toNat]! < 0
  · rw [ite_eq_left hn, toNat_xor_one]
    refine ⟨xor_one_lt hev hl, ?_, xor_one_div _⟩
    rw [h.vals.neg]
    rcases hvals with e | e | e
    · exact absurd e hv
    · rw [e] at hn; exact absurd hn (by decide)
    · rw [e]; decide
  · rw [ite_eq_right hn]
    refine ⟨hl, ?_, rfl⟩
    rcases hvals with e | e | e
    · exact absurd e hv
    · exact e
    · rw [e] at hn; exact absurd (by decide) hn

private theorem flipLiteral_spec {k : Kitten} (h : KS k) (hkw : KW k) {lit : UInt32}
    (hl : lit.toNat < k.lits) (hv : k.values[lit.toNat]! ≠ 0) :
    KS (k.flipLiteral lit).2 ∧ KW (k.flipLiteral lit).2 ∧
      (k.flipLiteral lit).2.status = k.status ∧ (k.flipLiteral lit).2.unassigned = k.unassigned ∧
      (k.flipLiteral lit).2.outOfResources = k.outOfResources ∧
      (k.flipLiteral lit).2.failing = k.failing := by
  unfold Kitten.flipLiteral
  by_cases h0 : (k.levels[(lit / 2).toNat]! == 0) = true
  · rw [ite_eq_left h0]
    exact ⟨h, hkw, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right h0]
  have hd : (lit / 2).toNat = lit.toNat / 2 := by simp
  obtain ⟨hl', hv1, hdiv⟩ := flip_lit h hl hv
  dsimp only
  generalize (if k.values[lit.toNat]! < 0 then lit ^^^ 1 else lit) = l at hl' hv1 hdiv ⊢
  have hlev : k.levels[l.toNat / 2]! ≠ 0 := by rw [hdiv, ← hd]; simpa using h0
  have hle := h.lits_le
  have hnw : l.toNat < k.watches.size := by rw [h.watches_size]; omega
  generalize hws : k.watches[l.toNat]! = ws
  generalize hk0 : ({ k with watches := k.watches.set! l.toNat #[] } : Kitten) = k0
  have hfs : FS k0 l ws 0 0 := by rw [← hk0, ← hws]; exact FS.init h hkw hnw
  generalize UInt64.ofNat ((8 * ws.size) >>> 7) + 1 = ticks
  have hpost := flipLoop_spec k l ws.size k0 ws 0 0 ticks (Nat.sub_zero _) hfs
    ⟨_, _, hk0.symm⟩
  generalize flipLoop k0 l ws 0 0 ticks = r at hpost
  obtain ⟨h1, A, W, hr⟩ := hpost
  obtain ⟨_, e2⟩ := copyTail_spec r.ws r.p r.q h1.qp h1.ps
  have hnw' : l.toNat < r.k.watches.size := by
    rw [h1.ks.watches_size, hr]; show l.toNat < k.size; omega
  have hwl := wlOf_set r.k l.toNat ((copyTail r.ws r.p r.q).shrink (r.q + (r.ws.size - r.p))) hnw'
  have ht' : ((copyTail r.ws r.p r.q).shrink (r.q + (r.ws.size - r.p))).toList =
      r.ws.toList.take r.q ++ r.ws.toList.drop r.p := by simp only [Array.toList_shrink]; exact e2
  rw [ht'] at hwl
  generalize (copyTail r.ws r.p r.q).shrink (r.q + (r.ws.size - r.p)) = W' at hwl ⊢
  have hk1 : KS { r.k with watches := r.k.watches.set! l.toNat W' } := by
    have hk : KSb { r.k with watches := r.k.watches.set! l.toNat W' }
        (wlOf { r.k with watches := r.k.watches.set! l.toNat W' }) := by
      rw [hwl]; exact h1.ks.setWatches _ (by simp)
    exact { hk with
      marks := fun v => by show r.k.marks[v]! = false; rw [hr]; exact h.marks v
      analyzed := by show r.k.analyzed = #[]; rw [hr]; exact h.analyzed
      resolved := by show r.k.resolved = #[]; rw [hr]; exact h.resolved
      klause := by show r.k.klause = #[]; rw [hr]; exact h.klause }
  have hk2 : KS { r.k with
      watches := r.k.watches.set! l.toNat W'
      kissat := { r.k.kissat with kitten_ticks := r.k.kissat.kitten_ticks + r.ticks } } :=
    { hk1 with }
  have hw2 : KW { r.k with
      watches := r.k.watches.set! l.toNat W'
      kissat := { r.k.kissat with kitten_ticks := r.k.kissat.kitten_ticks + r.ticks } } :=
    { h1.kw with }
  have es : r.k.status = k.status := by rw [hr]
  have eu : r.k.unassigned = k.unassigned := by rw [hr]
  have eo : r.k.outOfResources = k.outOfResources := by rw [hr]
  have ef : r.k.failing = k.failing := by rw [hr]
  by_cases hc : (r.conflict == 1) = true
  · rw [ite_eq_left hc]
    have hl2 : l.toNat < r.k.lits := by rw [hr]; exact hl'
    have hv2 : r.k.values[l.toNat]! = 1 := by rw [hr]; exact hv1
    have hlev2 : r.k.levels[l.toNat / 2]! ≠ 0 := by rw [hr]; exact hlev
    exact ⟨KS.flipVals hk2 hl2 hv2, KW.flipVals hw2 hk2 hl2 hv2 hlev2, es, eu, eo, ef⟩
  · rw [ite_eq_right hc]
    exact ⟨hk2, hw2, es, eu, eo, ef⟩

/-! ### `kitten_flip_literal` -/

/-- An imported literal is a literal of the kitten. -/
private theorem internalLit_lt {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl)
    {elit ilit : UInt32} (he : k.internalLit? elit = some ilit) : ilit.toNat < k.lits := by
  unfold Kitten.internalLit? at he
  dsimp only at he
  by_cases h1 : (elit / 2).toNat ≥ k.evars
  · rw [ite_eq_left h1] at he; exact absurd he (by simp)
  rw [ite_eq_right h1] at he
  by_cases h2 : (k.imports[(elit / 2).toNat]! == 0) = true
  · rw [ite_eq_left h2] at he; exact absurd he (by simp)
  rw [ite_eq_right h2] at he
  have hne : k.imports[(elit / 2).toNat]! ≠ 0 := by simpa using h2
  obtain ⟨a1, _⟩ := h.imports.imp _ (by omega) hne
  have hex := h.imports.exports_le
  have hev := h.imports.evars_lt
  rw [← Option.some.inj he, h.lits_eq]
  generalize k.imports[(elit / 2).toNat]! = I at hne a1 ⊢
  have hI0 : I.toNat ≠ 0 := fun e => hne (UInt32.toNat_inj.mp (by rw [e]; rfl))
  have hI : (I - 1).toNat = I.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp
  have h2m : (2 * (I - 1)).toNat = 2 * (I.toNat - 1) := by
    rw [toNat_two_mul (by omega), hI]
  rw [UInt32.toNat_add, h2m, toNat_and_one]
  omega

/-- With every variable assigned, every literal has a value. -/
private theorem vals_nz {k : Kitten} (h : KS k) (hw : KW k) (hu : k.unassigned = 0) {x : Nat}
    (hx : x < k.lits) : k.values[x]! ≠ 0 := by
  have hc := hw.counter
  rw [hu] at hc
  have hz := countU_zero k.values (k.lits / 2) hc.symm
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  rcases Nat.mod_two_eq_zero_or_one x with e | e
  · have := hz (x / 2) (by omega)
    rwa [show 2 * (x / 2) = x by omega] at this
  · have := hz (x / 2) (by omega)
    have e1 : x ^^^ 1 = 2 * (x / 2) := by rw [xor_one]; split <;> omega
    intro h0
    apply this
    rw [← e1, h.vals.neg, h0]; rfl

/-- `kitten_flip_literal` keeps the invariant and the status, the counter of unassigned
  variables and the exhaustion flag. -/
theorem kittenFlipLiteral_spec {k : Kitten} (h : KInv k) (elit : UInt32)
    (hs : k.status = 10) (hu : k.unassigned = 0) :
    KInv (k.kittenFlipLiteral elit hs).2 ∧ (k.kittenFlipLiteral elit hs).2.status = 10 ∧
      (k.kittenFlipLiteral elit hs).2.unassigned = 0 ∧
      (k.kittenFlipLiteral elit hs).2.outOfResources = false := by
  obtain ⟨hks, _, hkw⟩ := h
  have hf : k.outOfResources = false := hks.status_flag (by rw [hs]; decide)
  have hw := hkw hf
  have hs0 : ¬ k.status = 0 := by rw [hs]; decide
  unfold Kitten.kittenFlipLiteral
  split
  · exact ⟨⟨hks, fun h0 => absurd h0 hs0, fun _ => hw⟩, hs, hu, hf⟩
  · rename_i ilit he
    split
    · exact ⟨⟨hks, fun h0 => absurd h0 hs0, fun _ => hw⟩, hs, hu, hf⟩
    · have hl := internalLit_lt hks.toKSb he
      obtain ⟨a1, a2, a3, a4, a5, _⟩ := flipLiteral_spec hks hw hl (vals_nz hks hw hu hl)
      exact ⟨⟨a1, fun h0 => absurd (a3.symm.trans h0) hs0, fun _ => a2⟩, a3.trans hs,
        a4.trans hu, a5.trans hf⟩

/-- `kitten_flip_literal` keeps the API invariant. C requires the status 10; then every variable
  is assigned (`kitten_solve` only returns 10 with no unassigned variable), which is the extra
  hypothesis `hu`. -/
theorem KInv.kittenFlipLiteral {k : Kitten} (h : KInv k) (elit : UInt32) (hs : k.status = 10)
    (hu : k.unassigned = 0) : KInv (k.kittenFlipLiteral elit hs).2 :=
  (kittenFlipLiteral_spec h elit hs hu).1

end Kitten
end LeanKissat
