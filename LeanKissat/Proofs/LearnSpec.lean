import LeanKissat.Proofs.BacktrackConflict
import LeanKissat.Proofs.Allocate

/-!
# Learning the analyzed clause
-/

namespace LeanKissat
namespace Solver

/-- Updates of fields that no invariant mentions (marks, statistics, …). -/
structure Quiet (t s : Solver) : Prop where
  same : Same t s
  ana : anaSide t = anaSide s
  marks : t.marks = s.marks
  ll : t.lastLearned = s.lastLearned
  act : actF t.flags = actF s.flags
  units : t.units = s.units
  hq : t.queue = s.queue ∧ t.scores = s.scores ∧ t.stable = s.stable ∧ fxS t.flags = fxS s.flags

theorem Quiet.refl (s : Solver) : Quiet s s := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Quiet.trans {a b c : Solver} (h1 : Quiet a b) (h2 : Quiet b c) : Quiet a c :=
  ⟨⟨h1.same.asg.trans h2.same.asg, h1.same.arena.trans h2.same.arena, h1.same.watches.trans h2.same.watches,
    h1.same.delayed.trans h2.same.delayed, h1.same.vars.trans h2.same.vars, h1.same.level.trans h2.same.level,
    h1.same.frameTrail.trans h2.same.frameTrail, h1.same.propagate.trans h2.same.propagate,
    h1.same.options.trans h2.same.options, h1.same.frameDecision.trans h2.same.frameDecision, h1.same.frameUsed.trans h2.same.frameUsed,
    h1.same.levels.trans h2.same.levels⟩, h1.ana.trans h2.ana, h1.marks.trans h2.marks, h1.ll.trans h2.ll,
    h1.act.trans h2.act, h1.units.trans h2.units, h1.hq.1.trans h2.hq.1, h1.hq.2.1.trans h2.hq.2.1,
    h1.hq.2.2.1.trans h2.hq.2.2.1, h1.hq.2.2.2.trans h2.hq.2.2.2⟩

theorem Quiet.actKey {t s : Solver} (h : Quiet t s) : actKey t = actKey s :=
  actKey_eq h.act (by rw [h.same.asg]) (by rw [h.same.asg]) (by rw [h.same.asg]) h.same.vars h.hq.1 h.hq.2.1 h.hq.2.2.1
    h.same.inDB h.hq.2.2.2 (ukey_of_ana h.ana h.units)

theorem Quiet.xinv {t s : Solver} (h : Quiet t s) (hx : XInv s) : XInv t :=
  hx.congr h.same.arena h.same.watches (anaSide_li h.ana)

theorem NoTaut.perm {c d : List Lit} (h : NoTaut c) (hp : d.Perm c) : NoTaut d :=
  fun x hx hn => h x (hp.subset hx) (hp.subset hn)

theorem NoTaut.sub {c d : List Lit} (h : NoTaut c) (hs : ∀ x ∈ d, x ∈ c) : NoTaut d :=
  fun x hx hn => h x (hs x hx) (hs _ hn)

theorem NoTaut.pair {a b : Lit} (h : b ≠ NOT a) : NoTaut [a, b] := by
  intro x hx hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hn
  rcases hx with rfl | rfl <;> rcases hn with hn | hn
  · exact NOT_ne x hn
  · exact h hn.symm
  · exact h (by rw [← hn, NOT_NOT])
  · exact NOT_ne x hn

theorem XInv.inDB {s : Solver} (h : XInv s) : ∀ c, s.InDB c → NoTaut c := by
  rintro c (⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩)
  · exact h.taut r hr
  · exact NoTaut.pair (h.btaut a b hab)

/-- The database facts when the live large clauses are old ones and the new clauses are not
  tautological. -/
theorem XInv.of_new {s t : Solver} (hx : XInv s) (hk : LKey t = LKey s) (hL : LiveSub s t)
    (hsz : ∀ x ∈ s.refsL, x ∈ t.refsL) (hdb : ∀ c, t.InDB c → s.InDB c ∨ NoTaut c) : XInv t := by
  have hT : ∀ c, t.InDB c → NoTaut c := fun c hc => (hdb c hc).elim (hx.inDB c) id
  exact ⟨hx.li.mono (LKey.li hk) hL, hx.fr.mono (LKey.fr hk) hL hsz, fun r hr => hT _ (Or.inl ⟨r, hr, rfl⟩),
    fun a b hab e => hT _ (Or.inr ⟨a, b, hab, rfl⟩) a (by simp) (by rw [e]; simp)⟩

/-- The database facts from the arena bounds when the new clauses are old ones or not tautological. -/
theorem XInv.of_li {s t : Solver} (hx : XInv s) (hli : LIOK t) (hfr : FROK t)
    (hdb : ∀ c, t.InDB c → s.InDB c ∨ NoTaut c) : XInv t := by
  have hT : ∀ c, t.InDB c → NoTaut c := fun c hc => (hdb c hc).elim (hx.inDB c) id
  exact ⟨hli, hfr, fun r hr => hT _ (Or.inl ⟨r, hr, rfl⟩),
    fun a b hab e => hT _ (Or.inr ⟨a, b, hab, rfl⟩) a (by simp) (by rw [e]; simp)⟩

/-! ### Appending a large clause (`new_large_clause`: an irredundant clause becomes the last
irredundant one, a redundant one the first reducible one if there is none) -/

section Append
variable {s t : Solver} {res : Ref} {red : Bool}

theorem LIOK.append (hlive : ∀ x, t.LiveRef x ↔ s.LiveRef x ∨ x = res)
    (hred : ∀ x, s.LiveRef x → t.arena.redundant x = s.arena.redundant x) (hres : t.arena.redundant res = red)
    (hlt : ∀ x, s.LiveRef x → x < res) (hok : res ≠ INVALID_REF)
    (hli : t.lastIrredundant = if red then s.lastIrredundant else res) (h : LIOK s) : LIOK t := by
  intro r hr hrr
  rcases (hlive r).mp hr with hr' | rfl
  · have hrr' : s.arena.redundant r = false := by rw [← hred r hr']; exact hrr
    cases red
    · left; rw [hli]; simp only [Bool.false_eq_true, ite_false]
      exact ⟨hok, UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt32.lt_iff_toNat_lt.mp (hlt r hr')))⟩
    · rw [hli]; simp only [ite_true]
      rcases h r hr' hrr' with g | ⟨g1, g2⟩
      · exact Or.inl g
      · refine Or.inr ⟨g1, fun c hc hcr => ?_⟩
        rcases (hlive c).mp hc with hc' | rfl
        · exact g2 c hc' (by rw [← hred c hc']; exact hcr)
        · exact hlt r hr'
  · have e : red = false := by rw [← hres]; exact hrr
    subst e
    left; rw [hli]; simp only [Bool.false_eq_true, ite_false]; exact ⟨hok, UInt32.le_refl _⟩

theorem FROK.append (hlive : ∀ x, t.LiveRef x ↔ s.LiveRef x ∨ x = res)
    (hred : ∀ x, s.LiveRef x → t.arena.redundant x = s.arena.redundant x) (hres : t.arena.redundant res = red)
    (hok : res ≠ INVALID_REF) (hltR : ∀ x ∈ s.refsL, x < res) (hrefs : ∀ x ∈ s.refsL, x ∈ t.refsL)
    (hresR : res ∈ t.refsL)
    (hfr : t.firstReducible = if red = true ∧ s.firstReducible = INVALID_REF then res else s.firstReducible)
    (h : FROK s) : FROK t := by
  refine ⟨fun c hc hcr => ?_, ?_⟩
  · rcases (hlive c).mp hc with hc' | rfl
    · obtain ⟨g1, g2⟩ := h.le c hc' (by rw [← hred c hc']; exact hcr)
      rw [hfr, ite_eq_right (fun e => g1 e.2)]; exact ⟨g1, g2⟩
    · have e : red = true := by rw [← hres]; exact hcr
      subst e
      by_cases hf : s.firstReducible = INVALID_REF
      · rw [hfr, ite_eq_left ⟨rfl, hf⟩]; exact ⟨hok, UInt32.le_refl _⟩
      · rw [hfr, ite_eq_right (fun e => hf e.2)]
        refine ⟨hf, ?_⟩
        rcases h.bnd with g | g
        · exact absurd g hf
        · exact UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt32.lt_iff_toNat_lt.mp (hltR _ g)))
  · rw [hfr]
    split
    · exact Or.inr hresR
    · rcases h.bnd with g | g
      · exact Or.inl g
      · exact Or.inr (hrefs _ g)

theorem XInv.append (hx : XInv s) (hlive : ∀ x, t.LiveRef x ↔ s.LiveRef x ∨ x = res)
    (hred : ∀ x, s.LiveRef x → t.arena.redundant x = s.arena.redundant x) (hres : t.arena.redundant res = red)
    (hltR : ∀ x ∈ s.refsL, x < res) (hok : res ≠ INVALID_REF) (hrefs : ∀ x ∈ s.refsL, x ∈ t.refsL)
    (hres' : res ∈ t.refsL) (hli : t.lastIrredundant = if red then s.lastIrredundant else res)
    (hfr : t.firstReducible = if red = true ∧ s.firstReducible = INVALID_REF then res else s.firstReducible)
    (hcl : ∀ x, s.LiveRef x → t.clauseL x = s.clauseL x) (hnt : NoTaut (t.clauseL res))
    (hbw : ∀ a b, t.BinWatched a b → s.BinWatched a b) : XInv t := by
  refine ⟨hx.li.append hlive hred hres (fun x hx => hltR x hx.1) hok hli,
    hx.fr.append hlive hred hres hok hltR hrefs hres' hfr, fun x hx' => ?_,
    fun a b hab => hx.btaut a b (hbw a b hab)⟩
  rcases (hlive x).mp hx' with h | rfl
  · rw [hcl x h]; exact hx.taut x h
  · exact hnt

end Append

theorem Quiet.setLk {a b : Solver} (h : Quiet a b) (x y : Ref) :
    Quiet { a with lastIrredundant := x, firstReducible := y } { b with lastIrredundant := x, firstReducible := y } := by
  have e := h.ana
  simp only [anaSide, Prod.mk.injEq] at e
  refine ⟨⟨h.same.asg, h.same.arena, h.same.watches, h.same.delayed, h.same.vars, h.same.level, h.same.frameTrail,
    h.same.propagate, h.same.options, h.same.frameDecision, h.same.frameUsed, h.same.levels⟩, ?_, h.marks, h.ll, h.act, h.units, h.hq⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23,
    e24, -, -⟩ := e
  simp only [anaSide, Prod.mk.injEq]
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23,
    e24, trivial⟩

theorem Quiet.setLi {a b : Solver} (h : Quiet a b) (x : Ref) :
    Quiet { a with lastIrredundant := x } { b with lastIrredundant := x } := by
  have hf : a.firstReducible = b.firstReducible := LKey.fr (anaSide_li h.ana)
  have h2 := h.setLk x b.firstReducible
  have e : ({ a with lastIrredundant := x } : Solver) =
      { a with lastIrredundant := x, firstReducible := b.firstReducible } := by rw [← hf]
  rw [e]; exact h2

theorem Quiet.clause {t s : Solver} (h : Quiet t s) : t.clause = s.clause := by
  have := h.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.1

/-- `Quiet` up to the marks. -/
structure QuietM (t s : Solver) : Prop where
  same : Same t s
  ana : anaSide t = anaSide s
  ll : t.lastLearned = s.lastLearned
  msize : t.marks.size = s.marks.size
  act : actF t.flags = actF s.flags
  units : t.units = s.units
  hq : t.queue = s.queue ∧ t.scores = s.scores ∧ t.stable = s.stable ∧ fxS t.flags = fxS s.flags

theorem QuietM.refl (s : Solver) : QuietM s s := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem QuietM.trans {a b c : Solver} (h1 : QuietM a b) (h2 : QuietM b c) : QuietM a c :=
  ⟨⟨h1.same.asg.trans h2.same.asg, h1.same.arena.trans h2.same.arena, h1.same.watches.trans h2.same.watches,
    h1.same.delayed.trans h2.same.delayed, h1.same.vars.trans h2.same.vars, h1.same.level.trans h2.same.level,
    h1.same.frameTrail.trans h2.same.frameTrail, h1.same.propagate.trans h2.same.propagate,
    h1.same.options.trans h2.same.options, h1.same.frameDecision.trans h2.same.frameDecision, h1.same.frameUsed.trans h2.same.frameUsed,
    h1.same.levels.trans h2.same.levels⟩, h1.ana.trans h2.ana, h1.ll.trans h2.ll, h1.msize.trans h2.msize,
    h1.act.trans h2.act, h1.units.trans h2.units, h1.hq.1.trans h2.hq.1, h1.hq.2.1.trans h2.hq.2.1,
    h1.hq.2.2.1.trans h2.hq.2.2.1, h1.hq.2.2.2.trans h2.hq.2.2.2⟩
theorem QuietM.quiet {t s : Solver} (h : QuietM t s) (hm : t.marks = s.marks) : Quiet t s :=
  ⟨h.same, h.ana, hm, h.ll, h.act, h.units, h.hq⟩
theorem quietM_marks (s : Solver) (j : Nat) (v : UInt8) :
    QuietM ({ s with marks := s.marks.set! j v } : Solver) s :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ByteArray.ext_get! (a b : ByteArray) (hs : a.size = b.size) (h : ∀ j, a.get! j = b.get! j) :
    a = b := by
  cases a with
  | mk da =>
  cases b with
  | mk db =>
  congr 1
  apply Array.ext hs
  intro j h1 h2
  have := h j
  have e1 : (ByteArray.mk da).get! j = da[j] := by
    show da[j]! = da[j]; simp [h1]
  have e2 : (ByteArray.mk db).get! j = db[j] := by
    show db[j]! = db[j]; simp [h2]
  rw [← e1, ← e2]; exact this

theorem markClauseLits_spec (n : Nat) :
    ∀ (s : Solver) (i : Nat), (∀ j, j < i → s.marks.get! (s.clause.get! j).toNat ≠ 0) →
    QuietM (s.markClauseLits i n).2 s ∧
    ((s.markClauseLits i n).1 = true → ∀ j2, i ≤ j2 → j2 < n → ∀ j1, j1 < j2 →
      s.clause.get! j1 ≠ s.clause.get! j2) ∧
    (∀ j, (s.markClauseLits i n).2.marks.get! j ≠ s.marks.get! j →
      ∃ k, i ≤ k ∧ k < n ∧ j = (s.clause.get! k).toNat) := by
  intro s i
  fun_induction markClauseLits s i n with
  | case1 s i hi lit hm =>
    intro _
    exact ⟨QuietM.refl _, fun h => absurd h (by simp), fun j hj => absurd rfl hj⟩
  | case2 s i hi lit hm ih =>
    intro hpre
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hm
    obtain ⟨hsz, hm0⟩ := hm
    have hq := quietM_marks s lit.toNat 1
    obtain ⟨a1, a2, a3⟩ := ih (fun j hj => by
      show (s.marks.set! lit.toNat 1).get! (s.clause.get! j).toNat ≠ 0
      rw [ByteArray.get!_set!]
      split
      · simp
      · by_cases e : j = i
        · subst e; rename_i h; exact absurd ⟨rfl, by omega⟩ h
        · exact hpre j (by omega))
    refine ⟨a1.trans hq, fun hok j2 hj2 hj2n j1 hj1 => ?_, fun j hj => ?_⟩
    · by_cases e : j2 = i
      · subst e
        intro heq
        have := hpre j1 hj1
        rw [heq] at this
        exact this hm0
      · exact a2 hok j2 (by omega) hj2n j1 hj1
    · by_cases e : j = lit.toNat
      · exact ⟨i, Nat.le_refl _, hi, e⟩
      · obtain ⟨k, hk1, hk2, hk3⟩ := a3 j (by
          show _ ≠ (s.marks.set! lit.toNat 1).get! j
          rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm e)]; exact hj)
        exact ⟨k, by omega, hk2, hk3⟩
  | case3 s i hi =>
    intro _
    exact ⟨QuietM.refl _, fun _ j2 hj2 hj2n => absurd hj2n (by omega), fun j hj => absurd rfl hj⟩

theorem unmarkClauseLits_spec (n : Nat) : ∀ (s : Solver) (i : Nat), QuietM (s.unmarkClauseLits i n) s ∧
    ∀ j, ((∃ k, i ≤ k ∧ k < n ∧ j = (s.clause.get! k).toNat) → (s.unmarkClauseLits i n).marks.get! j = 0) ∧
      ((¬ ∃ k, i ≤ k ∧ k < n ∧ j = (s.clause.get! k).toNat) →
        (s.unmarkClauseLits i n).marks.get! j = s.marks.get! j) := by
  intro s i
  fun_induction unmarkClauseLits s i n with
  | case1 s i hi ih =>
    obtain ⟨q, hm⟩ := ih
    refine ⟨q.trans (quietM_marks _ _ _), fun j => ?_⟩
    obtain ⟨hm1, hm2⟩ := hm j
    have hiff : ∀ j', j' ≠ (s.clause.get! i).toNat → ((∃ k, i + 1 ≤ k ∧ k < n ∧ j' = (s.clause.get! k).toNat) ↔
        (∃ k, i ≤ k ∧ k < n ∧ j' = (s.clause.get! k).toNat)) := by
      intro j' hj
      constructor
      · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, by omega, h2, h3⟩
      · rintro ⟨k, h1, h2, h3⟩
        refine ⟨k, ?_, h2, h3⟩
        rcases Nat.lt_or_ge i k with h | h
        · omega
        · have : k = i := by omega
          subst this; exact absurd h3 hj
    refine ⟨fun hex => ?_, fun hn => ?_⟩
    · by_cases h2 : ∃ k, i + 1 ≤ k ∧ k < n ∧ j = (s.clause.get! k).toNat
      · exact hm1 h2
      · rw [hm2 h2]
        show (s.marks.set! (s.clause.get! i).toNat 0).get! j = 0
        by_cases hj : j = (s.clause.get! i).toNat
        · subst hj
          by_cases hs : (s.clause.get! i).toNat < s.marks.size
          · rw [ByteArray.get!_set!_self _ _ _ hs]
          · rw [ByteArray.get!_set!, ite_eq_right (by intro hc; exact hs hc.2), ByteArray.get!_oob _ _ hs]
        · exact absurd ((hiff j hj).mpr hex) h2
    · have hj : j ≠ (s.clause.get! i).toNat := fun e => hn ⟨i, Nat.le_refl _, hi, e⟩
      rw [hm2 (fun h => hn ((hiff j hj).mp h))]
      show (s.marks.set! (s.clause.get! i).toNat 0).get! j = _
      rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm hj)]
  | case2 s i hi =>
    refine ⟨QuietM.refl _, fun j => ⟨fun ⟨k, h1, h2, _⟩ => absurd h2 (by omega), fun _ => rfl⟩⟩

theorem clauseFalseFrom_spec (s : Solver) (n : Nat) :
    ∀ i, s.clauseFalseFrom i n = true → ∀ j, i ≤ j → j < n → s.IsFalse (s.clause.get! j) := by
  intro i
  fun_induction clauseFalseFrom s i n with
  | case1 i hi ih =>
    intro h j hj1 hj2
    simp only [Bool.and_eq_true] at h
    by_cases e : j = i
    · subst e
      have := h.1
      unfold vFalse value at this
      exact beq_iff_eq.mp this
    · exact ih h.2 j (by omega) hj2
  | case2 i hi => intro _ j hj1 hj2; omega

/-- The checked assertion on the learned clause. With clean marks the marks are restored. -/
theorem learnedClauseOK_spec (s : Solver) (hmk : MarksClean s) :
    Quiet s.learnedClauseOK.2 s ∧
    (s.learnedClauseOK.1 = true → 0 < s.clause.size ∧ s.asg.values.get! (s.clause.get! 0).toNat = 0 ∧
      (∀ j, 1 ≤ j → j < s.clause.size → s.IsFalse (s.clause.get! j)) ∧ s.clause.view.Nodup) := by
  unfold learnedClauseOK
  simp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨h0, h1⟩, h2⟩ := hc
    obtain ⟨m1, m2, m3⟩ := markClauseLits_spec s.clause.size s 0 (fun j hj => absurd hj (by omega))
    generalize s.markClauseLits 0 s.clause.size = R at m1 m2 m3 ⊢
    obtain ⟨ok, t⟩ := R
    simp only at m1 m2 m3 ⊢
    obtain ⟨u, um⟩ := unmarkClauseLits_spec s.clause.size t 0
    have hcl : t.clause = s.clause := by have := m1.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
    have hm : (t.unmarkClauseLits 0 s.clause.size).marks = s.marks := by
      apply ByteArray.ext_get! _ _ (by rw [u.msize, m1.msize])
      intro j
      obtain ⟨um1, um2⟩ := um j
      rw [hcl] at um1 um2
      by_cases hex : ∃ k, 0 ≤ k ∧ k < s.clause.size ∧ j = (s.clause.get! k).toNat
      · rw [um1 hex]; exact (hmk.1 j).symm
      · rw [um2 hex]
        by_cases e : t.marks.get! j = s.marks.get! j
        · exact e
        · obtain ⟨k, hk1, hk2, hk3⟩ := m3 j e
          exact absurd ⟨k, hk1, hk2, hk3⟩ hex
    refine ⟨(u.trans m1).quiet hm, fun hok => ⟨h0, h1, clauseFalseFrom_spec s _ 1 h2, ?_⟩⟩
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    simp only [U32Vec.length_view] at hi hj
    apply m2 hok j (Nat.zero_le _) hj i hij
    rw [U32Vec.get!_eq_view, U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem (by simpa using hj)]
    simp [heq]
  · exact ⟨Quiet.refl _, fun h => absurd h (by simp)⟩

end Solver
end LeanKissat
