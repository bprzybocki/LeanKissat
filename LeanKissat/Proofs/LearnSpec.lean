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

theorem Quiet.refl (s : Solver) : Quiet s s := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Quiet.trans {a b c : Solver} (h1 : Quiet a b) (h2 : Quiet b c) : Quiet a c :=
  ⟨⟨h1.same.asg.trans h2.same.asg, h1.same.arena.trans h2.same.arena, h1.same.watches.trans h2.same.watches,
    h1.same.delayed.trans h2.same.delayed, h1.same.vars.trans h2.same.vars, h1.same.level.trans h2.same.level,
    h1.same.frameTrail.trans h2.same.frameTrail, h1.same.propagate.trans h2.same.propagate,
    h1.same.options.trans h2.same.options, h1.same.frameDecision.trans h2.same.frameDecision, h1.same.frameUsed.trans h2.same.frameUsed,
    h1.same.levels.trans h2.same.levels, h1.same.shrinkable.trans h2.same.shrinkable, h1.same.analyzed.trans h2.same.analyzed⟩, h1.ana.trans h2.ana, h1.marks.trans h2.marks, h1.ll.trans h2.ll,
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
    (hsz : ∀ x ∈ s.refsL, x ∈ t.refsL) (hdb : ∀ c, t.InDB c → s.InDB c ∨ NoTaut c)
    (hrs : ∀ r, t.LiveRef r → t.arena.reason r = s.arena.reason r) : XInv t := by
  have hT : ∀ c, t.InDB c → NoTaut c := fun c hc => (hdb c hc).elim (hx.inDB c) id
  exact ⟨hx.li.mono (LKey.li hk) hL, hx.fr.mono (LKey.fr hk) hL hsz, fun r hr => hT _ (Or.inl ⟨r, hr, rfl⟩),
    fun a b hab e => hT _ (Or.inr ⟨a, b, hab, rfl⟩) a (by simp) (by rw [e]; simp),
    hx.rclr.mono (fun r hr => ⟨(hL r hr).1, hrs r hr⟩)⟩

/-- The reason bits are kept when the arena is. -/
theorem rsn_of_arena {s t : Solver} (h : t.arena = s.arena) : ∀ r, t.LiveRef r → t.arena.reason r = s.arena.reason r :=
  fun _ _ => by rw [h]

/-- The database facts from the arena bounds when the new clauses are old ones or not tautological. -/
theorem XInv.of_li {s t : Solver} (hx : XInv s) (hli : LIOK t) (hfr : FROK t)
    (hdb : ∀ c, t.InDB c → s.InDB c ∨ NoTaut c) (hrc : RClr t) : XInv t := by
  have hT : ∀ c, t.InDB c → NoTaut c := fun c hc => (hdb c hc).elim (hx.inDB c) id
  exact ⟨hli, hfr, fun r hr => hT _ (Or.inl ⟨r, hr, rfl⟩),
    fun a b hab e => hT _ (Or.inr ⟨a, b, hab, rfl⟩) a (by simp) (by rw [e]; simp), hrc⟩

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
    (hbw : ∀ a b, t.BinWatched a b → s.BinWatched a b)
    (hrs : ∀ x, s.LiveRef x → t.arena.reason x = s.arena.reason x) (hrr : t.arena.reason res = false) :
    XInv t := by
  refine ⟨hx.li.append hlive hred hres (fun x hx => hltR x hx.1) hok hli,
    hx.fr.append hlive hred hres hok hltR hrefs hres' hfr, fun x hx' => ?_,
    fun a b hab => hx.btaut a b (hbw a b hab), fun x hx' => ?_⟩
  · rcases (hlive x).mp hx' with h | rfl
    · rw [hcl x h]; exact hx.taut x h
    · exact hnt
  · rcases (hlive x).mp hx' with h | rfl
    · rw [hrs x h]; exact hx.rclr x h
    · exact hrr

end Append

theorem Quiet.setLk {a b : Solver} (h : Quiet a b) (x y : Ref) :
    Quiet { a with lastIrredundant := x, firstReducible := y } { b with lastIrredundant := x, firstReducible := y } := by
  have e := h.ana
  simp only [anaSide, Prod.mk.injEq] at e
  refine ⟨⟨h.same.asg, h.same.arena, h.same.watches, h.same.delayed, h.same.vars, h.same.level, h.same.frameTrail,
    h.same.propagate, h.same.options, h.same.frameDecision, h.same.frameUsed, h.same.levels, h.same.shrinkable, h.same.analyzed⟩, ?_, h.marks, h.ll, h.act, h.units, h.hq⟩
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

end Solver
end LeanKissat
