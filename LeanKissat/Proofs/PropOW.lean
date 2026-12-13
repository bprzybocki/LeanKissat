import LeanKissat.Proofs.PropStep

/-!
# The one-watch property of a single clause under propagation

While vivifying, the watch invariant of the search (`InvSAt`) is only kept for the root-level
literals. For a single large clause that is not ignored, propagation keeps a stronger property,
the one-watch form of the watch invariant (`OWC`): if a watch is false and propagated (with push
level `k`), the clause has a true literal of level at most `k`.

`RunOW` is the per-clause invariant of a propagation round of one literal: the one-watch property
at the position of the literal, and the visit condition for the entry of the clause once it has
been processed. Every step keeps it (`ow_step_bin`, `ow_step_large`); after a round without
conflict the property holds at the next position (`RunOW.next`).
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The one-watch form of the watch invariant for a clause, relative to the propagation pointer
  `P`: if a watch is false and propagated (push level `k`), the clause has a true literal of level
  at most `k`. -/
def OWC (s : Solver) (P : Nat) (c : List Lit) : Prop :=
  ∀ w0 w1 rest, c = w0 :: w1 :: rest → ∀ k, (s.PropFalseAt P w0 k ∨ s.PropFalseAt P w1 k) →
    ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ k

theorem OWC.transport {s t : Solver} {P Q : Nat} {c : List Lit} (R : Nat → Prop)
    (hPF : ∀ w k, t.PropFalseAt Q w k → s.PropFalseAt P w k ∧ R k)
    (hT : ∀ x k, R k → s.IsTrue x → s.lvl x ≤ k → t.IsTrue x ∧ t.lvl x = s.lvl x)
    (h : s.OWC P c) : t.OWC Q c := by
  intro w0 w1 rest hc k hw
  have g : (s.PropFalseAt P w0 k ∨ s.PropFalseAt P w1 k) ∧ R k := by
    rcases hw with hw | hw
    · exact ⟨Or.inl (hPF _ _ hw).1, (hPF _ _ hw).2⟩
    · exact ⟨Or.inr (hPF _ _ hw).1, (hPF _ _ hw).2⟩
  obtain ⟨x, hx, hxt, hxl⟩ := h w0 w1 rest hc k g.1
  obtain ⟨e1, e2⟩ := hT x _ g.2 hxt hxl
  exact ⟨x, hx, e1, by rw [e2]; exact hxl⟩

/-- The one-watch property only depends on the assignment record and the frames. -/
theorem owc_congr {s t : Solver} (ha : t.asg = s.asg) (hf : t.frameTrail = s.frameTrail) {P : Nat}
    {c : List Lit} (h : s.OWC P c) : t.OWC P c := by
  have eT : t.IsTrue = s.IsTrue := by funext l; simp [IsTrue, ha]
  have eF : t.IsFalse = s.IsFalse := by funext l; simp [IsFalse, ha]
  have eL : t.lvl = s.lvl := by funext l; simp [lvl, ha]
  have eTr : t.trailL = s.trailL := by simp [trailL, ha]
  have eP : t.pushLevel = s.pushLevel := by funext p; simp [pushLevel, framesL, hf]
  have ePF : t.PropFalseAt = s.PropFalseAt := by
    funext P w k; simp only [PropFalseAt, eF, eTr, eP, eL]
  unfold OWC; rw [eT, eL, ePF]; exact h

/-- The one-watch property at a watch of an arena clause. -/
theorem owc_large_watch {s : Solver} {P : Nat} {a : Arena} {r : Ref} (h : s.OWC P (a.litsL r))
    (h2 : 2 ≤ (a.size r).toNat) {w : Lit} (hw : a.lit r 0 = w ∨ a.lit r 1 = w) {k : Nat}
    (hk : s.PropFalseAt P w k) : ∃ t ∈ a.litsL r, s.IsTrue t ∧ s.lvl t ≤ k := by
  obtain ⟨x0, x1, xs, hx⟩ : ∃ x0 x1 xs, a.litsL r = x0 :: x1 :: xs := by
    match e : a.litsL r with
    | x0 :: x1 :: xs => exact ⟨x0, x1, xs, rfl⟩
    | [] => have := length_litsL a r; rw [e] at this; simp at this; omega
    | [_] => have := length_litsL a r; rw [e] at this; simp at this; omega
  have e2 := litsL_cons2 hx
  rw [hx] at h ⊢
  rcases hw with e | e
  · exact h x0 x1 xs rfl k (Or.inl (by rw [← e2.1, e]; exact hk))
  · exact h x0 x1 xs rfl k (Or.inr (by rw [← e2.2, e]; exact hk))

/-- A propagated false literal after an assignment was propagated false before. -/
theorem assign_propFalse_back {s : Solver} {probing : Bool} {level : UInt32} {binary : Bool}
    {lit : Lit} {reason : UInt32} (hc : s.Core) (hl : s.ValidLit lit)
    (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) {P : Nat} (hP : P ≤ s.trailL.length) {w : Lit} {k : Nat}
    (h : (s.withAssign probing level binary lit reason).PropFalseAt P w k) : s.PropFalseAt P w k := by
  have hs := hc.sizes
  have hlitTrail : lit ∉ s.trailL := fun h => hun.1 (hc.trailTrue lit h)
  obtain ⟨hf, hd⟩ := h
  rw [assign_isFalse hs hl] at hf
  rcases hf with rfl | ⟨hw, hf⟩
  · exfalso
    rcases hd with ⟨p, hp, hpP, _⟩ | ⟨hm, _, _⟩
    · rw [assign_trailL, NOT_NOT] at hp
      have hpl : p < s.trailL.length := by omega
      rw [List.getElem?_append_left hpl] at hp
      exact hlitTrail (List.mem_of_getElem? hp)
    · rw [assign_trailL, NOT_NOT] at hm
      exact hm (List.mem_append_right _ (List.mem_singleton_self _))
  · refine ⟨hf, ?_⟩
    rcases hd with ⟨p, hp, hpP, hk⟩ | ⟨hm, hl0, hk⟩
    · left
      refine ⟨p, ?_, hpP, by rw [hk, assign_pushLevel]⟩
      rw [assign_trailL] at hp
      rwa [List.getElem?_append_left (by omega)] at hp
    · right
      refine ⟨fun hm' => hm (by rw [assign_trailL]; exact List.mem_append_left _ hm'), ?_, hk⟩
      rw [assign_lvl hs hl] at hl0
      by_cases e : IDX w = IDX lit
      · rcases (IDX_eq_iff w lit).mp e with rfl | rfl
        · exact absurd rfl hw
        · exact absurd ((hc.valCons lit).1.mpr hf) hun.1
      · simpa [e] using hl0

theorem OWC.assign {s : Solver} {probing : Bool} {level : UInt32} {binary : Bool} {lit : Lit}
    {reason : UInt32} (hc : s.Core) (hl : s.ValidLit lit) (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit)
    {P : Nat} (hP : P ≤ s.trailL.length) {c : List Lit} (h : s.OWC P c) :
    (s.withAssign probing level binary lit reason).OWC P c :=
  OWC.transport (fun _ => True) (fun _ _ hf => ⟨assign_propFalse_back hc hl hun hP hf, trivial⟩)
    (fun _ _ _ hx _ => withAssign_keep hc hl hun hx) h

/-- Advancing the pointer past the literal at position `i`. -/
theorem propFalseAt_succ_of {v : Solver} {i : Nat} {lit : Lit} (hat : v.trailL[i]? = some lit) {w : Lit}
    {k : Nat} (hf : v.PropFalseAt (i + 1) w k) :
    v.PropFalseAt i w k ∨ (w = NOT lit ∧ k = v.pushLevel i) := by
  obtain ⟨hfw, ⟨p, hp, hlt, hk⟩ | hroot⟩ := hf
  · by_cases hpi : p < i
    · exact Or.inl ⟨hfw, Or.inl ⟨p, hp, hpi, hk⟩⟩
    · have hpe : p = i := by omega
      subst hpe
      rw [hat] at hp
      refine Or.inr ⟨?_, hk⟩
      have := congrArg NOT (Option.some.inj hp); rw [NOT_NOT] at this; exact this.symm
  · exact Or.inl ⟨hfw, Or.inr hroot⟩

/-! ### The per-clause run invariant -/

/-- The one-watch invariant of clause `r` while propagating the literal at position `i` (whose
  negation is `notLit`), after processing the entries `done`. -/
structure RunOW (s0 : Solver) (i : Nat) (notLit : Lit) (r : Ref) (st : PS) (done : List WEntry) : Prop where
  ow : (V s0 st).OWC i (st.arena.litsL r)
  visit : st.res = none → ∀ b, WEntry.large b r ∈ done → VisitOK s0 (V s0 st) notLit (.large b r)

theorem RunOW.init (s0 : Solver) (i : Nat) (notLit : Lit) (r : Ref) (cold : Solver)
    (h : s0.OWC i (s0.clauseL r)) : RunOW s0 i notLit r (PS.init s0 cold) [] :=
  ⟨owc_congr rfl rfl h, fun _ _ h => absurd h (List.not_mem_nil)⟩

theorem RunOW.congr {s0 : Solver} {i : Nat} {n : Lit} {r : Ref} {st st' : PS} {d : List WEntry}
    (h : RunOW s0 i n r st d) (ha : st'.a = st.a) (har : st'.arena = st.arena) (hr : st'.res = st.res) :
    RunOW s0 i n r st' d := by
  have hV : V s0 st' = V s0 st := by simp [V, ha, har]
  refine ⟨?_, fun hres b hb => ?_⟩
  · rw [hV, har]; exact h.ow
  · rw [hV]; exact h.visit (by rw [← hr]; exact hres) b hb

/-- A step that keeps the assignment and the arena. -/
theorem RunOW.keep {s0 : Solver} {i : Nat} {n : Lit} {r : Ref} {st : PS} {d : List WEntry}
    (h : RunOW s0 i n r st d) (e : WEntry) (st' : PS) (ha : st'.a = st.a) (har : st'.arena = st.arena)
    (hr : st'.res = none → st.res = none)
    (hv : ∀ b, e = .large b r → st'.res = none → VisitOK s0 (V s0 st) n e) :
    RunOW s0 i n r st' (d ++ [e]) := by
  have hV : V s0 st' = V s0 st := by simp [V, ha, har]
  refine ⟨?_, fun hres b hb => ?_⟩
  · rw [hV, har]; exact h.ow
  · rw [hV]
    rcases List.mem_append.mp hb with hb | hb
    · exact h.visit (hr hres) b hb
    · have he := (List.mem_singleton.mp hb).symm
      have := hv b he hres
      rw [he] at this; exact this

/-- After a conflict only the output changes. -/
theorem RunOW.extend {s0 : Solver} {i : Nat} {n : Lit} {r : Ref} {st : PS} {d : List WEntry}
    (h : RunOW s0 i n r st d) (hres : st.res.isSome) (more : List WEntry) (st' : PS)
    (ha : st'.a = st.a) (har : st'.arena = st.arena) (hr : st'.res = st.res) :
    RunOW s0 i n r st' (d ++ more) := by
  have hV : V s0 st' = V s0 st := by simp [V, ha, har]
  refine ⟨?_, fun hn => ?_⟩
  · rw [hV, har]; exact h.ow
  · rw [hr] at hn; simp [hn] at hres

theorem visitOK_large_congr {s0 v v' : Solver} {n : Lit} {b : Lit} {r : Ref}
    (hT : ∀ t, v.IsTrue t → v'.IsTrue t ∧ v'.lvl t = v.lvl t)
    (hw : s0.LiveRef r → v'.lit0 r = v.lit0 r ∧ v'.lit1 r = v.lit1 r ∧ v'.clauseL r = v.clauseL r)
    (h : VisitOK s0 v n (.large b r)) : VisitOK s0 v' n (.large b r) := by
  intro hl
  obtain ⟨h0, h1, hc⟩ := hw hl
  rcases h hl with hw | ⟨t, ht, htt, hlt⟩
  · left; rw [h0, h1]; exact hw
  · right
    obtain ⟨a1, a2⟩ := hT t htt
    exact ⟨t, by rw [hc]; exact ht, a1, by rw [a2]; exact hlt⟩

/-- An assignment step. -/
theorem RunOW.assign {s0 : Solver} {i : Nat} {n : Lit} {r : Ref} {st : PS} {d : List WEntry}
    (h : RunOW s0 i n r st d) (hc : (V s0 st).Core) (hi : i ≤ (V s0 st).trailL.length)
    {probing : Bool} {k : UInt32} {binary : Bool} {x : Lit} {reason : UInt32}
    (hx : (V s0 st).ValidLit x) (hun : ¬ (V s0 st).IsTrue x ∧ ¬ (V s0 st).IsFalse x) (e : WEntry)
    (hv : ∀ b, e = .large b r → VisitOK s0 ((V s0 st).withAssign probing k binary x reason) n e) :
    RunOW s0 i n r { st with a := st.a.assign probing k binary x reason } (d ++ [e]) := by
  refine ⟨?_, fun hres b hb => ?_⟩
  · rw [V_withAssign]; exact OWC.assign hc hx hun hi h.ow
  · rw [V_withAssign]
    rcases List.mem_append.mp hb with hb | hb
    · exact visitOK_large_congr (fun t ht => withAssign_keep hc hx hun ht) (fun _ => ⟨rfl, rfl, rfl⟩)
        (h.visit hres b hb)
    · have he := (List.mem_singleton.mp hb).symm
      have := hv b he
      rw [he] at this; exact this

/-! ### Steps -/

theorem ow_step_bin {s0 : Solver} {j i : Nat} {lit : Lit} {st : PS} {done rest : List WEntry}
    {b : Lit} {r : Ref} (H : StepHyp s0 j lit st done rest (.bin b) true) (O : RunOW s0 i (NOT lit) r st done)
    (hi : i ≤ s0.trailL.length) (probing jump : Bool) (lv : UInt32) :
    RunOW s0 i (NOT lit) r (PS.step probing jump lv (NOT lit) st (.bin b)) (done ++ [.bin b]) := by
  have hbw : s0.BinWatched (NOT lit) b := H.mem
  obtain ⟨_, _, hvb, _⟩ := H.ctx.ws.bin _ _ hbw
  have hnb : ∀ b', WEntry.bin b ≠ .large b' r := fun _ e => by cases e
  unfold PS.step
  simp only
  by_cases h1 : vTrue (st.a.values.get! b.toNat) = true
  · rw [ite_eq_left h1]
    exact O.keep _ _ rfl rfl id (fun b' e => absurd e (hnb b'))
  rw [ite_eq_right h1]
  by_cases h2 : vFalse (st.a.values.get! b.toNat) = true
  · rw [ite_eq_left h2]
    exact O.keep _ _ rfl rfl (fun h => by simp at h) (fun b' e => absurd e (hnb b'))
  rw [ite_eq_right h2]
  have hun : ¬ (V s0 st).IsTrue b ∧ ¬ (V s0 st).IsFalse b :=
    ⟨fun h => h1 ((isTrue_iff_vTrue _ _).mp h), fun h => h2 ((isFalse_iff_vFalse _ _).mp h)⟩
  obtain ⟨ext, hext⟩ := H.run.trail
  refine RunOW.congr (st := { st with a := st.a.assign probing lv true b _ }) ?_ rfl rfl rfl
  exact O.assign H.run.core (by rw [hext]; simp; omega) hvb hun _ (fun b' e => absurd e (hnb b'))

/-- A replacement in another clause. -/
theorem ow_replace_other {s0 : Solver} {j i : Nat} {lit : Lit} {st : PS} {done rest : List WEntry}
    {b : Lit} {x r : Ref} (H : StepHyp s0 j lit st done rest (.large b x) true)
    (O : RunOW s0 i (NOT lit) r st done) (hr : r ∈ s0.refsL) (hne : x ≠ r) (a' : Arena)
    (W : WriteOK st.arena a' x) (dl : List (Lit × Lit × Ref)) :
    RunOW s0 i (NOT lit) r { st with arena := a', delayed := dl } (done ++ [.large b x]) := by
  have hch : r ∈ st.arena.chain 0 st.arena.sizeWards := by rw [H.run.arena.chain]; exact hr
  obtain ⟨hL, _⟩ := W.others r hch (Ne.symm hne)
  have hsz := W.size r hch
  have hV : V s0 { st with arena := a', delayed := dl } = { V s0 st with arena := a' } := rfl
  have e0 : s0.LiveRef r → a'.lit r 0 = st.arena.lit r 0 ∧ a'.lit r 1 = st.arena.lit r 1 := by
    intro hl
    have h3 := (H.ctx.ws.live r hl).1
    have hs := H.run.arena.size r hr
    have : 3 ≤ (a'.size r).toNat := by rw [hsz, hs]; exact h3
    exact ⟨lit_eq_of_litsL_eq hL (by omega), lit_eq_of_litsL_eq hL (by omega)⟩
  refine ⟨?_, fun hres b' hb => ?_⟩
  · rw [hV]; show ({ V s0 st with arena := a' } : Solver).OWC i (a'.litsL r)
    rw [hL]; exact owc_congr rfl rfl O.ow
  · rw [hV]
    rcases List.mem_append.mp hb with hb | hb
    · exact visitOK_large_congr (v := V s0 st) (fun t ht => ⟨ht, rfl⟩)
        (fun hl => ⟨(e0 hl).1, (e0 hl).2, hL⟩) (O.visit hres b' hb)
    · simp only [List.mem_singleton, WEntry.large.injEq] at hb
      exact absurd hb.2.symm hne

/-- A replacement in the clause itself: the new watches are the other watch and a non-false
  literal. -/
theorem ow_replace_self {s0 : Solver} {j i : Nat} {lit : Lit} {st : PS} {done rest : List WEntry}
    {b : Lit} {r : Ref} (H : StepHyp s0 j lit st done rest (.large b r) true)
    (F : LargeFacts s0 lit st done b r) (O : RunOW s0 i (NOT lit) r st done) (R : Nat) (hR2 : 2 ≤ R)
    (hRs : R < (st.arena.size r).toNat)
    (hnf : vFalse (st.a.values.get! (st.arena.lit r R).toNat) = false) (dl : List (Lit × Lit × Ref)) :
    RunOW s0 i (NOT lit) r
      { st with
        arena := st.arena.replaceArena r R (st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit) (NOT lit)
        delayed := dl } (done ++ [.large b r]) := by
  have hw := F.watch
  have hold := O.ow
  generalize hother : st.arena.lit r 0 ^^^ st.arena.lit r 1 ^^^ NOT lit = other at hw
  obtain ⟨_, hperm, _, _⟩ := replace_writeOK H.run.arena.layout F.chain hR2 hRs other (NOT lit) hw
  obtain ⟨hw0, hw1⟩ := replaced_watches H.run.arena.layout F.chain hR2 hRs other (NOT lit) hw
  have hRnf : ¬ (V s0 st).IsFalse (st.arena.lit r R) := by
    rw [isFalse_iff_vFalse]; simp [V_a, hnf]
  have hneo : other ≠ NOT lit := by
    rcases hw with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [← h0, ← h1]; exact F.ne01.symm
    · rw [← h0, ← h1]; exact F.ne01
  have hneR : st.arena.lit r R ≠ NOT lit := by
    intro e; rw [e] at hRnf; exact hRnf H.notLitFalse
  generalize st.arena.replaceArena r R other (NOT lit) = a' at hperm hw0 hw1 ⊢
  have hV : V s0 { st with arena := a', delayed := dl } = { V s0 st with arena := a' } := rfl
  refine ⟨?_, fun _ b' hb => ?_⟩
  · rw [hV]
    show ({ V s0 st with arena := a' } : Solver).OWC i (a'.litsL r)
    intro w0 w1 rs heq k hk
    have e2 := litsL_cons2 heq
    rw [hw0, hw1] at e2
    rcases hk with h0 | h1
    · have h0' : (V s0 st).PropFalseAt i other k := by rw [e2.1]; exact h0
      obtain ⟨t, ht, htt, htl⟩ := owc_large_watch hold (by have := F.size3; omega) (w := other)
        (by rcases hw with ⟨_, e⟩ | ⟨_, e⟩; exact Or.inr e; exact Or.inl e) h0'
      exact ⟨t, hperm.mem_iff.mpr ht, htt, htl⟩
    · rw [← e2.2] at h1
      exact absurd h1.1 hRnf
  · rw [hV]
    rcases List.mem_append.mp hb with hb | hb
    · exact absurd hb (F.notDone b')
    · intro _
      left
      show NOT lit ≠ a'.lit r 0 ∧ NOT lit ≠ a'.lit r 1
      rw [hw0, hw1]
      exact ⟨hneo.symm, hneR.symm⟩

/-- A unit: the other watch is assigned. -/
theorem ow_unit {s0 : Solver} {j i : Nat} {lit : Lit} {st : PS} {done rest : List WEntry}
    {b : Lit} {x r : Ref} (H : StepHyp s0 j lit st done rest (.large b x) true)
    (F : LargeFacts s0 lit st done b x) (O : RunOW s0 i (NOT lit) r st done) (hi : i ≤ s0.trailL.length)
    (hall : ∀ k, 2 ≤ k → k < (st.arena.size x).toNat →
      vFalse (st.a.values.get! (st.arena.lit x k).toNat) = true)
    (h1 : ¬ (st.a.values.get! (st.arena.lit x 0 ^^^ st.arena.lit x 1 ^^^ NOT lit).toNat != 0) = true)
    (probing : Bool) (st' : PS)
    (ha : st'.a = st.a.assign probing
      (asgAssignmentLevel st.arena st.a.aLevel (st.arena.lit x 0 ^^^ st.arena.lit x 1 ^^^ NOT lit) x 0
        (st.arena.size x).toNat 0) false (st.arena.lit x 0 ^^^ st.arena.lit x 1 ^^^ NOT lit) x)
    (har : st'.arena = st.arena) (hr : st'.res = st.res) :
    RunOW s0 i (NOT lit) r st' (done ++ [.large b x]) := by
  have hfe := F.false_except H hall
  generalize hother : st.arena.lit x 0 ^^^ st.arena.lit x 1 ^^^ NOT lit = other at h1 ha hfe
  have hw := F.watch
  rw [hother] at hw
  have hmem : other ∈ st.arena.litsL x := by
    rcases hw with ⟨_, h⟩ | ⟨_, h⟩
    · rw [← h]; exact lit_mem_litsL _ _ _ (by have := F.size3; omega)
    · rw [← h]; exact lit_mem_litsL _ _ _ (by have := F.size3; omega)
  have hv0 : st.a.values.get! other.toNat = 0 := by simpa using h1
  have hun : ¬ (V s0 st).IsTrue other ∧ ¬ (V s0 st).IsFalse other := by
    constructor
    · intro h; have : st.a.values.get! other.toNat = VAL_TRUE := h; rw [hv0] at this; simp [VAL_TRUE] at this
    · intro h; have : st.a.values.get! other.toNat = VAL_FALSE := h; rw [hv0] at this; simp [VAL_FALSE] at this
  have hlev : asgAssignmentLevel st.arena st.a.aLevel other x 0 (st.arena.size x).toNat 0 ≤ s0.level := by
    apply asgAssignmentLevel_le _ _ _ _ _ _ _ _ (UInt32.zero_le)
    intro k _ hk hne
    have := H.run.lvl_false H.ctx.levelOK (hfe k hk hne)
    rw [UInt32.le_iff_toNat_le]; exact this
  have hvalid := F.valid other hmem
  obtain ⟨ext, hext⟩ := H.run.trail
  generalize asgAssignmentLevel st.arena st.a.aLevel other x 0 (st.arena.size x).toNat 0 = al at ha hlev
  refine RunOW.congr (st := { st with a := st.a.assign probing al false other x }) ?_ ha har hr
  refine O.assign H.run.core (by rw [hext]; simp; omega) hvalid hun _ ?_
  intro b' he _
  simp only [WEntry.large.injEq] at he
  obtain ⟨_, rfl⟩ := he
  right
  refine ⟨other, hmem, (assign_isTrue H.run.core.sizes hvalid other).mpr (Or.inl rfl), ?_⟩
  rw [assign_lvl H.run.core.sizes hvalid]
  simp only [ite_true]
  exact UInt32.le_iff_toNat_le.mp hlev

theorem ow_step_large {s0 : Solver} {j i : Nat} {lit : Lit} {st : PS} {done rest : List WEntry}
    {b : Lit} {x r : Ref} (H : StepHyp s0 j lit st done rest (.large b x) true)
    (O : RunOW s0 i (NOT lit) r st done) (hr : r ∈ s0.refsL) (hi : i ≤ s0.trailL.length)
    (probing jump : Bool) (lv : UInt32) :
    RunOW s0 i (NOT lit) r (PS.step probing jump lv (NOT lit) st (.large b x)) (done ++ [.large b x]) := by
  unfold PS.step
  simp only
  by_cases hbt : vTrue (st.a.values.get! b.toNat) = true
  · rw [ite_eq_left hbt]
    refine O.keep _ _ rfl rfl id ?_
    intro b' he _
    simp only [WEntry.large.injEq] at he
    obtain ⟨_, rfl⟩ := he
    intro hl
    have F := H.largeFacts hl.2
    have ht := (isTrue_iff_vTrue (V s0 st) b).mpr hbt
    right; exact ⟨b, F.blocking, ht, H.run.lvl_true H.ctx.levelOK ht⟩
  rw [ite_eq_right hbt]
  have hr0 := (H.ctx.ws.refOK _ _ _ H.mem).1
  have hgeq : st.arena.garbage x = s0.arena.garbage x := by
    unfold garbage flag; rw [H.run.arena.word0 x hr0]
  by_cases hg : st.arena.garbage x = true
  · rw [ite_eq_left hg]
    refine O.keep _ st rfl rfl id ?_
    intro b' he _
    simp only [WEntry.large.injEq] at he
    obtain ⟨_, rfl⟩ := he
    intro hl; rw [hgeq, hl.2] at hg; contradiction
  rw [ite_eq_right hg]
  have F := H.largeFacts (by rw [← hgeq]; simpa using hg)
  by_cases hot : vTrue (st.a.values.get! (st.arena.lit x 0 ^^^ st.arena.lit x 1 ^^^ NOT lit).toNat) = true
  · rw [ite_eq_left hot]
    refine O.keep _ _ rfl rfl id ?_
    intro b' he _
    simp only [WEntry.large.injEq] at he
    obtain ⟨_, rfl⟩ := he
    intro _
    have ht := (isTrue_iff_vTrue (V s0 st) _).mpr hot
    have hmem : st.arena.lit x 0 ^^^ st.arena.lit x 1 ^^^ NOT lit ∈ st.arena.litsL x := by
      rcases F.watch with ⟨_, h⟩ | ⟨_, h⟩
      · rw [← h]; exact lit_mem_litsL _ _ _ (by have := F.size3; omega)
      · rw [← h]; exact lit_mem_litsL _ _ _ (by have := F.size3; omega)
    right; exact ⟨_, hmem, ht, H.run.lvl_true H.ctx.levelOK ht⟩
  rw [ite_eq_right hot]
  have SS := search_spec st.arena st.a.values x _ _ F.searched2 F.searchedLt
  simp only at SS
  generalize (if findReplacement st.arena st.a.values x (st.arena.searched x).toNat
      (st.arena.size x).toNat < (st.arena.size x).toNat then
      findReplacement st.arena st.a.values x (st.arena.searched x).toNat (st.arena.size x).toNat
    else if findReplacement st.arena st.a.values x 2 (st.arena.searched x).toNat <
      (st.arena.searched x).toNat then findReplacement st.arena st.a.values x 2 (st.arena.searched x).toNat
    else (st.arena.size x).toNat) = R at SS ⊢
  by_cases hR : R < (st.arena.size x).toNat
  · rw [ite_eq_left hR]
    by_cases hxr : x = r
    · subst hxr; exact ow_replace_self H F O R (SS.1 hR).1 hR (SS.1 hR).2 _
    · have hw := F.watch
      obtain ⟨W, _, _, _⟩ := replace_writeOK H.run.arena.layout F.chain (SS.1 hR).1 hR _ (NOT lit) hw
      exact ow_replace_other H O hr hxr _ W _
  rw [ite_eq_right hR]
  have hall := SS.2 hR
  by_cases h1 : (st.a.values.get! (st.arena.lit x 0 ^^^ st.arena.lit x 1 ^^^ NOT lit).toNat != 0) = true
  · rw [ite_eq_left h1]
    exact O.keep _ _ rfl rfl (fun h => by simp at h) (fun _ _ h => by simp at h)
  · rw [ite_eq_right h1]; exact ow_unit H F O hi hall h1 probing _ rfl rfl rfl

/-- The end of a round without conflict: the one-watch property at the next position. -/
theorem RunOW.next {s0 : Solver} {j i : Nat} {lit : Lit} {st : PS} {r : Ref} (hctx : CtxS s0 j lit)
    (hR : RunInv s0 j (NOT lit) st (s0.entries (NOT lit)) true)
    (O : RunOW s0 i (NOT lit) r st (s0.entries (NOT lit))) (hres : st.res = none)
    (hat : s0.trailL[i]? = some lit) (hpl : s0.pushLevel i = s0.level.toNat) (hl : s0.LiveRef r) :
    (V s0 st).OWC (i + 1) (st.arena.litsL r) := by
  obtain ⟨ext, hext⟩ := hR.trail
  have hat' : (V s0 st).trailL[i]? = some lit := by
    rw [hext, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hat).1]; exact hat
  have hpl' : (V s0 st).pushLevel i = s0.level.toNat := by
    rw [← hpl]; unfold pushLevel framesL; rw [hR.frames.1]
  -- the entry of `r` in the watch list of `NOT lit` once `NOT lit` is a watch
  have hsat : ∀ w0 w1 rs, st.arena.litsL r = w0 :: w1 :: rs → (w0 = NOT lit ∨ w1 = NOT lit) →
      ∃ t ∈ st.arena.litsL r, (V s0 st).IsTrue t ∧ (V s0 st).lvl t ≤ s0.level.toNat := by
    intro w0 w1 rs heq hw
    obtain ⟨e0, e1⟩ := litsL_cons2 (a := st.arena) heq
    have hentry : ∃ b, WEntry.large b r ∈ s0.entries (NOT lit) := by
      apply Classical.byContradiction
      intro hn
      have hn' : ∀ b, WEntry.large b r ∉ s0.entries (NOT lit) := fun b hb => hn ⟨b, hb⟩
      obtain ⟨hL, _⟩ := hR.untouched r hl hn'
      obtain ⟨f0, f1⟩ := hR.lit_eq hctx.ws hl (a' := s0.arena) hL.symm (hR.arena.size r hl.1).symm
      obtain ⟨_, _, _, _, hc0, hc1, _⟩ := hctx.ws.live r hl
      have : 0 < countRef r (s0.entries (NOT lit)) := by
        rcases hw with hw | hw
        · have : s0.lit0 r = NOT lit := by unfold lit0; rw [f0, e0, hw]
          rw [← this]; omega
        · have : s0.lit1 r = NOT lit := by unfold lit1; rw [f1, e1, hw]
          rw [← this]; omega
      exact hn (countRef_mem r _ this)
    obtain ⟨b, hb⟩ := hentry
    rcases O.visit hres b hb hl with ⟨n0, n1⟩ | ⟨t, ht, htt, hlt⟩
    · exfalso
      rcases hw with hw | hw
      · exact n0 (by unfold lit0; simp only [V_arena]; rw [e0, hw])
      · exact n1 (by unfold lit1; simp only [V_arena]; rw [e1, hw])
    · exact ⟨t, ht, htt, hlt⟩
  intro w0 w1 rs heq k hk
  rcases hk with h0 | h1
  · rcases propFalseAt_succ_of hat' h0 with h0' | ⟨hw0, hk0⟩
    · exact O.ow w0 w1 rs heq k (Or.inl h0')
    · obtain ⟨t, ht, htt, hlt⟩ := hsat w0 w1 rs heq (Or.inl hw0)
      exact ⟨t, ht, htt, by omega⟩
  · rcases propFalseAt_succ_of hat' h1 with h1' | ⟨hw1, hk1⟩
    · exact O.ow w0 w1 rs heq k (Or.inr h1')
    · obtain ⟨t, ht, htt, hlt⟩ := hsat w0 w1 rs heq (Or.inr hw1)
      exact ⟨t, ht, htt, by omega⟩

end Solver
end LeanKissat
