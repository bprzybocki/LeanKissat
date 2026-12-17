import LeanKissat.Proofs.SweepInv

/-!
# The environment of `sweep_variable`

Building the environment marks satisfied clauses garbage, sets the `swept` bit of the copied
clauses and gives kitten the unassigned literals of clauses in the watch lists. These clauses are
implied (the false literals are root-level false), and their variables are active or assigned
(`PV`). The kitten invariant is abstract here (`Q`, closed under adding such clauses, `EnvQOK`). The
invariant `EnvI` of the loop needs a consistent solver.
-/

namespace LeanKissat
namespace Solver

variable {Φ : (Nat → Bool) → Prop}

/-! ### Frames of the invariant of dense mode -/

section Frame

/-- The random generator is not part of the invariant of dense mode. -/
theorem DI.random {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P conn t sb)
    (g : Generator) : DI Φ S P conn { t with random := g } sb := by
  have hf : SFr ({ dsh t with random := g } : Solver) (dsh t) := random_sf (dsh t) g
  refine ⟨hf.searchInv h.shd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db, h.act,
    h.ract, h.conn, h.good, h.red, h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.li, h.fr, h.taut, h.btaut, h.rclr⟩

/-- An arena with the same clauses (layout, sizes, literals, garbage and redundancy), with or
  without stale large watches. -/
theorem DI.arenaHdrS {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P conn t sb)
    {A : Arena}
    (hlay : A.Layout) (hch : A.chain 0 A.sizeWards = t.arena.chain 0 t.arena.sizeWards)
    (hx : ∀ x ∈ t.arena.chain 0 t.arena.sizeWards, A.size x = t.arena.size x ∧ A.litsL x = t.arena.litsL x ∧
      A.garbage x = t.arena.garbage x ∧ A.redundant x = t.arena.redundant x)
    (hrs : ∀ x ∈ t.arena.chain 0 t.arena.sizeWards, A.reason x = t.arena.reason x) :
    DI Φ S P conn { t with arena := A } sb := by
  generalize hu : ({ t with arena := A } : Solver) = u
  have hua : u.arena = A := by rw [← hu]
  have hsh : u = { t with arena := u.arena } := by rw [← hu]
  have hrefs : u.refsL = t.refsL := by unfold refsL; rw [hua, hch]
  have hasg : u.asg = t.asg := by rw [hsh]
  have hv : u.vars = t.vars := by rw [hsh]
  have hwt : u.watches = t.watches := by rw [hsh]
  have hfl : u.flags = t.flags := by rw [hsh]
  have hT : ∀ y, u.IsTrue y ↔ t.IsTrue y := fun y => by unfold IsTrue; rw [hasg]
  have hF : ∀ y, u.IsFalse y ↔ t.IsFalse y := fun y => by unfold IsFalse; rw [hasg]
  have hTr : u.trailL = t.trailL := by unfold trailL; rw [hasg]
  have hO : ∀ x ∈ t.refsL, u.arena.garbage x = t.arena.garbage x ∧ u.arena.redundant x = t.arena.redundant x ∧
      u.clauseL x = t.clauseL x ∧ u.arena.size x = t.arena.size x := by
    intro x hx'
    obtain ⟨e1, e2, e3, e4⟩ := hx x hx'
    exact ⟨by rw [hua]; exact e3, by rw [hua]; exact e4, by rw [clauseL_eq_litsL, clauseL_eq_litsL, hua, e2],
      by rw [hua, e1]⟩
  have hlive : ∀ x, u.LiveRef x ↔ t.LiveRef x := by
    intro x
    constructor
    · intro ⟨h1, h2⟩; rw [hrefs] at h1; exact ⟨h1, by rw [← (hO x h1).1]; exact h2⟩
    · intro ⟨h1, h2⟩; exact ⟨by rw [hrefs]; exact h1, by rw [(hO x h1).1]; exact h2⟩
  have hshd : SearchInv Φ (dsh u) := by
    have hlu : u.arena.Layout := by rw [hua]; exact hlay
    refine searchInv_sh_congr h.shd h.level (by rw [hsh]; rfl) (gAll_spec _ hlu).2.1 (sh_noLive (s := u) hlu) ?_
    show (gAll u.arena).chain 0 (gAll u.arena).sizeWards = (gAll t.arena).chain 0 (gAll t.arena).sizeWards
    rw [(gAll_spec _ hlu).2.2.1, (gAll_spec _ h.lay).2.2.1, hua, hch]
  have hTR : TRel (bv t) (bv u) := by
    refine TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y (by
        unfold RootTrue IsTrue lvl at hy ⊢; show _ ∧ _; rw [show (bv u).asg = t.asg from hasg]; exact hy)⟩)
      (by rw [hsh]; rfl) (by rw [hsh]; rfl) (by rw [hsh]; rfl)
    rcases hd with ⟨x, hx', hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · obtain ⟨-, k2, k3, -⟩ := hO x hx'.1
      have := hτ.irr ((bv u).clauseL x) (Or.inl ⟨x, (hlive x).mpr hx', by
        show u.arena.redundant x = false; rw [k2]; exact hred, rfl⟩)
      have e' : (bv u).clauseL x = t.clauseL x := k3
      rw [e'] at this; exact this
    · refine hτ.irr [a, b] (Or.inr ⟨a, b, ?_, rfl⟩)
      unfold BinWatched entries watchesOf at hab ⊢
      show WEntry.bin b ∈ parseWatches ((u.watches.map binOnly)[a.toNat]!).data.toList
      rw [hwt]; exact hab
  refine ⟨hshd, by rw [hua]; exact hlay, by rw [hsh]; exact h.level, by rw [hsh]; exact h.incons,
    by rw [hsh]; exact h.dense, by rw [hsh]; exact h.p0, fun e => by rw [hsh]; exact h.pconn e,
    fun l hl w hw hb => ?_, fun l hl => by unfold watchesOf; rw [hwt]; rw [hv] at hl; exact h.hiw l hl,
    fun x hx' => ?_, fun x hx' => ?_, fun x hx' hrd y hy => ?_, fun x hx' y hy => ?_, fun e x hx' hrd y hy => ?_,
    fun x hx' hrd => ?_, fun x hx' hrd => ?_, h.cov.trans hTR, fun x hx' hrd => ?_,
    h.fr.mono (t := u) (by rw [hsh]) (fun r hr => ⟨(hlive r).mp hr, (hO r ((hlive r).mp hr).1).2.1⟩), fun x hx' => ?_,
    fun a b hab => h.btaut a b (by unfold DBin watchesOf at hab ⊢; rw [hwt] at hab; exact hab),
    h.rclr.mono (fun x hx => ⟨(hlive x).mp hx, by rw [hua]; exact hrs x ((hlive x).mp hx).1⟩)⟩
  · rw [hv] at hl
    have hw' : w ∈ (t.watchesOf l).data.toList := by unfold watchesOf at hw ⊢; rw [← hwt]; exact hw
    obtain ⟨o1, o2, o3⟩ := h.occ l hl w hw' hb
    obtain ⟨k1, k2, k3, -⟩ := hO _ o1
    exact ⟨by rw [hrefs]; exact o1, by rw [k2]; exact o2,
      o3.imp (fun f hg => by rw [k3]; exact f (by rw [← k1]; exact hg))⟩
  · have hx := (hlive x).mp hx'
    obtain ⟨-, -, k3, k4⟩ := hO x hx.1
    obtain ⟨a1, a2, a3⟩ := h.live x hx
    exact ⟨by rw [k4]; exact a1, by rw [k3]; exact a2, fun y hy => by
      rw [k3] at hy; unfold ValidLit; rw [hv]; exact a3 y hy⟩
  · have hx := (hlive x).mp hx'
    rw [(hO x hx.1).2.2.1]; exact h.db x hx
  · have hx := (hlive x).mp hx'
    obtain ⟨-, k2, k3, -⟩ := hO x hx.1
    rw [k3] at hy; rw [k2] at hrd; rw [hfl, hasg]; exact h.act x hx hrd y hy
  · have hx := (hlive x).mp hx'
    rw [(hO x hx.1).2.2.1] at hy; rw [hfl, hasg]; exact h.ract x hx y hy
  · have hx := (hlive x).mp hx'
    obtain ⟨-, k2, k3, -⟩ := hO x hx.1
    rw [k3] at hy; rw [k2] at hrd; unfold watchesOf; rw [hwt]; exact h.conn e x hx hrd y hy
  · have hx := (hlive x).mp hx'
    obtain ⟨-, k2, k3, -⟩ := hO x hx.1
    rw [k2] at hrd
    exact DGood.congr hasg k3 (h.good x hx hrd)
  · have hx := (hlive x).mp hx'
    obtain ⟨-, k2, k3, k4⟩ := hO x hx.1
    rw [k2] at hrd
    have h3' := (h.live x hx).1
    have hlits : u.arena.litsL x = t.arena.litsL x := by
      rw [← clauseL_eq_litsL, ← clauseL_eq_litsL]; exact k3
    have e0 : u.arena.lit x 0 = t.arena.lit x 0 := lit_eq_of_litsL_eq hlits (by rw [k4]; omega)
    have e1 : u.arena.lit x 1 = t.arena.lit x 1 := lit_eq_of_litsL_eq hlits (by rw [k4]; omega)
    have hFF : ∀ y, FF u y ↔ FF t y := fun y => by unfold FF; rw [hF, hTr]
    rcases h.red x hx hrd with ⟨y, hy, hyt⟩ | hnff
    · exact Or.inl ⟨y, by rw [k3]; exact hy, (hT y).mpr hyt⟩
    · right
      rw [e0, e1, hFF, hFF]; exact hnff
  · exact h.li.mono (t := u) (by rw [hsh]) (fun r hr => ⟨(hlive r).mp hr, (hO r ((hlive r).mp hr).1).2.1⟩) x hx' hrd
  · have hx := (hlive x).mp hx'
    rw [(hO x hx.1).2.2.1]; exact h.taut x hx

/-- An implied clause keeps being implied without its false literals. -/
theorem DI.implied_subS {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool}
    (h : DI Φ S P conn t sb) {c c' : List Lit} (hi : Implied Φ c) (hs : ∀ y ∈ c, y ∉ c' → t.IsFalse y) :
    Implied Φ c' := by
  intro β hβ
  obtain ⟨x, hx, hv⟩ := hi β hβ
  by_cases e : x ∈ c'
  · exact ⟨x, e, hv⟩
  · exfalso
    obtain ⟨z, hz, hv'⟩ := h.notImplied (hs x hx e) β hβ
    simp at hz; subst hz; rw [litVal_NOT, hv] at hv'; simp at hv'

/-- A watched large clause is an irredundant clause of the arena. -/
theorem DI.envWatched {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool}
    (h : DI Φ S P conn t sb) {r : Ref} (hw : EnvWatched t r) : r ∈ t.refsL ∧ t.arena.redundant r = false := by
  obtain ⟨l, hl, w, hw', hb, rfl⟩ := hw
  exact ⟨(h.occ l hl w hw' hb).1, (h.occ l hl w hw' hb).2.1⟩

/-- Setting the `swept` bit keeps the clauses. -/
theorem setSwept_same {a : Arena} (hl : a.Layout) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards) :
    Arena.Same a (a.setSwept r true) := by
  show Arena.Same a (a.setWord0 r (a.word0 r ||| ClauseHeader.sweptBit))
  apply Arena.setWord0_same hl hr
  generalize a.word0 r = w
  simp only [Arena.keyMask, ClauseHeader.sweptBit, ClauseHeader.garbageBit, ClauseHeader.redundantBit,
    ClauseHeader.shrunkenBit]
  bv_k

/-- Setting the `swept` bit keeps the reason bits. -/
theorem setSwept_reason (a : Arena) (r x : Ref) : (a.setSwept r true).reason x = a.reason x :=
  Arena.setFlag_reason a r (by simp only [ClauseHeader.sweptBit, ClauseHeader.reasonBit]; decide) true x

end Frame

/-! ### Frames of the round invariant -/

section RFrame
variable {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop}

/-- The round invariant holds for a solver with the same values, trail, watches and marks, the same
  active variables and clauses, and fewer live clauses, if it is in dense mode and the environment
  can be exported. -/
theorem SwRI.frame {t u : Solver} (h : SwRI Φ S t0 N t) (hD : DI Φ S u.propagate true u false) (hE : EnvOK u)
    (hasg : u.asg = t.asg) (hw : u.watches = t.watches) (hv : u.vars = t.vars) (hp : u.propagate = t.propagate)
    (hm : u.marks = t.marks) (hact : actF u.flags = actF t.flags) (hrefs : u.refsL = t.refsL)
    (hg : ∀ x ∈ t.refsL, u.arena.garbage x = false → t.arena.garbage x = false)
    (hcl : ∀ x ∈ t.refsL, u.clauseL x = t.clauseL x) : SwRI Φ S t0 N u := by
  have hW : ∀ l, u.watchesOf l = t.watchesOf l := fun l => by unfold watchesOf; rw [hw]
  have hT : ∀ y, u.IsTrue y ↔ t.IsTrue y := fun y => by unfold IsTrue; rw [hasg]
  have hF : ∀ y, u.IsFalse y ↔ t.IsFalse y := fun y => by unfold IsFalse; rw [hasg]
  have hTr : u.trailL = t.trailL := by unfold trailL; rw [hasg]
  have hN : ∀ v, nvF u.flags u.asg v = nvF t.flags t.asg v := fun v => by unfold nvF; rw [hact, hasg]
  have hocc : ∀ (l : Lit), l.toNat < 2 * u.vars.toNat → ∀ w ∈ (u.watchesOf l).data.toList,
      watchIsBinary w = false → watchRef w ∈ t.refsL := fun l hl w hw' hb => by
    rw [hv] at hl; rw [hW] at hw'; exact (h.di.occ l hl w hw' hb).1
  refine ⟨hD, hE, ?_, ?_, ?_, ?_, hp.trans h.prop, ?_, ?_, ?_, ?_, hv.trans h.vars⟩
  · intro r hr x hx
    have hr' : r ∈ t.refsL := by rw [← hrefs]; exact hr.1
    rw [hcl r hr'] at hx; rw [hN]
    exact h.nv r ⟨hr', hg r hr' hr.2⟩ x hx
  · intro j; rw [hm]; exact h.marks j
  · intro l hl w hw' hb hgw
    have hx := hocc l hl w hw' hb
    rw [hv] at hl; rw [hW] at hw'
    rw [hcl _ hx, hF]
    exact h.stale l hl w hw' hb (hg _ hx hgw)
  · intro l hl hf hn
    have hsub : ((u.watchesOf l).data.toList.filter (fun w => !watchIsBinary w && !u.arena.garbage (watchRef w))).Sublist
        ((t.watchesOf l).data.toList.filter (fun w => !watchIsBinary w && !t.arena.garbage (watchRef w))) := by
      have hmono : ∀ w ∈ (u.watchesOf l).data.toList, (!watchIsBinary w && !u.arena.garbage (watchRef w)) = true →
          (!watchIsBinary w && !t.arena.garbage (watchRef w)) = true := by
        intro w hw' hp'
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp' ⊢
        exact ⟨hp'.1, hg _ (hocc l hl w hw' hp'.1) hp'.2⟩
      rw [← hW]
      generalize (u.watchesOf l).data.toList = L at hmono
      induction L with
      | nil => exact List.Sublist.slnil
      | cons w L ih =>
        have ih' := ih (fun w' hw' => hmono w' (List.mem_cons_of_mem _ hw'))
        by_cases hpw : (!watchIsBinary w && !u.arena.garbage (watchRef w)) = true
        · have hq := hmono w (List.mem_cons_self ..) hpw
          simp only [List.filter_cons, hpw, hq, ite_true]
          exact ih'.cons_cons _
        · simp only [List.filter_cons, hpw, Bool.false_eq_true, ite_false]
          split
          · exact ih'.cons _
          · exact ih'
    rw [hv] at hl
    exact (h.uniq l hl (fun e => hf ((hF l).mpr e)) hn).sublist hsub
  · obtain ⟨L, hL⟩ := h.trail; exact ⟨L, by rw [hTr]; exact hL⟩
  · intro x hx
    rw [hTr]; exact h.tnew x ((hT x).mp hx)
  · intro x hx; exact (hT x).mpr (h.tmono x hx)
  · intro v hv'; rw [hN]; exact h.nsame v hv'

/-- Changing the random generator keeps the round invariant. -/
theorem SwRI.random {t : Solver} (h : SwRI Φ S t0 N t) (g : Generator) : SwRI Φ S t0 N { t with random := g } :=
  h.frame (h.di.random g) (h.env.frame rfl rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl)) rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ hg => hg) (fun _ _ => rfl)

/-- Setting the `swept` bit of a watched clause keeps the round invariant. -/
theorem SwRI.swept {t : Solver} (h : SwRI Φ S t0 N t) {r : Ref} (hw : EnvWatched t r) :
    SwRI Φ S t0 N { t with arena := t.arena.setSwept r true } ∧
      ({ t with arena := t.arena.setSwept r true } : Solver).refsL = t.refsL := by
  have hr := (h.di.envWatched hw).1
  have hS := setSwept_same h.di.lay hr
  have hrs := setSwept_reason t.arena r
  have hE := h.env.swept hw true
  generalize t.arena.setSwept r true = A at hS hE hrs ⊢
  have hrefs : ({ t with arena := A } : Solver).refsL = t.refsL := hS.chain
  have hD := h.di.arenaHdrS (hS.layout h.di.lay) hS.chain
    (fun x hx => ⟨hS.size x hx, hS.lits x hx, (hS.flags hx).1, (hS.flags hx).2.1⟩) (fun x _ => hrs x)
  refine ⟨h.frame hD hE rfl rfl rfl rfl rfl rfl hrefs (fun x hx hg => ?_) (fun x hx => ?_), hrefs⟩
  · rw [← (hS.flags hx).1]; exact hg
  · rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact hS.lits x hx

/-- Marking a satisfied watched clause as garbage keeps the round invariant. -/
theorem SwRI.garbage {t : Solver} (h : SwRI Φ S t0 N t) {r : Ref} (hw : EnvWatched t r)
    (hsat : ∃ y ∈ t.clauseL r, t.IsTrue y) :
    SwRI Φ S t0 N (t.markClauseAsGarbage r) ∧ (t.markClauseAsGarbage r).refsL = t.refsL := by
  have hr := (h.di.envWatched hw).1
  have hlay := h.di.lay
  obtain ⟨-, m2, m3, m4⟩ := markClauseAsGarbage_lf t r
  obtain ⟨G, -, -⟩ := setGarbage_gset hlay hr
  have hrefs : (t.markClauseAsGarbage r).refsL = t.refsL := by
    unfold refsL; rw [m2]; exact G.chain hlay
  have hD := h.di.garbageSat hr hsat
  rw [← mcg_prop' t r] at hD
  refine ⟨h.frame hD (h.env.garbage hw) (mcg_asg t r) m3 (mcg_vars t r) (mcg_prop' t r)
    (by rw [markClauseAsGarbage_shape]) m4 hrefs (fun x hx hg => ?_) (fun x hx => ?_), hrefs⟩
  · cases e : t.arena.garbage x
    · rfl
    · rw [mcg_garbage_mono hlay hr hx (Or.inl e)] at hg; cases hg
  · rw [clauseL_eq_litsL, clauseL_eq_litsL, m2, (G.size hlay hx).2.2]

/-- `mark_clause_as_garbage` keeps `outOfResources` and `inconsistent`. -/
theorem mcg_outOfResources (t : Solver) (r : Ref) : (t.markClauseAsGarbage r).outOfResources = t.outOfResources := by
  rw [markClauseAsGarbage_shape]

theorem mcg_inconsistent (t : Solver) (r : Ref) : (t.markClauseAsGarbage r).inconsistent = t.inconsistent := by
  rw [markClauseAsGarbage_shape]

/-- The variables of the literals of a live clause of a solver of the round are active or assigned at
  the start of the round. -/
theorem SwRI.pv_of {t : Solver} (h : SwRI Φ S t0 N t) {x : Lit} (hx : t.ValidLit x)
    (hn : nvF t.flags t.asg (IDX x).toNat = false) : PV t0 (x.toNat / 2) := by
  rw [← sw_IDX_toNat]
  have hlt : (IDX x).toNat < t0.vars.toNat := by rw [← h.vars]; exact hx
  exact ⟨hlt, by rw [← h.nsame _ hlt]; exact hn⟩

end RFrame

/-! ### The literals of a watched clause -/

/-- The literal loop of `sweep_reference` stops (`none`) only at a true literal. -/
theorem refLits_none {s : Solver} (hc : s.Core) (c : Ref) : ∀ (i : Nat) (clause : Array Lit),
    sweepEnvReferenceLits s c i clause = none → ∃ y ∈ s.clauseL c, s.IsTrue y := by
  intro i
  induction h : (s.arena.size c).toNat - i generalizing i with
  | zero =>
    intro clause e
    rw [sweepEnvReferenceLits, ite_eq_right (by omega)] at e
    cases e
  | succ n ih =>
    intro clause e
    have hi : i < (s.arena.size c).toNat := by omega
    rw [sweepEnvReferenceLits, ite_eq_left hi] at e
    dsimp only at e
    split at e
    · rename_i hp
      exact ⟨_, lit_mem_clauseL' hi, (vPos_value hc _).mp hp⟩
    · split at e
      · exact ih (i + 1) (by omega) clause e
      · exact ih (i + 1) (by omega) _ e

/-- The literals of the clause from position `i` that `sweep_reference` does not copy are false. -/
theorem refLits_cover (s : Solver) (c : Ref) : ∀ (i : Nat) (clause out : Array Lit),
    sweepEnvReferenceLits s c i clause = some out → ∀ j, i ≤ j → j < (s.arena.size c).toNat →
      s.arena.lit c j ∈ out.toList ∨ vNeg (s.value (s.arena.lit c j)) = true := by
  intro i
  induction h : (s.arena.size c).toNat - i generalizing i with
  | zero => intro clause out _ j hj1 hj2; omega
  | succ n ih =>
    intro clause out e j hj1 hj2
    have hi : i < (s.arena.size c).toNat := by omega
    rw [sweepEnvReferenceLits, ite_eq_left hi] at e
    dsimp only at e
    split at e
    · cases e
    · split at e
      · rename_i hn
        by_cases hj : j = i
        · rw [hj]; exact Or.inr hn
        · exact ih (i + 1) (by omega) clause out e j (by omega) hj2
      · by_cases hj : j = i
        · rw [hj]; left
          obtain ⟨L, -, eL⟩ := refLits_sub s c (i + 1) _ out e
          rw [eL]; simp
        · exact ih (i + 1) (by omega) _ out e j (by omega) hj2

/-- The literals copied by `sweep_reference` are literals of the clause. -/
theorem refLits_mem (s : Solver) (c : Ref) {out : Array Lit} (e : sweepEnvReferenceLits s c 0 #[] = some out) :
    ∀ x ∈ out.toList, x ∈ s.clauseL c := by
  obtain ⟨L, hL, eL⟩ := refLits_sub s c 0 #[] out e
  simp only [Nat.sub_zero] at hL
  rw [← List.range_eq_range'] at hL
  intro x hx
  rw [eL] at hx
  simp only [List.nil_append] at hx
  exact hL.subset hx

/-- `add_literal_to_environment` keeps the swept clauses. -/
theorem addLits_refs (d : UInt32) (clause : Array Lit) (sw : Sweeper) :
    (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw).refs = sw.refs := by
  rw [← Array.foldl_toList]
  generalize clause.toList = L
  induction L generalizing sw with
  | nil => rfl
  | cons y L ih =>
    simp only [List.foldl_cons]
    rw [ih]
    unfold addLiteralToEnvironment; dsimp only; split
    · rfl
    · split <;> rfl

/-! ### The invariant of the environment -/

/-- The closure of the kitten invariant `Q` under the clauses of the environment: implied clauses
  whose variables are active or assigned at the start `t0` of the round. -/
def EnvQOK (Φ : (Nat → Bool) → Prop) (t0 : Solver) (Q : Kitten → Prop) : Prop :=
  ∀ (k : Kitten), Kitten.SKn 0 k → k.status = 0 → Q k → ∀ (elits : Array UInt32)
    (hd : Kitten.DistinctVars elits Kitten.INVALID) (hb : Kitten.ExtLitsOK elits Kitten.INVALID),
    Implied Φ elits.toList → (∀ x ∈ elits.toList, PV t0 (x.toNat / 2)) → Q (k.kittenClause elits hd hb)

/-- The invariant of the environment: the round invariant of the consistent solver, the kitten
  invariant, `PV` of the variables of the sweeper, and the swept clauses are clauses of the arena. -/
structure EnvI (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (t0 : Solver) (N : Lit → Prop) (Q : Kitten → Prop)
    {V : Nat} (e : EnvSt V) : Prop where
  ri : SwRI Φ S t0 N e.s
  inc : e.s.inconsistent = false
  q : Q e.k.1
  pv : ∀ idx ∈ e.sw.vars.toList, PV t0 idx.toNat
  refs : ∀ r ∈ e.sw.refs.toList, r ∈ e.s.refsL

section Env
variable {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} {Q : Kitten → Prop} {V : Nat}

theorem EnvI.congr {e e' : EnvSt V} (h : EnvI Φ S t0 N Q e) (hs : e'.s = e.s) (hk : e'.k.1 = e.k.1)
    (hv : e'.sw.vars = e.sw.vars) (hr : e'.sw.refs = e.sw.refs) : EnvI Φ S t0 N Q e' :=
  ⟨by rw [hs]; exact h.ri, by rw [hs]; exact h.inc, by rw [hk]; exact h.q, by rw [hv]; exact h.pv,
    by rw [hr, hs]; exact h.refs⟩

/-- `sweep_clause` keeps the invariant for an implied clause whose variables are active or assigned
  at the start of the round. -/
theorem EnvI.clause (hQ : EnvQOK Φ t0 Q) {e : EnvSt V} (h : EnvI Φ S t0 N Q e) (depth : UInt32)
    (hdp : depth.toNat < 2 ^ 31) (clause : Array Lit) (himp : Implied Φ clause.toList)
    (hpv : ∀ x ∈ clause.toList, PV t0 (x.toNat / 2)) (hl : ∀ l ∈ clause.toList, l.toNat < 2 * V)
    (hd : Kitten.DistinctVars clause Kitten.INVALID) (hb : Kitten.ExtLitsOK clause Kitten.INVALID) :
    EnvI Φ S t0 N Q (sweepEnvClause e depth hdp clause hl hd hb).1 ∧
      (sweepEnvClause e depth hdp clause hl hd hb).1.s = e.s := by
  have hf := addLits_fields depth clause e.sw
  have hrf := addLits_refs depth clause e.sw
  refine ⟨⟨h.ri, h.inc, hQ e.k.1 e.k.2 e.k0 h.q clause hd hb himp hpv, fun x hx => ?_, fun r hr => ?_⟩, rfl⟩
  · rcases hf.2.2.2 x hx with h1 | ⟨l, hl', rfl⟩
    · exact h.pv x h1
    · rw [sw_IDX_toNat]; exact hpv l hl'
  · have hr' : r ∈ e.sw.refs.toList := by rw [← hrf]; exact hr
    exact h.refs r hr'

/-- `sweep_binary` keeps the invariant. -/
theorem EnvI.binary (hQ : EnvQOK Φ t0 Q) {e : EnvSt V} (h : EnvI Φ S t0 N Q e) (depth : UInt32)
    (hdp : depth.toNat < 2 ^ 31) (lit other : Lit) (hb : DBin e.s lit other) (hl : lit.toNat < 2 * V)
    (ho : other.toNat < 2 * V) (hv : other / 2 ≠ lit / 2) :
    EnvI Φ S t0 N Q (sweepEnvBinary e depth hdp lit other hl ho hv).1 ∧
      (sweepEnvBinary e depth hdp lit other hl ho hv).1.s = e.s := by
  obtain ⟨-, hva, hvb, -, himp, hna, hnb⟩ := h.ri.di.dbin hb
  have hpv : ∀ x ∈ (#[lit, other] : Array Lit).toList, PV t0 (x.toNat / 2) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h.ri.pv_of hva hna
    · exact h.ri.pv_of hvb hnb
  unfold sweepEnvBinary
  dsimp only
  split
  · exact ⟨h.congr rfl rfl rfl rfl, rfl⟩
  split
  · exact ⟨h.congr rfl rfl rfl rfl, rfl⟩
  split
  · exact ⟨h.congr rfl rfl rfl rfl, rfl⟩
  split
  · exact ⟨h.congr rfl rfl rfl rfl, rfl⟩
  dsimp only
  refine EnvI.clause hQ ?_ depth hdp _ himp hpv _ _ _
  exact h.congr rfl rfl rfl rfl

/-- `sweep_reference` keeps the invariant. -/
theorem EnvI.reference (hQ : EnvQOK Φ t0 Q) {e : EnvSt V} (h : EnvI Φ S t0 N Q e) (depth : UInt32)
    (hdp : depth.toNat < 2 ^ 31) (ref : Ref) (hw : EnvWatched e.s ref) :
    EnvI Φ S t0 N Q (sweepEnvReference e depth hdp ref hw).1 ∧
      (sweepEnvReference e depth hdp ref hw).1.s.outOfResources = e.s.outOfResources := by
  have D := h.ri.di
  obtain ⟨hr, hred⟩ := D.envWatched hw
  unfold sweepEnvReference
  split
  · exact ⟨h, rfl⟩
  split
  · exact ⟨h, rfl⟩
  rename_i hg
  have hlive : e.s.LiveRef ref := ⟨hr, by simpa using hg⟩
  split
  · rename_i heq
    obtain ⟨R, hrefs⟩ := h.ri.garbage hw (refLits_none D.core ref 0 #[] heq)
    exact ⟨⟨R, by rw [mcg_inconsistent]; exact h.inc, h.q, h.pv, fun r hr' => by rw [hrefs]; exact h.refs r hr'⟩,
      mcg_outOfResources _ _⟩
  · rename_i clause heq
    have hcov := refLits_cover e.s ref 0 #[] clause heq
    have hmem := refLits_mem e.s ref heq
    have himp : Implied Φ clause.toList := D.implied_subS (D.db ref hlive) (fun y hy hny => by
      unfold clauseL at hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      rcases hcov j (Nat.zero_le _) (List.mem_range.mp hj) with h1 | h1
      · exact absurd h1 hny
      · exact (vNeg_value D.core _).mp h1)
    have hpv : ∀ x ∈ clause.toList, PV t0 (x.toNat / 2) := fun x hx =>
      h.ri.pv_of ((D.live ref hlive).2.2 x (hmem x hx)) (D.act ref hlive hred x (hmem x hx))
    obtain ⟨R, hrefs⟩ := h.ri.swept hw
    dsimp only
    refine (fun H => ⟨H.1, by rw [H.2]⟩) (EnvI.clause hQ ?_ depth hdp _ himp hpv _ _ _)
    refine ⟨R, h.inc, h.q, h.pv, fun r hr' => ?_⟩
    rw [hrefs]
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hr'
    rcases hr' with hr' | rfl
    · exact h.refs r hr'
    · exact hr

/-- One watch of the watch loop keeps the invariant. -/
theorem EnvI.watch (hQ : EnvQOK Φ t0 Q) {e : EnvSt V} (h : EnvI Φ S t0 N Q e) (depth : UInt32)
    (hdp : depth.toNat < 2 ^ 31) (lit : Lit) (hl : lit.toNat < 2 * V) (w : UInt32)
    (hmem : w ∈ (e.s.watchesOf lit).data.toList) (hl' : lit.toNat < 2 * e.s.vars.toNat) :
    let r := if hb : watchIsBinary w then
        sweepEnvBinary e depth hdp lit (watchLit w) hl (e.vars ▸ (e.env.bin lit hl' w hmem hb).1)
          (e.env.bin lit hl' w hmem hb).2
      else sweepEnvReference e depth hdp (watchRef w) ⟨lit, hl', w, hmem, by simpa using hb, rfl⟩
    EnvI Φ S t0 N Q r.1 ∧ r.1.s.outOfResources = e.s.outOfResources := by
  intro r
  dsimp only [r]
  split
  · rename_i hb
    obtain ⟨H1, H2⟩ := EnvI.binary hQ h depth hdp lit (watchLit w) ⟨w, hmem, hb, rfl⟩ hl _ _
    exact ⟨H1, by rw [H2]⟩
  · exact EnvI.reference hQ h depth hdp _ _

/-- The watch loop of `sweep_variable` keeps the invariant. -/
theorem EnvI.watchLoop (hQ : EnvQOK Φ t0 Q) (depth : UInt32) (hdp : depth.toNat < 2 ^ 31) (lit : Lit)
    (hl : lit.toNat < 2 * V) (ws : WVec) (i : Nat) (e : EnvSt V) (hws : ws = e.s.watchesOf lit)
    (h : EnvI Φ S t0 N Q e) :
    EnvI Φ S t0 N Q (envWatchLoop depth hdp lit hl ws i e hws).1.2 ∧
      (envWatchLoop depth hdp lit hl ws i e hws).1.2.s.outOfResources = e.s.outOfResources := by
  fun_induction envWatchLoop depth hdp lit hl ws i e hws with
  | case1 i e hws hi w hmem hl' r hge =>
    have hR : EnvI Φ S t0 N Q r.val ∧ r.val.s.outOfResources = e.s.outOfResources := EnvI.watch hQ h depth hdp lit hl w hmem hl'
    exact hR
  | case2 i e hws hi w hmem hl' r hge r2 ih2 ih1 =>
    have hR : EnvI Φ S t0 N Q r.val ∧ r.val.s.outOfResources = e.s.outOfResources := EnvI.watch hQ h depth hdp lit hl w hmem hl'
    exact ⟨(ih2 hR.1).1, (ih2 hR.1).2.trans hR.2⟩
  | case3 i e hws hi => exact ⟨h, rfl⟩

/-- The loop over the two literals of a variable keeps the invariant. -/
theorem EnvI.variable (hQ : EnvQOK Φ t0 Q) (depth : UInt32) (hdp : depth.toNat < 2 ^ 31) (idx : UInt32)
    (hi : idx.toNat < V) (e : EnvSt V) (h : EnvI Φ S t0 N Q e) :
    EnvI Φ S t0 N Q (envVariable depth hdp idx hi e).1.2 ∧
      (envVariable depth hdp idx hi e).1.2.s.outOfResources = e.s.outOfResources := by
  unfold envVariable
  dsimp only
  have R := EnvI.watchLoop hQ depth hdp _ (by rw [sw_LIT_toNat idx (by have := e.vars ▸ e.env.vars; omega)]; omega)
    (e.s.watchesOf (LIT idx)) 0 e rfl h
  split
  · exact R
  · have R2 := EnvI.watchLoop hQ depth hdp (LIT idx + 1) (by
      rw [UInt32.toNat_add, sw_LIT_toNat idx (by have := e.vars ▸ e.env.vars; omega)]
      simp only [UInt32.toNat_one]
      have := e.vars ▸ e.env.vars
      omega) _ 0 _ rfl R.1
    exact ⟨R2.1, R2.2.trans R.2⟩

/-- The random swap keeps the invariant. -/
theorem EnvI.randomSwap (expand : Nat) (choices : UInt32) (e : EnvSt V) (h : EnvI Φ S t0 N Q e) :
    EnvI Φ S t0 N Q (envRandomSwap expand choices e).1 ∧
      (envRandomSwap expand choices e).1.s.outOfResources = e.s.outOfResources := by
  unfold envRandomSwap
  split
  · dsimp only
    split
    · exact ⟨⟨h.ri.random _, h.inc, h.q, fun x hx => h.pv x (mem_swapIfInBounds hx), h.refs⟩, rfl⟩
    · exact ⟨⟨h.ri.random _, h.inc, h.q, h.pv, h.refs⟩, rfl⟩
  · exact ⟨h, rfl⟩

/-- The environment loop keeps the invariant. -/
theorem EnvI.loop (hQ : EnvQOK Φ t0 Q) (expand next : Nat) (depth : UInt32) (hd : depth.toNat < 2 ^ 31)
    (e : EnvSt V) (he : expand ≤ next ∧ next ≤ e.sw.vars.size) (h : EnvI Φ S t0 N Q e) :
    EnvI Φ S t0 N Q (envLoop expand next depth hd e he).1 ∧
      (envLoop expand next depth hd e he).1.s.outOfResources = e.s.outOfResources := by
  fun_induction envLoop expand next depth hd e he with
  | case1 => exact ⟨h, rfl⟩
  | case2 => exact ⟨h, rfl⟩
  | case3 => exact ⟨h, rfl⟩
  | case4 expand next depth hd e he _ _ _ next' depth' hd' choices r hlt idx hi r2 hle _ =>
    have R := EnvI.randomSwap expand choices e h
    have R2 := EnvI.variable hQ depth' hd' idx hi r.val R.1
    exact ⟨R2.1, R2.2.trans R.2⟩
  | case5 expand next depth hd e he _ _ _ next' depth' hd' choices r hlt idx hi r2 hle _ r3 ih2 ih1 =>
    have R := EnvI.randomSwap expand choices e h
    have R2 := EnvI.variable hQ depth' hd' idx hi r.val R.1
    have R3 := ih2 R2.1
    exact ⟨R3.1, R3.2.trans (R2.2.trans R.2)⟩

end Env

/-- The environment loop keeps the round invariant, the kitten invariant `Q` and `PV` of the
  variables of the sweeper, and the swept clauses are clauses of the arena. -/
theorem envLoop_rs {V : Nat} {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} (Q : Kitten → Prop)
    (hQ : ∀ (k : Kitten), Kitten.SKn 0 k → k.status = 0 → Q k → ∀ (elits : Array UInt32)
      (hd : Kitten.DistinctVars elits Kitten.INVALID) (hb : Kitten.ExtLitsOK elits Kitten.INVALID),
      Implied Φ elits.toList → (∀ x ∈ elits.toList, PV t0 (x.toNat / 2)) → Q (k.kittenClause elits hd hb))
    (expand next : Nat) (depth : UInt32) (hd : depth.toNat < 2 ^ 31) (e : EnvSt V)
    (h : expand ≤ next ∧ next ≤ e.sw.vars.size)
    (hs : SwRS Φ S t0 N e.s) (hc : e.s.inconsistent = false) (hk : Q e.k.1)
    (hv : ∀ idx ∈ e.sw.vars.toList, PV t0 idx.toNat)
    (hr : ∀ r ∈ e.sw.refs.toList, r ∈ e.s.refsL) :
    SwRS Φ S t0 N (envLoop expand next depth hd e h).1.s ∧ Q (envLoop expand next depth hd e h).1.k.1 ∧
      (∀ idx ∈ (envLoop expand next depth hd e h).1.sw.vars.toList, PV t0 idx.toNat) ∧
      (∀ r ∈ (envLoop expand next depth hd e h).1.sw.refs.toList, r ∈ (envLoop expand next depth hd e h).1.s.refsL) ∧
      (envLoop expand next depth hd e h).1.s.outOfResources = e.s.outOfResources := by
  obtain ⟨R, hn⟩ := EnvI.loop hQ expand next depth hd e h ⟨hs.2 hc, hc, hk, hv, hr⟩
  exact ⟨⟨fun e' => absurd e' (by rw [R.inc]; decide), fun _ => R.ri⟩, R.q, R.pv, R.refs, hn⟩

end Solver
end LeanKissat
