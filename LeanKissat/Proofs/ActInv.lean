import LeanKissat.Proofs.Units

/-!
# The activity invariant of the solver

`ActInv s`: the activity invariant `ActF`, the database literals are not never-activated, the
decision structures (`DecF`) and the external units (`UnitsOK`).
-/

namespace LeanKissat
namespace Solver

/-- The literals on the extension stack whose variables are not eliminated are not
  never-activated. -/
def ExtAct (s : Solver) : Prop :=
  ∀ x ∈ s.extend.toList, s.Imported x.lit.natAbs → (IDX (s.importLit.get! x.lit.natAbs)).toNat < s.vars.toNat →
    nvF s.flags s.asg (IDX (s.importLit.get! x.lit.natAbs)).toNat = false

theorem ExtAct.of_nv' {s t : Solver} (h : ExtAct s) (h5 : t.extend = s.extend) (h2 : t.importLit = s.importLit)
    (h3 : t.importBits = s.importBits) (hv : t.vars = s.vars)
    (hN : ∀ v, v < s.vars.toNat → nvF t.flags t.asg v = nvF s.flags s.asg v) : ExtAct t := by
  intro x hx hi hlt
  rw [h5] at hx; rw [hv] at hlt
  have hi' : s.Imported x.lit.natAbs := by unfold Imported at *; rw [← h3]; exact hi
  rw [h2] at hlt ⊢
  rw [hN _ hlt]; exact h x hx hi' hlt

theorem ExtAct.of_nv {s t : Solver} (h : ExtAct s) (hk : unitsKey t = unitsKey s) (hv : t.vars = s.vars)
    (hN : ∀ v, v < s.vars.toNat → nvF t.flags t.asg v = nvF s.flags s.asg v) : ExtAct t := by
  obtain ⟨-, h2, h3, -, h5⟩ := unitsKey_parts hk
  exact h.of_nv' h5 h2 h3 hv hN

/-- The activity invariant of the solver. -/
structure ActInv (s : Solver) : Prop where
  core : ActF s.flags s.asg s.vars.toNat
  db : DBAct s
  dec : DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable
  units : UnitsOK s
  ext : ExtAct s

theorem DBAct.of_key {s t : Solver} (hk : actKey t = actKey s) (h : DBAct s) : DBAct t := by
  obtain ⟨hf, hv, -, -, hn, -, -, -, hd⟩ := actKey_parts hk
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [hv]
  have hN : nvF t.flags t.asg = nvF s.flags s.asg := by funext v; unfold nvF; rw [hf, hA]
  intro c hc x hx hxv
  rw [hN]; rw [hn] at hxv; exact h c ((hd c).mp hc) x hx hxv

theorem ActInv.of_key {s t : Solver} (hk : actKey t = actKey s) (h : ActInv s) : ActInv t := by
  obtain ⟨hf, hv, -, -, hn, -, -, -, -⟩ := actKey_parts hk
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [hv]
  exact ⟨(ActF.of_key hk h.core).1, h.db.of_key hk, DecF.of_key hk h.dec, h.units.of_key hk,
    h.ext.of_nv (actKey_ukey hk) hn (fun v _ => by unfold nvF; rw [hf, hA])⟩

theorem ActInv.of_eq {s t : Solver} (hf : actF t.flags = actF s.flags) (ha : t.asg = s.asg)
    (hv : t.vars = s.vars) (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable)
    (hd : ∀ c, t.InDB c ↔ s.InDB c) (hx : fxS t.flags = fxS s.flags) (hk : unitsKey t = unitsKey s)
    (h : ActInv s) : ActInv t :=
  h.of_key (actKey_of_asg hf ha hv hq hh hs hd hx hk)

theorem inDB_of_eq {s t : Solver} (hw : t.watches = s.watches) (ha : t.arena = s.arena) (c : List Lit) :
    t.InDB c ↔ s.InDB c := by
  unfold InDB LiveRef refsL clauseL BinWatched entries watchesOf; rw [hw, ha]

theorem assign_parts (W : Solver) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32) :
    (W.assign probing k bb x rr).queue = (if k == 0 then W.markFixedLiteral x else W).queue ∧
    (W.assign probing k bb x rr).scores = (if k == 0 then W.markFixedLiteral x else W).scores ∧
    (W.assign probing k bb x rr).stable = (if k == 0 then W.markFixedLiteral x else W).stable := by
  unfold assign; split <;> exact ⟨rfl, rfl, rfl⟩

/-- `Solver.assign` of an unassigned valid literal whose variable is not never-activated. -/
theorem ActInv.assign {W : Solver} (h : ActInv W) (hc : W.Core) {x : Lit} (hx : W.ValidLit x)
    (hun : ¬ W.IsTrue x ∧ ¬ W.IsFalse x) (hN : nvF W.flags W.asg (IDX x).toNat = false)
    (probing : Bool) (k : UInt32) (bb : Bool) (rr : UInt32) : ActInv (W.assign probing k bb x rr) := by
  obtain ⟨c1, c2⟩ := actF_solverAssign h.core hc hx hun hN probing k bb rr
  have hv : (W.assign probing k bb x rr).vars = W.vars := assign_vars W probing k bb x rr
  have hdb : ∀ c, (W.assign probing k bb x rr).InDB c ↔ W.InDB c :=
    inDB_of_eq (assign_watches W probing k bb x rr) (assign_arena W probing k bb x rr)
  have hsz := hc.sizes
  have h1 := validLit_lt hx
  have h2 := validLit_lt (validLit_not hx)
  have hd := DecF.assign (s := W) (a := W.asg) (n := W.vars.toNat) (x := x) h.dec hx hN
    (by unfold Sizes at hsz; omega) (by unfold Sizes at hsz; omega) (asgF_of_unassigned hc hun)
    (by have := h.core.fsize; have : (IDX x).toNat < W.vars.toNat := hx; omega) probing k bb rr
    (by rw [← assign_asg_eq, ← assign_flags_eq]; exact c2)
  obtain ⟨e1, e2, e3⟩ := assign_parts W probing k bb x rr
  rw [← assign_asg_eq, ← assign_flags_eq, ← e1, ← e2, ← e3] at hd
  obtain ⟨g1, g2, g3, -⟩ := assign_ext3 W probing k bb x rr
  refine ⟨by rw [hv]; exact c1, ?_, by rw [hv]; exact hd,
    h.units.assign hc hx hun (by have := h.core.fsize; omega) (h.core.elim_of_nv hx hN) probing k bb rr, ?_⟩
  · intro c hc' y hy hyv
    rw [hv] at hyv
    rw [c2 _ hyv]; exact h.db c ((hdb c).mp hc') y hy hyv
  · intro y hy hi hlt
    rw [g1] at hy; rw [g2, hv] at hlt; rw [g2]
    have hi' : W.Imported y.lit.natAbs := by unfold Imported at *; rw [← g3]; exact hi
    rw [c2 _ hlt]; exact h.ext y hy hi' hlt

/-- Changing the database: every clause is old or has active literals. -/
theorem ActInv.of_mem {s t : Solver} (h : ActInv s) (hf : actF t.flags = actF s.flags) (ha : t.asg = s.asg)
    (hv : t.vars = s.vars) (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable)
    (hx : fxS t.flags = fxS s.flags) (hk : unitsKey t = unitsKey s)
    (hdb : ∀ c, t.InDB c → ∀ x ∈ c, (∃ c', s.InDB c' ∧ x ∈ c') ∨ actF s.flags (IDX x).toNat = true) : ActInv t := by
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [ha]
  have hN : nvF t.flags t.asg = nvF s.flags s.asg := by funext v; unfold nvF; rw [hf, hA]
  refine ⟨?_, ?_, ?_, h.units.of_ukey hk hv hx (fun l hl => (rootTrue_congr ha l).mpr hl),
    h.ext.of_nv hk hv (fun v _ => by rw [hN])⟩
  · rw [ha, hv]; exact h.core.of_act hf (fxS_fxK hx) (fxS_size hx)
  · intro c hc x hx' hxv
    rw [hN]; rw [hv] at hxv
    rcases hdb c hc x hx' with ⟨c', hc', hx'⟩ | hc'
    · exact h.db c' hc' x hx' hxv
    · unfold nvF; rw [hc']; rfl
  · rw [hq, hh, hs, hv]
    exact h.dec.mono (fun v _ => by rw [hN]) (fun v _ g1 g2 => ⟨by rw [← hf]; exact g1, by rw [← hA]; exact g2⟩)
      (fun v _ => by rw [hf])

theorem ActInv.of_db {s t : Solver} (h : ActInv s) (hf : actF t.flags = actF s.flags) (ha : t.asg = s.asg)
    (hv : t.vars = s.vars) (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable)
    (hx : fxS t.flags = fxS s.flags) (hk : unitsKey t = unitsKey s)
    (hdb : ∀ c, t.InDB c → s.InDB c ∨ ∀ x ∈ c, actF s.flags (IDX x).toNat = true) : ActInv t :=
  h.of_mem hf ha hv hq hh hs hx hk (fun c hc x hx => (hdb c hc).elim (fun h' => Or.inl ⟨c, h', hx⟩)
    (fun h' => Or.inr (h' x hx)))

/-- A change of the decision heuristics (queue, scores, mode) that keeps the decision structures. -/
def DecStep (t s : Solver) : Prop :=
  ActF s.flags s.asg s.vars.toNat → DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable →
    DecF s.flags s.asg s.vars.toNat t.queue t.scores t.stable

theorem DecStep.of_eq {s t : Solver} (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable) :
    DecStep t s := fun _ h => by rw [hq, hh, hs]; exact h

theorem DecStep.trans {a b c : Solver} (h1 : DecStep a b) (h2 : DecStep b c) (hf : actF b.flags = actF c.flags)
    (ha : b.asg = c.asg) (hv : b.vars = c.vars) (hx : fxS b.flags = fxS c.flags) : DecStep a c := by
  intro hA hD
  have d2 := h2 hA hD
  rw [← ha, ← hv] at d2 hA
  have d1 := h1 (hA.of_act hf (fxS_fxK hx) (fxS_size hx)) (d2.of_act hf)
  rw [ha, hv] at d1
  exact d1.of_act hf.symm

/-- `DecStep` only depends on the activity key of the source and the heuristics of the target. -/
theorem DecStep.congr {s t s' t' : Solver} (h : DecStep t s) (hk : actKey s' = actKey s)
    (hq : t'.queue = t.queue) (hh : t'.scores = t.scores) (hs : t'.stable = t.stable) : DecStep t' s' := by
  intro hA hD
  obtain ⟨hf, hv, -, -, hn, -, -, -, -⟩ := actKey_parts hk
  have r := h (ActF.of_key hk.symm hA).1 (DecF.of_key hk.symm hD)
  rw [hq, hh, hs, hn]
  have hAs : asgF s'.asg = asgF s.asg := by funext v; unfold asgF; rw [hv]
  exact r.mono (fun v _ => by unfold nvF; rw [hf, hAs])
    (fun v _ g1 g2 => ⟨by rw [← hf]; exact g1, by rw [← hAs]; exact g2⟩) (fun v _ => by rw [hf])

theorem ActInv.of_dec {s t : Solver} (h : ActInv s) (hf : actF t.flags = actF s.flags) (ha : t.asg = s.asg)
    (hv : t.vars = s.vars) (hdb : ∀ c, t.InDB c ↔ s.InDB c) (hd : DecStep t s) (hx : fxS t.flags = fxS s.flags)
    (hk : unitsKey t = unitsKey s) : ActInv t := by
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [ha]
  have hN : nvF t.flags t.asg = nvF s.flags s.asg := by funext v; unfold nvF; rw [hf, hA]
  refine ⟨?_, ?_, ?_, h.units.of_ukey hk hv hx (fun l hl => (rootTrue_congr ha l).mpr hl),
    h.ext.of_nv hk hv (fun v _ => by rw [hN])⟩
  · rw [ha, hv]; exact h.core.of_act hf (fxS_fxK hx) (fxS_size hx)
  · intro c hc x hx' hxv
    rw [hN]; rw [hv] at hxv
    exact h.db c ((hdb c).mp hc) x hx' hxv
  · rw [ha, hv]; exact (hd h.core h.dec).of_act hf

theorem ActF.congr_asg {f : U32Vec} {a a' : Asg} {n : Nat} (h : ActF f a n) (hv : a'.values = a.values)
    (hu : a'.unassigned = a.unassigned) (hl : a'.aLevel = a.aLevel) : ActF f a' n := by
  have hA : asgF a' = asgF a := by funext v; unfold asgF; rw [hv]
  have hN : nvF f a' = nvF f a := by funext v; unfold nvF; rw [hA]
  refine ⟨?_, fun v hv' h1 h2 => ?_, h.bound, fun v hv' => by rw [hA, hl]; exact h.fixd v hv',
    fun v hv' he => by rw [hA]; exact h.elim v hv' he, h.fsize, h.hi, h.fna⟩
  · unfold cntAF cntNF; rw [hA, hN, hu]; exact h.count
  · rw [hA] at h1; rw [hl] at h2; exact h.shape v hv' h1 h2

/-- The activity invariant when only reasons and analysis bits of the assignment change and every
  database literal occurs in an old database clause. -/
theorem ActInv.of_memA {s t : Solver} (h : ActInv s) (hf : actF t.flags = actF s.flags)
    (hv : t.asg.values = s.asg.values) (hu : t.asg.unassigned = s.asg.unassigned) (hl : t.asg.aLevel = s.asg.aLevel)
    (hn : t.vars = s.vars) (hq : t.queue = s.queue) (hh : t.scores = s.scores) (hs : t.stable = s.stable)
    (hx : fxS t.flags = fxS s.flags) (hk : unitsKey t = unitsKey s)
    (hdb : ∀ c, t.InDB c → ∀ x ∈ c, ∃ c', s.InDB c' ∧ x ∈ c') : ActInv t := by
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [hv]
  have hN : nvF t.flags t.asg = nvF s.flags s.asg := by funext v; unfold nvF; rw [hf, hA]
  refine ⟨?_, ?_, ?_, h.units.of_ukey hk hn hx (fun l hr => by unfold RootTrue IsTrue lvl at *; rw [hv, hl]; exact hr),
    h.ext.of_nv hk hn (fun v _ => by rw [hN])⟩
  · rw [hn]; exact (h.core.of_act hf (fxS_fxK hx) (fxS_size hx)).congr_asg hv hu hl
  · intro c hc x hx' hxv
    rw [hN]; rw [hn] at hxv
    obtain ⟨c', hc', hx'⟩ := hdb c hc x hx'
    exact h.db c' hc' x hx' hxv
  · rw [hq, hh, hs, hn]; exact h.dec.of_vals hf hv

/-- Database literals are not never-activated. -/
theorem ActInv.nv {s : Solver} (h : ActInv s) {c : List Lit} (hc : s.InDB c) {x : Lit} (hx : x ∈ c)
    (hv : s.ValidLit x) : nvF s.flags s.asg (IDX x).toNat = false := h.db c hc x hx hv

/-- A step keeps the activity invariant, the never-activated variables and the decision
  structures and the external units, given that the database literals are not never-activated. -/
def ActStep (s t : Solver) : Prop :=
  DBAct s → ActF s.flags s.asg s.vars.toNat → DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable →
    UnitsOK s →
    ActF t.flags t.asg s.vars.toNat ∧ NSame s.flags s.asg t.flags t.asg s.vars.toNat ∧
    DecF t.flags t.asg s.vars.toNat t.queue t.scores t.stable ∧ UnitsOK t

theorem ActStep.refl (s : Solver) : ActStep s s := fun _ h d u => ⟨h, NSame.refl _ _ _, d, u⟩

theorem ActStep.of_key {s t : Solver} (hk : actKey t = actKey s) : ActStep s t := by
  intro _ h d u
  have hn : t.vars = s.vars := (actKey_parts hk).2.2.2.2.1
  have h1 := ActF.of_key hk h
  have h2 := DecF.of_key hk d
  rw [hn] at h1 h2; exact ⟨h1.1, h1.2, h2, u.of_key hk⟩

theorem ActStep.key_right {a b c : Solver} (h : ActStep a b) (hk : actKey c = actKey b) : ActStep a c := by
  intro hG hA hD hU
  obtain ⟨h1, h2, h3, h4⟩ := h hG hA hD hU
  obtain ⟨hf, hv, hu, hl, -, hq, hh, hs, -⟩ := actKey_parts hk
  have hx := actKey_fxS hk
  have hA' : asgF c.asg = asgF b.asg := by funext v; unfold asgF; rw [hv]
  have hN : nvF c.flags c.asg = nvF b.flags b.asg := by funext v; unfold nvF; rw [hf, hA']
  refine ⟨⟨?_, fun v hv' g1 g2 => ?_, fun v hv' => h1.bound v (by rw [← hf]; exact hv'),
    fun v hv' => by rw [fxK_fix (fxS_fxK hx), hA', hl]; exact h1.fixd v hv',
    fun v hv' he => by
      rw [fxK_elim (fxS_fxK hx)] at he; rw [hf, fxK_fix (fxS_fxK hx), hA']; exact h1.elim v hv' he,
    by rw [fxS_size hx]; exact h1.fsize,
    fun v hv' => by rw [fxK_fix (fxS_fxK hx), fxK_elim (fxS_fxK hx)]; exact h1.hi v hv',
    fun v hv' => by rw [hf]; exact h1.fna v (by rw [← fxK_fix (fxS_fxK hx)]; exact hv')⟩,
    fun v hv' => by rw [hN]; exact h2 v hv', ?_, ?_⟩
  · unfold cntAF cntNF; rw [hA', hN, hu]; exact h1.count
  · rw [hA'] at g1; rw [hl] at g2; rw [hf]; exact h1.shape v hv' g1 g2
  · rw [hq, hh, hs]
    exact h3.mono (fun v _ => by rw [hN]) (fun v _ g1 g2 => by rw [hf] at g1; rw [hA'] at g2; exact ⟨g1, g2⟩)
      (fun v _ => by rw [hf])
  · exact h4.of_key hk

end Solver
end LeanKissat
