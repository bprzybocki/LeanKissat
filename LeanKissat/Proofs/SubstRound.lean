import LeanKissat.Proofs.SubstBin
import LeanKissat.Proofs.SubstTrace

/-!
# The representatives of a substitution round

`determine_representatives` with large watches (the first round, `dr_W`) and with binary watches
only (`dr_B`): stopped, refuted, or the representatives (`DRes`) of the state before the units of
the search, which keep the invariants.
-/

namespace LeanKissat
namespace Solver

section DR
variable {Φ : (Nat → Bool) → Prop}

theorem gHyp_of {s : Solver} (hws : s.WatchStruct) (hact : ActF s.flags s.asg s.vars.toNat) :
    GHyp s (2 * s.vars.toNat) := by
  refine ⟨hws.words, fun a b h => (hws.bin a b h).1,
    fun a b h => ⟨validLit_lt (hws.bin a b h).2.1, validLit_lt (hws.bin a b h).2.2.1⟩, fun l hl => ?_,
    by have := hws.varsBound; omega, by omega⟩
  have := hact.bound _ hl; rw [IDX_toNat] at this; omega

theorem drRoots_res {s : Solver} (hG : GHyp s (2 * s.vars.toNat)) (hdb : ∀ x y, s.BinWatched x y → Implied Φ [x, y])
    (fuel : Nat) :
    (∀ x ∈ (drRoots s fuel 0 (dInit (2 * s.vars.toNat))).units.toList, UOK Φ s (2 * s.vars.toNat) x) ∧
    ((drRoots s fuel 0 (dInit (2 * s.vars.toNat))).inconsistent = true → ¬ ∃ β, Φ β) ∧
    ((drRoots s fuel 0 (dInit (2 * s.vars.toNat))).inconsistent = false →
      (drRoots s fuel 0 (dInit (2 * s.vars.toNat))).exhausted = false →
      DRes s (2 * s.vars.toNat) (fun l => (repOf (drRoots s fuel 0 (dInit (2 * s.vars.toNat))))[l.toNat]!)) := by
  obtain ⟨o1, o2, o3⟩ := drRoots_spec hG hdb fuel 0 (dInit _) (fun _ => 0) 0 dInit_dg (by simp [dInit])
    (by simp [dInit]) rfl rfl (fun l hl => absurd hl (Nat.not_lt_zero _))
  refine ⟨o1, o2, fun hc he => ?_⟩
  obtain ⟨pc, P, hg, hs, hall⟩ := o3 hc he
  exact dr_res hG hg hs hall

theorem uok_units {s t : Solver} {units : Array Lit} (h : ∀ x ∈ units.toList, UOK Φ s (2 * s.vars.toNat) x)
    (hv : t.vars = s.vars) (ha : ∀ x ∈ units.toList, t.isActive (IDX x) = s.isActive (IDX x)) :
    UnitsOK' Φ t units units.size := by
  intro j hj
  have hm : units[j]! ∈ units.toList := by
    rw [getElem!_pos units j hj]; exact Array.getElem_mem_toList hj
  obtain ⟨u1, u2, u3⟩ := h _ hm
  refine ⟨u1, ?_, ?_⟩
  · unfold ValidLit; rw [IDX_toNat, hv]; omega
  · unfold nvF; rw [← isActive_actF, ha _ hm, u3]; rfl

theorem dInit_eq (n : Nat) :
    ({ repr := Array.replicate n INVALID_LIT, mark := Array.replicate n 0
       reach := Array.replicate n 0, scc := #[], work := #[], units := #[] } : SubstDR) = dInit n := rfl

/-- `determine_representatives` with large watches. -/
theorem dr_W {s : Solver} (hS : SearchInv Φ s) (hl : s.level = 0) (hp : s.propagate = s.trailL.length) :
    s.determineRepresentativesG.2.notPorted = true ∨
    (s.determineRepresentativesG.2.inconsistent = true ∧ (¬ ∃ β, Φ β) ∧ s.determineRepresentativesG.2.level = 0) ∨
    (s.determineRepresentativesG.2.inconsistent = false ∧ s.determineRepresentativesG.2.notPorted = s.notPorted ∧
      DRes s (2 * s.vars.toNat) (rpA s.determineRepresentativesG.1) ∧
      SearchInv Φ s.determineRepresentativesG.2 ∧ s.determineRepresentativesG.2.level = 0 ∧
      s.determineRepresentativesG.2.propagate = s.determineRepresentativesG.2.trailL.length ∧
      IMono s s.determineRepresentativesG.2 ∧ s.determineRepresentativesG.2.vars = s.vars ∧
      NSame s.flags s.asg s.determineRepresentativesG.2.flags s.determineRepresentativesG.2.asg s.vars.toNat ∧
      ∀ a b, s.determineRepresentativesG.2.BinWatched a b ↔ s.BinWatched a b) := by
  have hG := gHyp_of hS.inv.ws hS.act.core
  have hdb : ∀ x y, s.BinWatched x y → Implied Φ [x, y] := fun x y h => hS.inv.db [x, y] (Or.inr ⟨x, y, h, rfl⟩)
  obtain ⟨u1, u2, u3⟩ := drRoots_res hG hdb (4 * (2 * s.vars.toNat) + 2 * s.watches.foldl (fun n ws => n + ws.size) 0 + 2)
  generalize hd : drRoots s (4 * (2 * s.vars.toNat) + 2 * s.watches.foldl (fun n ws => n + ws.size) 0 + 2) 0
    (dInit (2 * s.vars.toNat)) = d at u1 u2 u3
  have e : s.determineRepresentativesG =
      if d.exhausted then (d.repr, { s with notPorted := true }) else
      if d.inconsistent && !(substituteUnitsG (ADD! s substitute_ticks d.ticks) d.units).inconsistent then
        (d.repr, { substituteUnitsG (ADD! s substitute_ticks d.ticks) d.units with notPorted := true })
      else ((d.repr.mapIdx (fun l r => if r == INVALID_LIT then UInt32.ofNat l else r)),
        substituteUnitsG (ADD! s substitute_ticks d.ticks) d.units) := by
    unfold determineRepresentativesG; dsimp only; rw [dInit_eq, hd]
  rw [e]
  by_cases hex : d.exhausted = true
  · rw [ite_eq_left hex]; exact Or.inl rfl
  rw [ite_eq_right hex]
  generalize hs1 : ADD! s substitute_ticks d.ticks = s1
  have hfr : SFr s1 s := by rw [← hs1]; sf_rfl
  have hS1 : SearchInv Φ s1 := hfr.searchInv hS
  have hU : UnitsOK' Φ s1 d.units d.units.size :=
    uok_units u1 (by rw [← hs1]) (fun x _ => by rw [← hs1]; rfl)
  obtain ⟨o1, o2⟩ := substituteUnitsLoop_spec d.units d.units.size s1 hS1 (by rw [← hs1]; exact hl)
    (by rw [← hs1]; exact hp) hU
  unfold substituteUnitsG
  generalize hs2 : substituteUnitsLoopG d.units d.units.size s1 = s2 at o1 o2
  cases hc2 : s2.inconsistent
  · cases hdi : d.inconsistent
    · rw [ite_eq_right (by simp)]
      dsimp only
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := o2 hc2
      have e1 : s1.vars = s.vars := by rw [← hs1]
      refine Or.inr (Or.inr ⟨hc2, by rw [w6, ← hs1], ?_, w1, w4, w2, (SFr.imono hfr).trans w3, by rw [w5, e1], ?_,
        fun a b => (w8 a b).trans (by rw [← hs1]; exact Iff.rfl)⟩)
      · exact u3 hdi (by simpa using hex)
      · intro v hv; rw [w7 v (by rw [e1]; exact hv)]; rw [← hs1]
    · rw [ite_eq_left (by simp)]; exact Or.inl rfl
  · rw [ite_eq_right (by simp)]
    exact Or.inr (Or.inl ⟨hc2, (o1 hc2).1, (o1 hc2).2⟩)

theorem trailV_of {Y : Solver} (hY : SInv Φ Y) : TrailV Y.asg (2 * Y.vars.toNat) := fun l hl =>
  validLit_lt (hY.rsizes.valid (hY.core.trailTrue l hl))

/-- `assign_and_propagate_units` with binary watches only, through the state without its large
  clauses. -/
theorem units_B {s : Solver} (hY : SearchInv Φ (sh s)) (hb : AllBin s (2 * s.vars.toNat)) (hl : s.level = 0)
    (hp : s.propagate = s.trailL.length) (units : Array Lit) (k : Nat) (hU : UnitsOK' Φ (sh s) units k)
    (hk : ∀ j < k, units[j]!.toNat < 2 * s.vars.toNat) :
    (substituteUnitsLoopG units k s).arena = s.arena ∧ AllBin (substituteUnitsLoopG units k s) (2 * s.vars.toNat) ∧
    (substituteUnitsLoopG units k s).delayed.size = 0 ∧
    sh (substituteUnitsLoopG units k s) = substituteUnitsLoopG units k (sh s) ∧
    ((substituteUnitsLoopG units k s).inconsistent = true → (¬ ∃ β, Φ β) ∧ (substituteUnitsLoopG units k s).level = 0) ∧
    ((substituteUnitsLoopG units k s).inconsistent = false → SearchInv Φ (sh (substituteUnitsLoopG units k s)) ∧
      (substituteUnitsLoopG units k s).propagate = (substituteUnitsLoopG units k s).trailL.length ∧
      IMono (sh s) (sh (substituteUnitsLoopG units k s)) ∧ (substituteUnitsLoopG units k s).level = 0 ∧
      (substituteUnitsLoopG units k s).vars = s.vars ∧ (substituteUnitsLoopG units k s).notPorted = s.notPorted ∧
      NSame s.flags s.asg (substituteUnitsLoopG units k s).flags (substituteUnitsLoopG units k s).asg s.vars.toNat ∧
      (∀ a b, (substituteUnitsLoopG units k s).BinWatched a b ↔ s.BinWatched a b) ∧
      (∀ j < k, (substituteUnitsLoopG units k s).RootTrue units[j]!) ∧
      (substituteUnitsLoopG units k s).exportMap = s.exportMap) := by
  have hn : (2 * s.vars.toNat) % 2 = 0 := by omega
  have ht : TrailV s.asg (2 * s.vars.toNat) := trailV_of (Y := sh s) hY.inv
  have hd : s.delayed.size = 0 := hY.inv.ws.delayed
  obtain ⟨A1, A2, A3, A4⟩ := substituteUnitsLoop_arena units hn k s hb ht hd hk (gAll s.arena)
  obtain ⟨B1, -⟩ := substituteUnitsLoop_arena units hn k (sh s) hb ht hd hk (gAll s.arena)
  have har : (substituteUnitsLoopG units k (sh s)).arena = gAll s.arena := by rw [B1]; rfl
  have hsh : sh (substituteUnitsLoopG units k s) = substituteUnitsLoopG units k (sh s) := by
    rw [A1]; unfold sh; exact upd_arena_self har
  obtain ⟨o1, o2⟩ := substituteUnitsLoop_spec units k (sh s) hY hl hp hU
  have hr : substituteUnitsLoopG units k s = { substituteUnitsLoopG units k (sh s) with arena := s.arena } := A1
  refine ⟨by rw [hr], A2, A4, hsh, fun hi => ?_, fun hi => ?_⟩
  · rw [hr] at hi ⊢; exact o1 hi
  · rw [hsh]
    rw [hr] at hi
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := o2 hi
    rw [hr]
    exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩

/-- The facts on the live large clauses kept through substitution (`last_irredundant` and
  `first_reducible` bound them, none is tautological). -/
def XL (s : Solver) : Prop :=
  LIOK s ∧ (∀ c, s.LiveRef c → s.arena.redundant c = true → s.firstReducible ≠ INVALID_REF ∧ s.firstReducible ≤ c) ∧
    ∀ r, s.LiveRef r → NoTaut (s.clauseL r)

theorem XL.of {s t : Solver} (h : XL s) (hk : LKey t = LKey s) (hL : LiveSub s t)
    (hT : ∀ r, t.LiveRef r → NoTaut (t.clauseL r)) : XL t := by
  refine ⟨h.1.mono (LKey.li hk) hL, fun c hc hcr => ?_, hT⟩
  rw [LKey.fr hk]; exact h.2.1 c (hL c hc).1 (by rw [← (hL c hc).2]; exact hcr)

theorem XL.congr {s t : Solver} (h : XL s) (ha : t.arena = s.arena) (hk : LKey t = LKey s) : XL t := by
  refine h.of hk (LiveSub.of_arena ha) (fun r hr => ?_)
  have hr' : s.LiveRef r := (LiveSub.of_arena ha r hr).1
  have e : t.clauseL r = s.clauseL r := by unfold clauseL; rw [ha]
  rw [e]; exact h.2.2 r hr'

theorem XL.of_xinv {s : Solver} (h : XInv s) : XL s := ⟨h.li, h.fr.le, h.taut⟩

/-- The database facts of a substitution state from those of its shadow. -/
theorem XL.xinv {s : Solver} (h : XL s) (hl : s.arena.Layout) (hY : SearchInv Φ (sh s)) : XInv s := by
  refine ⟨h.1, ⟨h.2.1, ?_⟩, h.2.2, fun a b hab => hY.x.btaut a b hab⟩
  have := hY.x.fr.bnd
  rw [show (sh s).refsL = s.refsL from sh_refsL hl] at this
  exact this

theorem substituteUnitsLoop_lkey (units : Array Lit) : ∀ i s, LKey (substituteUnitsLoopG units i s) = LKey s := by
  intro i
  induction i with
  | zero => intro s; rfl
  | succ i ih =>
    intro s
    rw [substituteUnitsLoopG]
    split
    · rfl
    · dsimp only
      split
      · exact ih s
      · split
        · rfl
        · rw [ih, probingPropagate_lkey]; exact assign_lkey _ _ _ _ _ _

/-- The state of a substitution round with binary watches only: the state without its large
  clauses satisfies the search invariants, and the live large clauses are implied, well-formed and
  of variables that are not never-activated. -/
structure BSt (Φ : (Nat → Bool) → Prop) (s : Solver) : Prop where
  shd : SearchInv Φ (sh s)
  lay : s.arena.Layout
  level : s.level = 0
  prop : s.propagate = s.trailL.length
  allBin : AllBin s (2 * s.vars.toNat)
  large : ∀ l b r, WEntry.large b r ∈ s.entries l → r ∈ s.refsL ∧ s.arena.garbage r = true
  live : ∀ r, s.LiveRef r → 3 ≤ (s.arena.size r).toNat ∧ (s.clauseL r).Nodup ∧ ∀ x ∈ s.clauseL r, s.ValidLit x
  db : ∀ r, s.LiveRef r → Implied Φ (s.clauseL r)
  act : ∀ r, s.LiveRef r → ∀ x ∈ s.clauseL r, nvF s.flags s.asg (IDX x).toNat = false
  xl : XL s

theorem entries_eq_of {s t : Solver} {l : Lit} (h : t.watches[l.toNat]! = s.watches[l.toNat]!) :
    t.entries l = s.entries l := by
  unfold entries watchesOf; rw [h]

/-- `BSt` carries over to a state with the same arena whose high watch lists are unchanged. -/
theorem BSt.mono {s t : Solver} (h : BSt Φ s) (hsh : SearchInv Φ (sh t)) (ha : t.arena = s.arena)
    (hv : t.vars = s.vars) (hl : t.level = 0) (hp : t.propagate = t.trailL.length)
    (hb : AllBin t (2 * t.vars.toNat)) (hhi : ∀ j, 2 * s.vars.toNat ≤ j → t.watches[j]! = s.watches[j]!)
    (hN : NSame s.flags s.asg t.flags t.asg s.vars.toNat) (hk : LKey t = LKey s) : BSt Φ t := by
  have hlive : ∀ r, t.LiveRef r ↔ s.LiveRef r := fun r => by unfold LiveRef refsL; rw [ha]
  have hcl : ∀ r, t.clauseL r = s.clauseL r := fun r => by unfold clauseL; rw [ha]
  refine ⟨hsh, by rw [ha]; exact h.lay, hl, hp, hb, fun l b r hm => ?_, fun r hr => ?_, fun r hr => ?_,
    fun r hr x hx => ?_, h.xl.congr ha hk⟩
  · by_cases hlt : l.toNat < 2 * t.vars.toNat
    · obtain ⟨o, ho⟩ := AllBin.entries hb hlt _ hm; cases ho
    · rw [entries_eq_of (hhi _ (by rw [← hv]; omega))] at hm
      obtain ⟨h1, h2⟩ := h.large l b r hm
      exact ⟨by unfold refsL; rw [ha]; exact h1, by rw [ha]; exact h2⟩
  · obtain ⟨a1, a2, a3⟩ := h.live r ((hlive r).mp hr)
    refine ⟨by rw [ha]; exact a1, by rw [hcl]; exact a2, fun x hx => ?_⟩
    rw [hcl] at hx; have := a3 x hx; unfold ValidLit at this ⊢; rw [hv]; exact this
  · rw [hcl]; exact h.db r ((hlive r).mp hr)
  · rw [hcl] at hx
    have hv' := (h.live r ((hlive r).mp hr)).2.2 x hx
    rw [hN _ hv']; exact h.act r ((hlive r).mp hr) x hx

/-- `determine_representatives` with binary watches only. -/
theorem dr_B {s : Solver} (hB : BSt Φ s) :
    s.determineRepresentativesG.2.notPorted = true ∨
    (s.determineRepresentativesG.2.inconsistent = true ∧ (¬ ∃ β, Φ β) ∧ s.determineRepresentativesG.2.level = 0) ∨
    (s.determineRepresentativesG.2.inconsistent = false ∧ s.determineRepresentativesG.2.notPorted = s.notPorted ∧
      DRes s (2 * s.vars.toNat) (rpA s.determineRepresentativesG.1) ∧ BSt Φ s.determineRepresentativesG.2 ∧
      s.determineRepresentativesG.2.arena = s.arena ∧
      IMono (sh s) (sh s.determineRepresentativesG.2) ∧ s.determineRepresentativesG.2.vars = s.vars ∧
      NSame s.flags s.asg s.determineRepresentativesG.2.flags s.determineRepresentativesG.2.asg s.vars.toNat ∧
      ∀ a b, s.determineRepresentativesG.2.BinWatched a b ↔ s.BinWatched a b) := by
  have hY := hB.shd
  have hG' := gHyp_of hY.inv.ws hY.act.core
  have hG : GHyp s (2 * s.vars.toNat) := ⟨hG'.words, hG'.sym, hG'.lt, hG'.act, hG'.small, hG'.even⟩
  have hdb : ∀ x y, s.BinWatched x y → Implied Φ [x, y] := fun x y h => hY.inv.db [x, y] (Or.inr ⟨x, y, h, rfl⟩)
  obtain ⟨u1, u2, u3⟩ := drRoots_res hG hdb (4 * (2 * s.vars.toNat) + 2 * s.watches.foldl (fun n ws => n + ws.size) 0 + 2)
  generalize hd : drRoots s (4 * (2 * s.vars.toNat) + 2 * s.watches.foldl (fun n ws => n + ws.size) 0 + 2) 0
    (dInit (2 * s.vars.toNat)) = d at u1 u2 u3
  have e : s.determineRepresentativesG =
      if d.exhausted then (d.repr, { s with notPorted := true }) else
      if d.inconsistent && !(substituteUnitsG (ADD! s substitute_ticks d.ticks) d.units).inconsistent then
        (d.repr, { substituteUnitsG (ADD! s substitute_ticks d.ticks) d.units with notPorted := true })
      else ((d.repr.mapIdx (fun l r => if r == INVALID_LIT then UInt32.ofNat l else r)),
        substituteUnitsG (ADD! s substitute_ticks d.ticks) d.units) := by
    unfold determineRepresentativesG; dsimp only; rw [dInit_eq, hd]
  rw [e]
  by_cases hex : d.exhausted = true
  · rw [ite_eq_left hex]; exact Or.inl rfl
  rw [ite_eq_right hex]
  generalize hs1 : ADD! s substitute_ticks d.ticks = s1
  have hfr : SFr (sh s1) (sh s) := by rw [← hs1]; sf_rfl
  have hS1 : SearchInv Φ (sh s1) := hfr.searchInv hY
  have hU : UnitsOK' Φ (sh s1) d.units d.units.size :=
    uok_units u1 (by rw [← hs1]; rfl) (fun x _ => by rw [← hs1]; rfl)
  have hk : ∀ j < d.units.size, d.units[j]!.toNat < 2 * s1.vars.toNat := by
    intro j hj
    have hm : d.units[j]! ∈ d.units.toList := by
      rw [getElem!_pos d.units j hj]; exact Array.getElem_mem_toList hj
    rw [← hs1]; exact (u1 _ hm).2.1
  have hb1 : AllBin s1 (2 * s1.vars.toNat) := by rw [← hs1]; exact hB.allBin
  obtain ⟨A1, A2, A3, A4, A5, A6⟩ := units_B hS1 hb1 (by rw [← hs1]; exact hB.level) (by rw [← hs1]; exact hB.prop)
    d.units d.units.size hU hk
  unfold substituteUnitsG
  generalize hs2 : substituteUnitsLoopG d.units d.units.size s1 = s2 at A1 A2 A3 A4 A5 A6
  cases hc2 : s2.inconsistent
  · cases hdi : d.inconsistent
    · rw [ite_eq_right (by simp)]
      dsimp only
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := A6 hc2
      have e1 : s1.vars = s.vars := by rw [← hs1]
      have ea : s1.arena = s.arena := by rw [← hs1]
      have hT := substituteUnitsLoop_trace d.units (n := 2 * s1.vars.toNat) (by omega) (P := fun x => x.toNat < 2 * s1.vars.toNat)
        (fun _ h => h) d.units.size s1 hb1 (by rw [← hs1]; exact trailV_of (Y := sh s) hY.inv)
        (by rw [← hs1]; exact hY.inv.ws.delayed) hk (by rw [← hs1]; exact hB.level)
      rw [hs2] at hT
      obtain ⟨-, -, t3⟩ := hT hc2
      refine Or.inr (Or.inr ⟨hc2, by rw [w6, ← hs1], u3 hdi (by simpa using hex), ?_, by rw [A1, ea],
        (SFr.imono hfr).trans w3, by rw [w5, e1], ?_, fun a b => (w8 a b).trans (by rw [← hs1]; exact Iff.rfl)⟩)
      · refine hB.mono w1 (by rw [A1, ea]) (by rw [w5, e1]) w4 w2 (by rw [w5]; exact A2) (fun j hj => ?_) ?_
          (by rw [← hs2, substituteUnitsLoop_lkey, ← hs1])
        · rw [t3 j (by rw [e1]; exact hj)]; rw [← hs1]
        · intro v hv; rw [w7 v (by rw [e1]; exact hv)]; rw [← hs1]
      · intro v hv; rw [w7 v (by rw [e1]; exact hv)]; rw [← hs1]
    · rw [ite_eq_left (by simp)]; exact Or.inl rfl
  · rw [ite_eq_right (by simp)]
    exact Or.inr (Or.inl ⟨hc2, (A5 hc2).1, (A5 hc2).2⟩)

end DR



section Rep
variable {Φ : (Nat → Bool) → Prop}

/-- Truth propagates along the binary implication graph of `s` in a state `s1` with the same
  binary clauses in which every binary clause with a false literal has its other literal true. -/
theorem reach_true {s s1 : Solver} (hbins : ∀ a b, s1.BinWatched a b ↔ s.BinWatched a b)
    (hsym : ∀ a b, s.BinWatched a b → s.BinWatched b a) (hc1 : s1.Core)
    (hBC : ∀ a b, s1.BinWatched a b → s1.IsFalse b → s1.IsTrue a) {u v : Lit} (h : Reach s u v)
    (hu : s1.IsTrue u) : s1.IsTrue v := by
  induction h with
  | refl => exact hu
  | @step x y w e _ ih =>
    apply ih
    have hw : s.BinWatched (NOT x) y := (mem_succ.mp e.2).1
    have hw' : s1.BinWatched y (NOT x) := (hbins _ _).mpr (hsym _ _ hw)
    have hf : s1.IsFalse (NOT x) := by
      have := (hc1.valCons x).1.mp hu; exact this
    exact hBC _ _ hw' hf

/-- The representatives of `determine_representatives` relative to the state after its units. -/
theorem repOK_of {s s1 : Solver} {repr : Array UInt32} {n : Nat} (hn : n = 2 * s.vars.toNat)
    (hD : DRes s n (rpA repr)) (hdb : ∀ a b, s.BinWatched a b → Implied Φ [a, b])
    (hsym : ∀ a b, s.BinWatched a b → s.BinWatched b a) (hbins : ∀ a b, s1.BinWatched a b ↔ s.BinWatched a b)
    (hc1 : s1.Core) (hBC : ∀ a b, s1.BinWatched a b → s1.IsFalse b → s1.IsTrue a)
    (hN : NSame s.flags s.asg s1.flags s1.asg s.vars.toNat) : RepOK Φ s1 n repr := by
  refine ⟨hD.lt, hD.le, hD.dual, hD.idem, fun l hl => equiv_of_reach hdb (hD.reach1 l hl) (hD.reach2 l hl),
    fun l hl h => reach_true hbins hsym hc1 hBC (hD.reach1 l hl) h,
    fun l hl h => reach_true hbins hsym hc1 hBC (hD.reach2 l hl) h, fun l hl hne => ?_⟩
  have ha : s.isActive (IDX l) = true := by
    cases e : s.isActive (IDX l)
    · exact absurd (hD.inact l hl e) hne
    · rfl
  have ha' := hD.act l hl ha
  have hlt := hD.lt l hl
  have hv : (IDX (rpA repr l)).toNat < s.vars.toNat := by rw [IDX_toNat]; omega
  rw [hN _ hv]
  unfold nvF; rw [← isActive_actF, ha']; rfl

end Rep

end Solver
end LeanKissat
