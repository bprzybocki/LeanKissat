import LeanKissat.Proofs.SubstSCLoop

/-!
# The end of `substitute_clauses`

After the loop the units are assigned and propagated (binary watches only) and the clauses that
became units are marked as garbage (`sC_spec`).
-/

namespace LeanKissat
namespace Solver
open Arena

section End
variable {Φ : (Nat → Bool) → Prop}

/-- The garbage marking at the end of `substitute_clauses`. -/
def gcFold (L : List Ref) (s : Solver) : Solver := L.foldl (fun s c => s.markClauseAsGarbage c) s

theorem gcFold_eq (gl : Array Ref) (s : Solver) :
    gl.foldl (fun s c => s.markClauseAsGarbage c) s = gcFold gl.toList s := by
  rw [← Array.foldl_toList]; rfl

theorem gcFold_stF : ∀ (L : List Ref) (s : Solver), stF (gcFold L s) = stF s := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons c L ih => intro s; show stF (gcFold L (s.markClauseAsGarbage c)) = _; rw [ih, stF_markClauseAsGarbage]

theorem gcFold_spec : ∀ (L : List Ref) (s : Solver), s.arena.Layout → (∀ c ∈ L, c ∈ s.arena.chain 0 s.arena.sizeWards) →
    stF (gcFold L s) = stF s ∧ actF (gcFold L s).flags = actF s.flags ∧ fxS (gcFold L s).flags = fxS s.flags ∧
    (gcFold L s).marks = s.marks ∧ (gcFold L s).watches = s.watches ∧ GSet s.arena (gcFold L s).arena ∧
    (∀ c ∈ L, (gcFold L s).arena.garbage c = true) ∧
    (∀ x ∈ s.arena.chain 0 s.arena.sizeWards, x ∉ L → (gcFold L s).arena.word0 x = s.arena.word0 x) := by
  intro L
  induction L with
  | nil => intro s _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, GSet.refl' _, fun c h => by simp at h, fun _ _ _ => rfl⟩
  | cons c L ih =>
    intro s hl hL
    have hc : c ∈ s.arena.chain 0 s.arena.sizeWards := hL c (by simp)
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, -⟩ := sc_markGarbage hl hc
    obtain ⟨-, a2, -, -⟩ := markClauseAsGarbage_lf s c
    obtain ⟨g1, -, -⟩ := setGarbage_gset hl hc
    rw [← a2] at g1
    show stF (gcFold L (s.markClauseAsGarbage c)) = stF s ∧ _
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := ih (s.markClauseAsGarbage c) m6
      (fun x hx => by rw [m7]; exact hL x (by simp [hx]))
    refine ⟨i1.trans m1, i2.trans m2, i3.trans m3, i4.trans m4, i5.trans m5, g1.trans' i6 hl, fun x hx => ?_,
      fun x hx hn => ?_⟩
    · show (gcFold L (s.markClauseAsGarbage c)).arena.garbage x = true
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (i6.flags (by rw [m7]; exact hc)).2.2 m8
      · exact i7 x hx
    · have hne : x ≠ c := fun e => hn (by simp [e])
      show (gcFold L (s.markClauseAsGarbage c)).arena.word0 x = _
      rw [i8 x (by rw [m7]; exact hx) (fun h => hn (by simp [h])), (m9 x hx hne).1]

/-- The garbage marking keeps the state with binary watches only. -/
theorem BSt.gc {s : Solver} (h : BSt Φ s) (L : List Ref) (hL : ∀ c ∈ L, c ∈ s.arena.chain 0 s.arena.sizeWards) :
    BSt Φ (gcFold L s) := by
  obtain ⟨G1, G2, G3, G4, G5, G6, -, -⟩ := gcFold_spec L s h.lay hL
  generalize gcFold L s = t at G1 G2 G3 G4 G5 G6
  have e := frame_of_stF G1
  have ha : t.asg = s.asg := by have := congrArg Solver.asg G1; exact this
  have hv : t.vars = s.vars := by have := congrArg Solver.vars G1; exact this
  have hlv : t.level = s.level := by have := congrArg Solver.level G1; exact this
  have hpp : t.propagate = s.propagate := by have := congrArg Solver.propagate G1; exact this
  have hch : t.arena.chain 0 t.arena.sizeWards = s.arena.chain 0 s.arena.sizeWards := G6.chain h.lay
  have hrefs : t.refsL = s.refsL := hch
  have hE : ∀ l, t.entries l = s.entries l := fun l => by unfold entries watchesOf; rw [G5]
  have hY : SearchInv Φ { sh s with flags := t.flags, stats := t.stats } :=
    (sfr_of_stripX (t := { sh s with flags := t.flags, stats := t.stats }) (s := sh s) rfl rfl rfl G2 G3).searchInv h.shd
  have hT : sh t = { ({ sh s with flags := t.flags, stats := t.stats } : Solver) with arena := (sh t).arena } := by
    conv => lhs; rw [e]
    rw [G5, G4]
    rfl
  have hlay : t.arena.Layout := G6.layout h.lay
  have hlive : ∀ r, t.LiveRef r → s.LiveRef r ∧ t.clauseL r = s.clauseL r ∧ t.arena.size r = s.arena.size r := by
    intro r hr
    have hrs : r ∈ s.arena.chain 0 s.arena.sizeWards := by have := hr.1; unfold refsL at this; rw [hch] at this; exact this
    refine ⟨⟨hrs, ?_⟩, by rw [clauseL_eq_litsL, clauseL_eq_litsL, (G6.size h.lay hrs).2.2], (G6.size h.lay hrs).1⟩
    cases eg : s.arena.garbage r
    · rfl
    · have := (G6.flags hrs).2.2 eg; rw [hr.2] at this; simp at this
  refine ⟨searchInv_sh_congr hY h.level hT (gAll_spec _ hlay).2.1 (sh_noLive hlay)
      (by rw [sh_refsL hlay, hrefs]; exact (sh_refsL h.lay).symm),
    hlay, by rw [hlv]; exact h.level, by rw [hpp, h.prop]; unfold trailL; rw [ha],
    by intro i hi; rw [G5]; rw [hv] at hi ⊢; exact h.allBin i hi, fun l b r hm => ?_, fun r hr => ?_, fun r hr => ?_,
    fun r hr x hx => ?_, h.xl.of (by have := congrArg LKey G1; exact this) (fun r hr => ⟨(hlive r hr).1, (G6.flags (hlive r hr).1.1).1⟩)
      (fun r hr => by rw [(hlive r hr).2.1]; exact h.xl.2.2.1 r (hlive r hr).1)
      (fun r hr => G6.reason (hlive r hr).1.1)⟩
  · rw [hE] at hm
    obtain ⟨g1, g2⟩ := h.large l b r hm
    exact ⟨by rw [hrefs]; exact g1, (G6.flags g1).2.2 g2⟩
  · obtain ⟨k1, k2, k3⟩ := hlive r hr
    obtain ⟨l1, l2, l3⟩ := h.live r k1
    refine ⟨by rw [k3]; exact l1, by rw [k2]; exact l2, fun x hx => ?_⟩
    rw [k2] at hx; have := l3 x hx; unfold ValidLit at this ⊢; rw [hv]; exact this
  · obtain ⟨k1, k2, -⟩ := hlive r hr
    rw [k2]; exact h.db r k1
  · obtain ⟨k1, k2, -⟩ := hlive r hr
    rw [k2] at hx
    have := h.act r k1 x hx
    unfold nvF at this ⊢; rw [G2, ha]; exact this

/-- The result of `substitute_clauses` from `u0`. -/
structure SCRes (Φ : (Nat → Bool) → Prop) (u0 : Solver) (repr : Array UInt32) (t : Solver) : Prop where
  bst : BSt Φ t
  vars : t.vars = u0.vars
  oor : t.outOfResources = u0.outOfResources
  imap : IMap t u0
  refs : t.refsL = u0.refsL
  asg : AsgExt (fun x => x.toNat < 2 * u0.vars.toNat ∧ rpA repr x = x) u0.asg t.asg
  nsame : NSame u0.flags u0.asg t.flags t.asg u0.vars.toNat
  roots : ∀ x, u0.RootTrue x → t.RootTrue x
  exp : t.exportMap = u0.exportMap
  bmono : ∀ a b, u0.BinWatched a b → t.BinWatched a b
  breps : ∀ a b, t.BinWatched a b → u0.BinWatched a b ∨ (rpA repr a = a ∧ rpA repr b = b)
  live : ∀ r, t.LiveRef r → u0.LiveRef r ∧ ∀ y ∈ t.clauseL r, ¬ u0.IsTrue y ∧ ¬ u0.IsFalse y ∧ rpA repr y = y
  fate : ∀ r ∈ u0.refsL, u0.arena.garbage r = false →
    (∃ x ∈ u0.clauseL r, u0.IsTrue x ∨ u0.IsTrue (rpA repr x)) ∨
    (∃ x ∈ u0.clauseL r, ∃ y ∈ u0.clauseL r, rpA repr y = NOT (rpA repr x)) ∨
    (∃ a b, t.BinWatched a b ∧ InRep repr (u0.clauseL r) a ∧ InRep repr (u0.clauseL r) b) ∨
    (∃ u, t.RootTrue u ∧ InRep repr (u0.clauseL r) u) ∨
    (t.LiveRef r ∧ t.arena.redundant r = u0.arena.redundant r ∧ ∀ y ∈ t.clauseL r, InRep repr (u0.clauseL r) y)

theorem substituteUnitsLoop_incons (units : Array Lit) (k : Nat) (s : Solver) (h : s.inconsistent = true) :
    substituteUnitsLoopG units k s = s := by
  cases k with
  | zero => rfl
  | succ k => rw [substituteUnitsLoopG, ite_eq_left h]

/-- `substitute_clauses` with binary watches only. -/
theorem sC_spec {u0 : Solver} {repr : Array UInt32} (hB : BSt Φ u0) (hRB : RepB Φ u0 (2 * u0.vars.toNat) repr)
    (hinc : u0.inconsistent = false) (hrep0 : ∀ a b, u0.BinWatched a b → rpA repr b = b) :
    ((u0.substituteClausesG repr).inconsistent = true → (¬ ∃ β, Φ β) ∧ (u0.substituteClausesG repr).level = 0) ∧
    ((u0.substituteClausesG repr).inconsistent = false → SCRes Φ u0 repr (u0.substituteClausesG repr)) := by
  have hn31 : 2 * u0.vars.toNat < 2 ^ 31 := by have := hB.shd.inv.ws.varsBound; simp only [sh] at this; omega
  unfold substituteClausesG
  rw [ite_eq_right (by simp [hinc])]
  dsimp only
  rw [show (u0.arena.clauseRefsFrom 0).toList = u0.refsL by rw [clauseRefsFrom_eq0 hB.lay]; rfl]
  have L := scLoop_spec hB hRB rfl hinc u0.refsL [] u0 #[] #[] (sci_init hB rfl)
  generalize scLoop repr u0.refsL u0 #[] #[] = R at L
  obtain ⟨t, units, gl⟩ := R
  simp only at L ⊢
  unfold substituteUnitsG
  rw [gcFold_eq]
  cases ht : t.inconsistent
  case true =>
    rw [substituteUnitsLoop_incons _ _ _ ht]
    obtain ⟨l1, l2⟩ := L.1 ht
    have e := gcFold_stF gl.toList t
    have ei : (gcFold gl.toList t).inconsistent = t.inconsistent := by have := congrArg Solver.inconsistent e; exact this
    have el : (gcFold gl.toList t).level = t.level := by have := congrArg Solver.level e; exact this
    exact ⟨fun _ => ⟨l1, by rw [el, l2]⟩, fun h => by rw [ei, ht] at h; simp at h⟩
  case false =>
    have hI := L.2 ht
    have hBt := sci_bst hB hRB rfl hI
    have hfr := frame_of_stF hI.frame
    have ha : t.asg = u0.asg := by have := congrArg Solver.asg hI.frame; exact this
    have hv : t.vars = u0.vars := by have := congrArg Solver.vars hI.frame; exact this
    have hoor : t.outOfResources = u0.outOfResources := by have := congrArg Solver.outOfResources hI.frame; exact this
    have hU : UnitsOK' Φ (sh t) units units.size := by
      intro j hj
      have hm : units[j]! ∈ units.toList := by rw [getElem!_pos units j hj]; exact Array.getElem_mem_toList hj
      obtain ⟨u1, u2, u3, -⟩ := hI.uok _ hm
      refine ⟨u1, by unfold ValidLit; rw [IDX_toNat]; show _ < t.vars.toNat; rw [hv]; omega, ?_⟩
      show nvF t.flags t.asg _ = false; rw [hI.nvF_eq]; exact u3
    have hk : ∀ j < units.size, units[j]!.toNat < 2 * t.vars.toNat := by
      intro j hj
      have hm : units[j]! ∈ units.toList := by rw [getElem!_pos units j hj]; exact Array.getElem_mem_toList hj
      rw [hv]; exact (hI.uok _ hm).2.1
    obtain ⟨A1, A2, A3, A4, A5, A6⟩ := units_B hBt.shd hBt.allBin hBt.level hBt.prop units units.size hU hk
    have hP : AllBinP t (2 * t.vars.toNat) (fun x => x.toNat < 2 * u0.vars.toNat ∧ rpA repr x = x) := by
      apply allBinP_of hBt.allBin (by rw [hv]; exact hn31)
      intro a b hab
      refine ⟨(hI.bin a b hab).1.2.1, ?_⟩
      rcases hI.newb a b hab with h0 | h0
      · exact hrep0 a b h0
      · exact h0.2
    have hT := substituteUnitsLoop_trace units (n := 2 * t.vars.toNat) (by omega)
      (P := fun x => x.toNat < 2 * u0.vars.toNat ∧ rpA repr x = x) (fun x h => by rw [hv]; exact h.1) units.size t hP
      (trailV_of (Y := sh t) hBt.shd.inv) hBt.shd.inv.ws.delayed (fun j hj => by
        have hm : units[j]! ∈ units.toList := by rw [getElem!_pos units j hj]; exact Array.getElem_mem_toList hj
        exact ⟨(hI.uok _ hm).2.1, (hI.uok _ hm).2.2.2.1⟩) hBt.level
    have hk2 := substituteUnitsLoop_lkey units units.size t
    generalize substituteUnitsLoopG units units.size t = t2 at A1 A2 A3 A4 A5 A6 hT hk2
    have hgl : ∀ c ∈ gl.toList, c ∈ t2.arena.chain 0 t2.arena.sizeWards := fun c hc => by
      rw [A1, hI.chain]; exact (hI.garb c hc).1
    have hlay2 : t2.arena.Layout := by rw [A1]; exact hBt.lay
    obtain ⟨G1, G2, G3, G4, G5, G6, G7, G8⟩ := gcFold_spec gl.toList t2 hlay2 hgl
    have ei : (gcFold gl.toList t2).inconsistent = t2.inconsistent := by
      have := congrArg Solver.inconsistent G1; exact this
    have el : (gcFold gl.toList t2).level = t2.level := by have := congrArg Solver.level G1; exact this
    cases hi2 : t2.inconsistent
    case true =>
      exact ⟨fun _ => ⟨(A5 hi2).1, by rw [el]; exact (A5 hi2).2⟩, fun h => by rw [ei, hi2] at h; simp at h⟩
    case false =>
      refine ⟨fun h => by rw [ei, hi2] at h; simp at h, fun _ => ?_⟩
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := A6 hi2
      obtain ⟨t1, t2', t3⟩ := hT hi2
      have hB2 : BSt Φ t2 := hBt.mono w1 A1 w5 w4 w2 (by rw [w5]; exact A2) t3 w7 hk2
      have hB3 := hB2.gc gl.toList hgl
      have e3a : (gcFold gl.toList t2).asg = t2.asg := by have := congrArg Solver.asg G1; exact this
      have e3v : (gcFold gl.toList t2).vars = t2.vars := by have := congrArg Solver.vars G1; exact this
      have hE3 : ∀ l, (gcFold gl.toList t2).entries l = t2.entries l := fun l => by
        unfold entries watchesOf; rw [G5]
      have hB32 : ∀ a b, (gcFold gl.toList t2).BinWatched a b ↔ t2.BinWatched a b := fun a b => by
        unfold BinWatched; rw [hE3]
      have hch3 := G6.chain hlay2
      have hRT : ∀ x, t2.RootTrue x → (gcFold gl.toList t2).RootTrue x := fun x h => by
        unfold RootTrue IsTrue lvl at h ⊢; rw [e3a]; exact h
      have hRT0 : ∀ x, u0.RootTrue x → t2.RootTrue x := fun x h => w3.mono.roots x (by
        show t.RootTrue x; unfold RootTrue IsTrue lvl at h ⊢; rw [ha]; exact h)
      have hlv3 : ∀ r, (gcFold gl.toList t2).LiveRef r → t.LiveRef r ∧ r ∉ gl.toList ∧
          (gcFold gl.toList t2).clauseL r = t.clauseL r := by
        intro r hr
        have hrc : r ∈ t2.arena.chain 0 t2.arena.sizeWards := by
          have := hr.1; unfold refsL at this; rw [hch3] at this; exact this
        have hng : r ∉ gl.toList := fun h => by have := hr.2; rw [G7 r h] at this; simp at this
        have hg2 : t2.arena.garbage r = false := by
          cases e : t2.arena.garbage r
          · rfl
          · have := (G6.flags hrc).2.2 e; rw [hr.2] at this; simp at this
        refine ⟨⟨by unfold refsL; rw [← A1]; exact hrc, by rw [← A1]; exact hg2⟩, hng, ?_⟩
        rw [clauseL_eq_litsL, clauseL_eq_litsL, (G6.size hlay2 hrc).2.2, A1]
      refine ⟨hB3, by rw [e3v, w5, hv], by rw [show (gcFold gl.toList t2).outOfResources = t2.outOfResources by
          have := congrArg Solver.outOfResources G1; exact this, w6, hoor], ?_, ?_, ?_, ?_,
        fun x hx => hRT x (hRT0 x hx), ?_, fun a b hab => (hB32 a b).mpr ((w8 a b).mpr (hI.mono a b hab)),
        fun a b hab => hI.newb a b ((w8 a b).mp ((hB32 a b).mp hab)), fun r hr => ?_, fun r hr hg => ?_⟩
      · have i1 : (gcFold gl.toList t2).importLit = t2.importLit := by have := congrArg Solver.importLit G1; exact this
        have i2 : (gcFold gl.toList t2).importBits = t2.importBits := by have := congrArg Solver.importBits G1; exact this
        have i3 : (gcFold gl.toList t2).extend = t2.extend := by have := congrArg Solver.extend G1; exact this
        have j1 : t.importLit = u0.importLit := by have := congrArg Solver.importLit hI.frame; exact this
        have j2 : t.importBits = u0.importBits := by have := congrArg Solver.importBits hI.frame; exact this
        have j3 : t.extend = u0.extend := by have := congrArg Solver.extend hI.frame; exact this
        have k1 : t2.importLit = t.importLit := w3.imap.1
        have k2 : t2.importBits = t.importBits := w3.imap.2.1
        have k3 : t2.extend = t.extend := w3.imap.2.2
        exact ⟨by rw [i1, k1, j1], by rw [i2, k2, j2], by rw [i3, k3, j3]⟩
      · unfold refsL; rw [hch3, A1, hI.chain]
      · rw [e3a, ← ha]; exact t2'
      · intro v hv'
        have h7 := w7 v (by rw [hv]; exact hv')
        have h8 := hI.nvF_eq v
        have h9 : nvF (gcFold gl.toList t2).flags (gcFold gl.toList t2).asg v = nvF t2.flags t2.asg v := by
          unfold nvF; rw [G2, e3a]
        rw [h9]; exact h7.trans h8
      · have x1 : (gcFold gl.toList t2).exportMap = t2.exportMap := by have := congrArg Solver.exportMap G1; exact this
        have x2 : t.exportMap = u0.exportMap := by have := congrArg Solver.exportMap hI.frame; exact this
        rw [x1, w10, x2]
      · obtain ⟨k1, k2, k3⟩ := hlv3 r hr
        obtain ⟨-, -, -, -, -, k6, k7⟩ := sci_live hB hRB rfl hI k1
        rw [k3]; exact ⟨k6, k7 k2⟩
      · rcases hI.fate r hr hg with ⟨-, f1 | f2 | ⟨a, b, hab, ha', hb'⟩⟩ | ⟨-, -, -, -, hgl', u, hu, hin⟩ |
          ⟨f1, f2, -, f3, -, -, -, -⟩
        · exact Or.inl f1
        · exact Or.inr (Or.inl f2)
        · exact Or.inr (Or.inr (Or.inl ⟨a, b, (hB32 a b).mpr ((w8 a b).mpr hab), ha', hb'⟩))
        · obtain ⟨j, hj, ej⟩ := getElem!_of_mem hu
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hRT u (by rw [← ej]; exact w9 j hj), hin⟩)))
        · by_cases hrg : r ∈ gl.toList
          · obtain ⟨-, -, u, hu, hin⟩ := hI.garb r hrg
            obtain ⟨j, hj, ej⟩ := getElem!_of_mem hu
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hRT u (by rw [← ej]; exact w9 j hj), hin⟩)))
          · have hrc : r ∈ t2.arena.chain 0 t2.arena.sizeWards := by rw [A1, hI.chain]; exact hr
            have hw8 := G8 r hrc hrg
            have hcl3 : (gcFold gl.toList t2).clauseL r = t.clauseL r := by
              rw [clauseL_eq_litsL, clauseL_eq_litsL, (G6.size hlay2 hrc).2.2, A1]
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by unfold refsL; rw [hch3, A1, hI.chain]; exact hr,
              by rw [garbage_of_word0 hw8, A1]; exact f1⟩, by rw [redundant_of_word0 hw8, A1]; exact f2,
              fun y hy => by rw [hcl3] at hy; exact (f3 y hy).1⟩)))

end End

end Solver
end LeanKissat
