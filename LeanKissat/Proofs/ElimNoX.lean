import LeanKissat.Proofs.ElimWeaken
import LeanKissat.Proofs.ElimG

/-!
# Flushing the units does not assign the eliminated variable

After `weaken_clauses` removed the clauses of the eliminated variable `x`, the propagation of the
units (`kissat_flush_units_while_connected`) only assigns literals of clauses without `x`, so `x`
stays unassigned and the watch lists of its literals stay (`flush_noX`).
-/

namespace LeanKissat
namespace Solver

section NoX
variable {Φ : (Nat → Bool) → Prop}

theorem asg_assign_off (a : Asg) (p : Bool) (k : UInt32) (b : Bool) (u : Lit) (r : UInt32) (j : Nat)
    (h1 : u.toNat ≠ j) (h2 : (NOT u).toNat ≠ j) : (a.assign p k b u r).values.get! j = a.values.get! j := by
  simp only [Asg.assign]
  rw [ByteArray.get!_set!_ne _ _ _ _ h2, ByteArray.get!_set!_ne _ _ _ _ h1]

theorem assign_off (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (u : Lit) (r : UInt32) {l : Lit}
    (h : IDX l ≠ IDX u) : (s.assign p k b u r).asg.values.get! l.toNat = s.asg.values.get! l.toNat := by
  rw [assign_asg_eq]
  apply asg_assign_off
  · intro e; apply h; rw [UInt32.toNat_inj.mp e]
  · intro e; apply h; rw [← UInt32.toNat_inj.mp e, IDX_NOT]

theorem fastBinaryAssign_off (s : Solver) (p : Bool) (k : UInt32) (u o : Lit) {l : Lit} (h : IDX l ≠ IDX u) :
    (s.fastBinaryAssign p k u o).asg.values.get! l.toNat = s.asg.values.get! l.toNat := by
  unfold fastBinaryAssign; split <;> exact assign_off _ _ _ _ _ _ h

theorem fastBinaryAssign_wa (s : Solver) (p : Bool) (k : UInt32) (u o : Lit) :
    (s.fastBinaryAssign p k u o).watches = s.watches ∧ (s.fastBinaryAssign p k u o).arena = s.arena := by
  unfold fastBinaryAssign; split <;> exact ⟨assign_watches _ _ _ _ _ _, assign_arena _ _ _ _ _ _⟩

theorem assignReference_off (s : Solver) (u : Lit) (r : Ref) {l : Lit} (h : IDX l ≠ IDX u) :
    (s.assignReference u r).asg.values.get! l.toNat = s.asg.values.get! l.toNat :=
  assign_off _ _ _ _ _ _ h

theorem assignReference_wa (s : Solver) (u : Lit) (r : Ref) :
    (s.assignReference u r).watches = s.watches ∧ (s.assignReference u r).arena = s.arena :=
  ⟨assign_watches _ _ _ _ _ _, assign_arena _ _ _ _ _ _⟩

/-- The unit of a dense scan is a literal of the clause. -/
theorem denseScan_mem (s : Solver) (c : Ref) (n : Lit) (i nf : Nat) (u0 : Lit) :
    (nf = 0 ∨ u0 ∈ s.clauseL c) → ∀ u, s.denseScan c n i nf u0 = .cnt 1 u → u ∈ s.clauseL c := by
  fun_induction s.denseScan c n i nf u0
  all_goals (intro h0 u hu; try simp_all +zetaDelta)
  all_goals
    rename_i hi _ _ _ _ _ _ ih
    exact ih (mem_clauseL_iff.mpr ⟨_, hi, rfl⟩)



theorem assign_vsize (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (u : Lit) (r : UInt32) :
    (s.assign p k b u r).asg.values.size = s.asg.values.size := by
  rw [assign_asg_eq]; simp [Asg.assign]

theorem idx_ne_toNat {u : Lit} {v : Nat} (h : (IDX u).toNat ≠ v) : u.toNat ≠ 2 * v ∧ (NOT u).toNat ≠ 2 * v := by
  have h1 := IDX_toNat u
  have h2 := IDX_toNat (NOT u)
  rw [IDX_NOT] at h2
  constructor <;> intro e <;> omega

/-- Assigning keeps the variables that are not never-activated so. -/
theorem assign_nv (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (u : Lit) (r : UInt32)
    (hsz : u.toNat < s.asg.values.size) (hsz' : (NOT u).toNat < s.asg.values.size) (v : Nat)
    (hv : nvF s.flags s.asg v = false) : nvF (s.assign p k b u r).flags (s.assign p k b u r).asg v = false := by
  unfold nvF
  by_cases e : (IDX u).toNat = v
  · subst e
    have := assign_values_var s.asg p k b u r hsz hsz'
    rw [assign_asg_eq]; unfold asgF; simp [this]
  · obtain ⟨n1, n2⟩ := idx_ne_toNat e
    have ha : asgF (s.assign p k b u r).asg v = asgF s.asg v := by
      unfold asgF; rw [assign_asg_eq, asg_assign_off _ _ _ _ _ _ _ n1 n2]
    have hf : actF (s.assign p k b u r).flags v = actF s.flags v := by
      rw [assign_flags_eq]; split
      · exact actF_markFixed s u v (Ne.symm e)
      · rfl
    rw [ha, hf]; unfold nvF at hv; exact hv

theorem assign_actx (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (u : Lit) (r : UInt32) {x : UInt32}
    (h : IDX u ≠ x) : actF (s.assign p k b u r).flags x.toNat = actF s.flags x.toNat := by
  rw [assign_flags_eq]; split
  · exact actF_markFixed s u x.toNat (fun e => h (UInt32.toNat_inj.mp e).symm)
  · rfl

/-- The facts kept by the propagation: watches, arena with more garbage, values of `x`. -/
def NXF (W : Solver) (x : UInt32) (t : Solver) : Prop :=
  t.watches = W.watches ∧ GSet W.arena t.arena ∧
    (∀ l, IDX l = x → t.asg.values.get! l.toNat = W.asg.values.get! l.toNat) ∧
    t.asg.values.size = W.asg.values.size ∧ (∀ v, nvF W.flags W.asg v = false → nvF t.flags t.asg v = false) ∧
    actF t.flags x.toNat = actF W.flags x.toNat

theorem dwl_noX {S : Solver → Prop} {P : Nat} {conn : Bool} {W : Solver} (D : DI Φ S P conn W) {x : UInt32}
    (hxc : ∀ r, W.LiveRef r → W.arena.redundant r = false → ∀ y ∈ W.clauseL r, IDX y ≠ x)
    (hxb : ∀ a b, DBin W a b → IDX b ≠ x) (n : Lit) (ws : WVec)
    (hws : ∀ w ∈ ws.data.toList, w ∈ (W.watchesOf n).data.toList) (j : Nat) (t : Solver) :
    NXF W x t → NXF W x (denseWatchLoop n ws j t).2 := by
  have hlay := D.lay
  have hocc : ∀ w ∈ ws.data.toList, watchIsBinary w = false →
      watchRef w ∈ W.refsL ∧ W.arena.redundant (watchRef w) = false := by
    intro w hw hb
    by_cases hn : n.toNat < 2 * W.vars.toNat
    · exact ⟨(D.occ n hn w (hws w hw) hb).1, (D.occ n hn w (hws w hw) hb).2.1⟩
    · have := D.hiw n (by omega); have hw' := hws w hw; rw [this] at hw'; simp at hw'
  fun_induction denseWatchLoop n ws j t
  all_goals intro hF
  all_goals first | exact hF | (rename_i ih; exact ih hF) | skip
  case case4 i t hi w hb o v _ _ _ ih =>
    apply ih
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF
    obtain ⟨e1, e2⟩ := fastBinaryAssign_wa t t.probing 0 o n
    have hD : DBin W n o := ⟨ws[i], hws _ (wvec_mem hi), hb, rfl⟩
    have hox : IDX o ≠ x := hxb n o hD
    have hvo : W.ValidLit o := (D.dbin hD).2.2.1
    have hsz := D.core.sizes
    have ho1 : o.toNat < t.asg.values.size := by rw [h4]; have := validLit_lt hvo; unfold Sizes at hsz; omega
    have ho2 : (NOT o).toNat < t.asg.values.size := by
      rw [h4]; have := validLit_lt (validLit_not hvo); unfold Sizes at hsz; omega
    have hfa : t.fastBinaryAssign t.probing 0 o n = t.assign t.probing 0 true o
        (if (t.options.jumpreasons != 0 && (0 : UInt32) != 0 && t.classification.bigbig && t.isBinaryReason (IDX n)) = true
          then t.reasonIdx (IDX n) else n) := by
      unfold fastBinaryAssign; split <;> simp_all
    refine ⟨e1.trans h1, by rw [e2]; exact h2, fun l hl => ?_, ?_, fun v hv => ?_, ?_⟩
    · rw [fastBinaryAssign_off _ _ _ _ _ (fun e => hox (by rw [← e]; exact hl)), h3 l hl]
    · rw [hfa, assign_vsize]; exact h4
    · rw [hfa]; exact assign_nv _ _ _ _ _ _ ho1 ho2 v (h5 v hv)
    · rw [hfa, assign_actx _ _ _ _ _ _ hox]; exact h6
  case case6 i t hi w hb r hg _ ih =>
    apply ih
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF
    have hr : r ∈ W.refsL := (hocc ws[i] (wvec_mem hi) (by simpa using hb)).1
    obtain ⟨-, m2, m3, m4⟩ := markClauseAsGarbage_lf t r
    have hrt : r ∈ t.arena.chain 0 t.arena.sizeWards := by rw [h2.chain hlay]; exact hr
    obtain ⟨G, -, -⟩ := setGarbage_gset (h2.layout hlay) hrt
    refine ⟨m3.trans h1, by rw [m2]; exact h2.trans' G hlay, fun l hl => ?_, by rw [mcg_asg]; exact h4,
      fun v hv => ?_, by rw [m4]; exact h6⟩
    · rw [mcg_asg, h3 l hl]
    · unfold nvF; rw [mcg_asg, m4]; exact h5 v hv
  case case8 i t hi w hb r hg u hsc ih =>
    apply ih
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF
    obtain ⟨e1, e2⟩ := assignReference_wa t u r
    have ho := hocc ws[i] (wvec_mem hi) (by simpa using hb)
    have hu : u ∈ t.clauseL r := denseScan_mem t r n 0 0 INVALID_LIT (Or.inl rfl) u hsc
    have hcl : t.clauseL r = W.clauseL r := by
      rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (h2.size hlay ho.1).2.2
    have hgW : W.arena.garbage r = false := garbage_back h2 ho.1 (by simpa using hg)
    have hux := hxc r ⟨ho.1, hgW⟩ ho.2 u (by rw [← hcl]; exact hu)
    have hvu : W.ValidLit u := (D.live r ⟨ho.1, hgW⟩).2.2 u (by rw [← hcl]; exact hu)
    have hsz := D.core.sizes
    have hu1 : u.toNat < t.asg.values.size := by rw [h4]; have := validLit_lt hvu; unfold Sizes at hsz; omega
    have hu2 : (NOT u).toNat < t.asg.values.size := by
      rw [h4]; have := validLit_lt (validLit_not hvu); unfold Sizes at hsz; omega
    refine ⟨e1.trans h1, by rw [e2]; exact h2, fun l hl => ?_, ?_, fun v hv => ?_, ?_⟩
    · rw [assignReference_off _ _ _ (fun e => hux (by rw [← e]; exact hl)), h3 l hl]
    · show (t.assign _ _ _ _ _).asg.values.size = _; rw [assign_vsize]; exact h4
    · exact assign_nv _ _ _ _ _ _ hu1 hu2 v (h5 v hv)
    · show actF (t.assign _ _ _ _ _).flags _ = _; rw [assign_actx _ _ _ _ _ _ hux]; exact h6


theorem dpl_noX {S : Solver → Prop} {P : Nat} {conn : Bool} {W : Solver} (D : DI Φ S P conn W) {x : UInt32}
    (hxc : ∀ r, W.LiveRef r → W.arena.redundant r = false → ∀ y ∈ W.clauseL r, IDX y ≠ x)
    (hxb : ∀ a b, DBin W a b → IDX b ≠ x) (bound : Nat) (t : Solver) (i : Nat) :
    NXF W x t → NXF W x (densePropagateLoopG bound t i).2.1 := by
  have key : ∀ (t t' : Solver) (lit : Lit) (res : Bool), NXF W x t → t.densePropagateLiteral lit = (res, t') →
      NXF W x t' := by
    intro t t' lit res hF he
    have := dwl_noX D hxc hxb (NOT lit) (t.watchesOf (NOT lit)) (fun w hw => by
      unfold watchesOf at hw ⊢; rw [hF.1] at hw; exact hw) 0 t hF
    unfold densePropagateLiteral at he
    rw [he] at this; exact this
  fun_induction densePropagateLoopG bound t i
  all_goals intro hF
  all_goals first | exact hF | skip
  case case1 t i h lit res t' he hh => exact key t t' lit res hF he
  case case2 t i h lit res t' he hh ih => exact ih (key t t' lit res hF he)

theorem densePropagate_noX {S : Solver → Prop} {P : Nat} {conn : Bool} {W : Solver} (D : DI Φ S P conn W) {x : UInt32}
    (hxc : ∀ r, W.LiveRef r → W.arena.redundant r = false → ∀ y ∈ W.clauseL r, IDX y ≠ x)
    (hxb : ∀ a b, DBin W a b → IDX b ≠ x) (t : Solver) (hF : NXF W x t) : NXF W x t.densePropagateG.2 := by
  unfold densePropagateG
  dsimp only
  have := dpl_noX D hxc hxb t.vars.toNat t t.propagate hF
  generalize densePropagateLoopG t.vars.toNat t t.propagate = r at this ⊢
  obtain ⟨res, t1, i⟩ := r
  obtain ⟨h1, h2, h3⟩ := this
  split
  · exact ⟨h1, h2, h3⟩
  · exact ⟨h1, h2, h3⟩

theorem eliminateClause_watches (t : Solver) (c : Ref) (l : Lit) : (t.eliminateClause c l).watches = t.watches := by
  obtain ⟨hp, hS⟩ := updateAfterRemovingClause_sched (t.markClauseAsGarbage c) c l
  have hE : t.eliminateClause c l = { t.markClauseAsGarbage c with schedule := hp } := hS
  rw [hE]; exact (markClauseAsGarbage_lf t c).2.2.1

theorem eliminateClause_actF (t : Solver) (c : Ref) (l : Lit) : actF (t.eliminateClause c l).flags = actF t.flags := by
  obtain ⟨hp, hS⟩ := updateAfterRemovingClause_sched (t.markClauseAsGarbage c) c l
  have hE : t.eliminateClause c l = { t.markClauseAsGarbage c with schedule := hp } := hS
  rw [hE]; exact (markClauseAsGarbage_lf t c).2.2.2

theorem fuw_wa (unit : Lit) (ws : WVec) (p : Nat) (out : Array UInt32) (s : Solver) :
    (flushUnitWatches unit ws p out s).2.watches = s.watches ∧ (flushUnitWatches unit ws p out s).2.asg = s.asg ∧
    actF (flushUnitWatches unit ws p out s).2.flags = actF s.flags := by
  fun_induction flushUnitWatches unit ws p out s
  · rename_i t _ _ _ _ t' ih
    have hs : SchedOnly t' t := by
      show SchedOnly (if _ then _ else t) t
      split
      · exact updateAfterRemovingVariable_sched t _
      · exact SchedOnly.refl t
    obtain ⟨hp, e⟩ := hs
    refine ⟨ih.1.trans ?_, ih.2.1.trans ?_, ih.2.2.trans ?_⟩ <;> rw [e]
  · rename_i t _ _ _ _ t' ih
    have hk : t'.watches = t.watches ∧ t'.asg = t.asg ∧ actF t'.flags = actF t.flags := by
      show (if _ then t.eliminateClause _ unit else t).watches = t.watches ∧ (if _ then t.eliminateClause _ unit else t).asg = t.asg ∧
        actF (if _ then t.eliminateClause _ unit else t).flags = actF t.flags
      split
      · exact ⟨eliminateClause_watches t _ unit, congrArg (·.2.2.2.2.1) (eliminateClause_key t _ unit),
          eliminateClause_actF t _ unit⟩
      · exact ⟨rfl, rfl, rfl⟩
    exact ⟨ih.1.trans hk.1, ih.2.1.trans hk.2.1, ih.2.2.trans hk.2.2⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem modifyWatches_other (s : Solver) (u : Lit) (f : WVec → WVec) {l : Lit} (h : l ≠ u) :
    (s.modifyWatches u f).watchesOf l = s.watchesOf l := by
  by_cases hu : u.toNat < s.watches.size
  · rw [modifyWatches_watchesOf s u f hu, ite_eq_right h]
  · unfold modifyWatches watchesOf
    congr 1
    apply Array.ext (by simp)
    intro k h1 h2
    rw [Array.getElem_modify]
    split
    · rename_i e; subst e; exact absurd h2 hu
    · rfl

theorem ful_noX (e : Nat) (x : UInt32) (i : Nat) (t : Solver) :
    (∀ k, i ≤ k → k < e → IDX (t.asg.trail.get! k) ≠ x) →
    (flushUnitsLoop e i t).asg = t.asg ∧ (∀ l, IDX l = x → (flushUnitsLoop e i t).watchesOf l = t.watchesOf l) ∧
    actF (flushUnitsLoop e i t).flags = actF t.flags := by
  fun_induction flushUnitsLoop e i t
  · rename_i i t hi u ws hz ih
    intro hk
    exact ih (fun k h1 h2 => hk k (by omega) h2)
  · rename_i i t hi u ws hz out t1 hfu t2 ih
    intro hk
    have hw1 := fuw_wa u ws 0 #[] t
    rw [hfu] at hw1
    obtain ⟨w1, a1, f1⟩ := hw1
    have ha2 : t2.asg = t.asg := by
      show (if out.size == ws.size then t1 else t1.modifyWatches u (fun _ => ⟨out⟩)).asg = _
      split
      · exact a1
      · exact a1
    have hf2 : actF t2.flags = actF t.flags := by
      show actF (if out.size == ws.size then t1 else t1.modifyWatches u (fun _ => ⟨out⟩)).flags = _
      split
      · exact f1
      · exact f1
    have hu : IDX u ≠ x := hk i (Nat.le_refl _) hi
    obtain ⟨I1, I2, I3⟩ := ih (fun k h1 h2 => by rw [ha2]; exact hk k (by omega) h2)
    refine ⟨I1.trans ha2, fun l hl => ?_, I3.trans hf2⟩
    rw [I2 l hl]
    have hlu : l ≠ u := fun e' => hu (by rw [← e']; exact hl)
    show (if out.size == ws.size then t1 else t1.modifyWatches u (fun _ => ⟨out⟩)).watchesOf l = _
    split
    · unfold watchesOf; rw [w1]
    · rw [modifyWatches_other _ _ _ hlu]; unfold watchesOf; rw [w1]
  · intro _; exact ⟨rfl, fun _ _ => rfl, rfl⟩


/-- Flushing the units does not touch the eliminated variable. -/
theorem flush_noX {S : Solver → Prop} {P : Nat} {conn : Bool} {W : Solver} (D : DI Φ S P conn W) {x : UInt32}
    (hxc : ∀ r, W.LiveRef r → W.arena.redundant r = false → ∀ y ∈ W.clauseL r, IDX y ≠ x)
    (hxb : ∀ a b, DBin W a b → IDX b ≠ x) (hun : ∀ l, IDX l = x → ¬ W.IsTrue l) :
    (∀ l, IDX l = x → W.flushUnitsWhileConnectedG.asg.values.get! l.toNat = W.asg.values.get! l.toNat) ∧
    (∀ l, IDX l = x → W.flushUnitsWhileConnectedG.watchesOf l = W.watchesOf l) ∧
    (∀ v, nvF W.flags W.asg v = false → nvF W.flushUnitsWhileConnectedG.flags W.flushUnitsWhileConnectedG.asg v = false) ∧
    actF W.flushUnitsWhileConnectedG.flags x.toNat = actF W.flags x.toNat := by
  have hN := densePropagate_noX D hxc hxb W ⟨rfl, GSet.refl' _, fun _ _ => rfl, rfl, fun _ h => h, rfl⟩
  have DP := densePropagate_spec D
  unfold flushUnitsWhileConnectedG
  dsimp only
  split
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, rfl⟩
  · generalize W.densePropagateG = r at hN DP ⊢
    obtain ⟨res, t⟩ := r
    obtain ⟨h1, -, h3, -, h5, h6⟩ := hN
    have hwt : ∀ l, t.watchesOf l = W.watchesOf l := fun l => by unfold watchesOf; rw [h1]
    cases res
    · exact ⟨h3, fun l _ => hwt l, h5, h6⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      obtain ⟨⟨P', D1, -⟩, -, -⟩ := DP.1 rfl
      have hc : t.Core := D1.core
      have hk : ∀ k, W.propagate ≤ k → k < t.asg.trail.size → IDX (t.asg.trail.get! k) ≠ x := by
        intro k _ hk e
        have hm := trail_get!_some t hk
        have ht : t.IsTrue (t.asg.trail.get! k) := hc.trailTrue _ (List.mem_of_getElem? hm)
        apply hun _ e
        unfold IsTrue at ht ⊢; rw [← h3 _ e]; exact ht
      obtain ⟨F1, F2, F3⟩ := ful_noX t.asg.trail.size x W.propagate t hk
      refine ⟨fun l hl => ?_, fun l hl => by rw [F2 l hl, hwt], fun v hv => ?_, by rw [F3]; exact h6⟩
      · rw [F1]; exact h3 l hl
      · unfold nvF; rw [F1, F3]; exact h5 v hv


/-! ### The pushed clauses cover the clauses of the literal -/

theorem ecl_congr {s t : Solver} (hk : EBKey t = EBKey s) (hG : GSet s.arena t.arena) (hlay : s.arena.Layout)
    (lit : Lit) (w : UInt32) (hw : watchIsBinary w = false → watchRef w ∈ s.refsL) : ecl t lit w = ecl s lit w := by
  have ha : t.asg = s.asg := congrArg (·.2.2.2.2.1) hk
  have he : t.exportMap = s.exportMap := congrArg (·.2.1) hk
  have hv : ∀ o, t.value o = s.value o := fun o => by unfold value; rw [ha]
  have hx : ∀ o, t.exportLiteral o = s.exportLiteral o := fun o => by unfold exportLiteral; rw [he]
  have hp : pcI t = pcI s := by funext o; unfold pcI; rw [hv, hx]
  unfold ecl
  split
  · rw [hp]
  · rename_i hb
    have hr := hw (by simpa using hb)
    have hl : t.arena.lits (watchRef w) = s.arena.lits (watchRef w) := by
      apply Array.ext'
      rw [lits_toList, lits_toList]
      exact (hG.size hlay hr).2.2
    rw [hl, hp]

theorem wcl_congrG {s t : Solver} (hG : GSet s.arena t.arena) (hlay : s.arena.Layout)
    (lit : Lit) (w : UInt32) (hw : watchIsBinary w = false → watchRef w ∈ s.refsL) : wcl t lit w = wcl s lit w := by
  unfold wcl
  split
  · rfl
  · rename_i hb
    rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (hG.size hlay (hw (by simpa using hb))).2.2

theorem wcs_cover {lit : Lit} {ws : WVec} {s0 : Solver} (hc0 : s0.Core) (hlay : s0.arena.Layout)
    (hun : ¬ s0.IsTrue lit) (hocc : ∀ k (hk : k < ws.size), watchIsBinary ws[k] = false → watchRef ws[k] ∈ s0.refsL) :
    ∀ m p t, ws.size - p = m → EBKey t = EBKey s0 → GSet s0.arena t.arena →
      ∀ q (hq : q < ws.size), p ≤ q → (watchIsBinary ws[q] = true ∨ t.LiveRef (watchRef ws[q])) →
        (∃ y ∈ wcl s0 lit ws[q], y ≠ lit ∧ s0.IsTrue y) ∨ ecl s0 lit ws[q] ∈ wcs lit ws p t := by
  intro m
  induction m with
  | zero => intro p t hm _ _ q hq hpq; omega
  | succ m ih =>
    intro p t hm hk hG q hq hpq hl
    have hp : p < ws.size := by omega
    have ha : t.asg = s0.asg := congrArg (·.2.2.2.2.1) hk
    have hvt : t.vars = s0.vars := congrArg (·.2.2.2.2.2.1) hk
    have hct : t.Core := core_congr ha hvt hc0
    have hch : t.refsL = s0.refsL := hG.chain hlay
    have hT : ∀ y, t.IsTrue y ↔ s0.IsTrue y := fun y => by unfold IsTrue; rw [ha]
    rw [wcs.eq_1 lit ws p t, dite_eq_left hp]
    split
    · rename_i hb
      have hk' : EBKey (t.eliminateBinary lit (watchLit ws[p])) = EBKey s0 := (eliminateBinary_key _ _ _).trans hk
      obtain ⟨F, St, H, hsh, -, -⟩ := eliminateBinary_shape t lit (watchLit ws[p])
      have hG' : GSet s0.arena (t.eliminateBinary lit (watchLit ws[p])).arena := by rw [hsh]; exact hG
      rcases Nat.eq_or_lt_of_le hpq with e | hlt
      · subst e
        split
        · right; rw [ecl_congr hk hG hlay lit _ (fun h => absurd hb (by rw [h]; simp))]; simp
        · rename_i hvp
          have hvp' : vPos (t.value (watchLit ws[p])) = true := by simpa using hvp
          left
          refine ⟨watchLit ws[p], by unfold wcl; rw [ite_eq_left hb]; simp, fun e => hun ?_, (hT _).mp ((vpos_val hct _).mp hvp')⟩
          rw [← e]; exact (hT _).mp ((vpos_val hct _).mp hvp')
      · have hl' : watchIsBinary ws[q] = true ∨ (t.eliminateBinary lit (watchLit ws[p])).LiveRef (watchRef ws[q]) := by
          rcases hl with h | h
          · exact Or.inl h
          · right; rw [hsh]; exact h
        rcases ih (p + 1) _ (by omega) hk' hG' q hq hlt hl' with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_append_right _ h)
    · rename_i hb
      have hb' : watchIsBinary ws[p] = false := by simpa using hb
      split
      · rename_i hg
        rcases Nat.eq_or_lt_of_le hpq with e | hlt
        · subst e
          rcases hl with h | h
          · rw [h] at hb'; simp at hb'
          · rw [h.2] at hg; simp at hg
        · exact ih (p + 1) t (by omega) hk hG q hq hlt hl
      · rename_i hg
        generalize hcdef : watchRef ws[p] = c at hg
        have hk' : EBKey (t.eliminateClause c lit) = EBKey s0 := (eliminateClause_key _ _ _).trans hk
        obtain ⟨hp', hS⟩ := updateAfterRemovingClause_sched (t.markClauseAsGarbage c) c lit
        have hE : t.eliminateClause c lit = { t.markClauseAsGarbage c with schedule := hp' } := hS
        obtain ⟨-, m2, -, -⟩ := markClauseAsGarbage_lf t c
        have hea : (t.eliminateClause c lit).arena = t.arena.setGarbage c true := by rw [hE]; exact m2
        -- the clause of position `p` is a clause of the state
        have hc0 : c ∈ s0.refsL := by rw [← hcdef]; exact hocc p hp hb'
        have hcr : c ∈ t.arena.chain 0 t.arena.sizeWards := by show c ∈ t.refsL; rw [hch]; exact hc0
        obtain ⟨G, hgc, hother⟩ := setGarbage_gset (hG.layout hlay) hcr
        have hG' : GSet s0.arena (t.eliminateClause c lit).arena := by rw [hea]; exact hG.trans' G hlay
        have he0 : ecl t lit ws[p] = ecl s0 lit ws[p] := ecl_congr hk hG hlay lit _ (fun _ => hocc p hp hb')
        -- the handled clause of position `p`
        have hpos : (∃ y ∈ wcl s0 lit ws[p], y ≠ lit ∧ s0.IsTrue y) ∨
            ecl s0 lit ws[p] ∈ ((if (!t.hasTrueLit c 0) = true then [ecl t lit ws[p]] else []) ++
              wcs lit ws (p + 1) (t.eliminateClause c lit)) := by
          split
          · right; rw [he0]; simp
          · rename_i hv
            have hv' : t.hasTrueLit c 0 = true := by simpa using hv
            obtain ⟨y, hy, hyt⟩ := hasTrueLit_spec hct c _ 0 rfl hv'
            have hcl : t.clauseL c = s0.clauseL c := by
              rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (hG.size hlay hc0).2.2
            left
            refine ⟨y, ?_, fun e => hun (by rw [← e]; exact (hT y).mp hyt), (hT y).mp hyt⟩
            unfold wcl; rw [ite_eq_right (by simpa using hb'), hcdef, ← hcl]; exact hy
        rcases Nat.eq_or_lt_of_le hpq with e | hlt
        · subst e; exact hpos
        · by_cases hbq : watchIsBinary ws[q] = true
          · rcases ih (p + 1) _ (by omega) hk' hG' q hq hlt (Or.inl hbq) with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_append_right _ h)
          · by_cases eq : watchRef ws[q] = c
            · -- the same clause as at position `p`
              have hbq' : watchIsBinary ws[q] = false := by simpa using hbq
              have e1 : wcl s0 lit ws[q] = wcl s0 lit ws[p] := by unfold wcl; rw [ite_eq_right hbq, ite_eq_right hb, eq, hcdef]
              have e2 : ecl s0 lit ws[q] = ecl s0 lit ws[p] := by unfold ecl; rw [ite_eq_right hbq, ite_eq_right hb, eq, hcdef]
              rw [e1, e2]; exact hpos
            · have hl' : (t.eliminateClause c lit).LiveRef (watchRef ws[q]) := by
                rcases hl with h | h
                · exact absurd h hbq
                · refine ⟨by unfold refsL; rw [hea, G.chain (hG.layout hlay)]; exact h.1, ?_⟩
                  rw [hea, garbage_of_word0 (hother _ h.1 eq)]; exact h.2
              rcases ih (p + 1) _ (by omega) hk' hG' q hq hlt (Or.inr hl') with h | h
              · exact Or.inl h
              · exact Or.inr (List.mem_append_right _ h)


theorem wcs_mem {lit : Lit} {ws : WVec} {s0 : Solver} (hlay : s0.arena.Layout)
    (hocc : ∀ k (hk : k < ws.size), watchIsBinary ws[k] = false → watchRef ws[k] ∈ s0.refsL) :
    ∀ m p t, ws.size - p = m → EBKey t = EBKey s0 → GSet s0.arena t.arena →
      ∀ C ∈ wcs lit ws p t, ∃ q, ∃ hq : q < ws.size, p ≤ q ∧
        (watchIsBinary ws[q] = true ∨ s0.LiveRef (watchRef ws[q])) ∧ C = ecl s0 lit ws[q] := by
  intro m
  induction m with
  | zero =>
    intro p t hm _ _ C hC
    rw [wcs.eq_1 lit ws p t, dite_eq_right (by omega)] at hC; simp at hC
  | succ m ih =>
    intro p t hm hk hG C hC
    have hp : p < ws.size := by omega
    rw [wcs.eq_1 lit ws p t, dite_eq_left hp] at hC
    split at hC
    · rename_i hb
      have hk' : EBKey (t.eliminateBinary lit (watchLit ws[p])) = EBKey s0 := (eliminateBinary_key _ _ _).trans hk
      obtain ⟨F, St, H, hsh, -, -⟩ := eliminateBinary_shape t lit (watchLit ws[p])
      have hG' : GSet s0.arena (t.eliminateBinary lit (watchLit ws[p])).arena := by rw [hsh]; exact hG
      rcases List.mem_append.mp hC with h1 | h1
      · split at h1
        · simp only [List.mem_singleton] at h1
          exact ⟨p, hp, Nat.le_refl _, Or.inl hb, by rw [h1]; exact ecl_congr hk hG hlay lit _ (fun h => absurd hb (by rw [h]; simp))⟩
        · simp at h1
      · obtain ⟨q, hq, h2, h3, h4⟩ := ih (p + 1) _ (by omega) hk' hG' C h1
        exact ⟨q, hq, by omega, h3, h4⟩
    · rename_i hb
      have hb' : watchIsBinary ws[p] = false := by simpa using hb
      split at hC
      · obtain ⟨q, hq, h2, h3, h4⟩ := ih (p + 1) t (by omega) hk hG C hC
        exact ⟨q, hq, by omega, h3, h4⟩
      · rename_i hg
        generalize hcdef : watchRef ws[p] = c at hg hC
        have hk' : EBKey (t.eliminateClause c lit) = EBKey s0 := (eliminateClause_key _ _ _).trans hk
        obtain ⟨hp', hS⟩ := updateAfterRemovingClause_sched (t.markClauseAsGarbage c) c lit
        have hE : t.eliminateClause c lit = { t.markClauseAsGarbage c with schedule := hp' } := hS
        obtain ⟨-, m2, -, -⟩ := markClauseAsGarbage_lf t c
        have hea : (t.eliminateClause c lit).arena = t.arena.setGarbage c true := by rw [hE]; exact m2
        have hc0 : c ∈ s0.refsL := by rw [← hcdef]; exact hocc p hp hb'
        have hch : t.refsL = s0.refsL := hG.chain hlay
        have hcr : c ∈ t.arena.chain 0 t.arena.sizeWards := by show c ∈ t.refsL; rw [hch]; exact hc0
        obtain ⟨G, -, -⟩ := setGarbage_gset (hG.layout hlay) hcr
        have hG' : GSet s0.arena (t.eliminateClause c lit).arena := by rw [hea]; exact hG.trans' G hlay
        rcases List.mem_append.mp hC with h1 | h1
        · split at h1
          · simp only [List.mem_singleton] at h1
            refine ⟨p, hp, Nat.le_refl _, Or.inr ⟨by rw [hcdef]; exact hc0, ?_⟩, ?_⟩
            · rw [hcdef]; exact garbage_back hG hc0 (by simpa using hg)
            · rw [h1]; exact ecl_congr hk hG hlay lit _ (fun _ => hocc p hp hb')
          · simp at h1
        · obtain ⟨q, hq, h2, h3, h4⟩ := ih (p + 1) _ (by omega) hk' hG' C h1
          exact ⟨q, hq, by omega, h3, h4⟩

end NoX


end Solver
end LeanKissat
