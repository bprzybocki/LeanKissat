import LeanKissat.Proofs.ElimNoX

/-!
# Eliminating a variable (`eliminate_variable`)

After the clauses of the variable `x` are removed, `kissat_mark_eliminated_variable` keeps the
invariant of dense mode (`DI.markElim`), and so do the pushes of the removed clauses on the
extension stack (`DI.pushes`), now that the witnesses are eliminated.
-/

namespace LeanKissat
namespace Solver

section Var
variable {Φ : (Nat → Bool) → Prop}

/-! ### Marking the variable eliminated -/

theorem markElim_shape (t : Solver) (x : UInt32) :
    t.markEliminatedVariable x = { t with
      flags := (t.markEliminatedVariable x).flags, active := (t.markEliminatedVariable x).active,
      queue := (t.markEliminatedVariable x).queue, scores := (t.markEliminatedVariable x).scores,
      importLit := (t.markEliminatedVariable x).importLit, importBits := (t.markEliminatedVariable x).importBits,
      eliminated := (t.markEliminatedVariable x).eliminated, asg := (t.markEliminatedVariable x).asg } := by
  rw [markElim_eq]
  unfold meF deactivateVariable
  simp only [setVarFlag]
  split <;> rfl

theorem dsh_markElim (t : Solver) (x : UInt32) : dsh (t.markEliminatedVariable x) = (dsh t).markEliminatedVariable x := by
  rw [markElim_eq, markElim_eq]
  have h1 : meF (dsh t) x = dsh (meF t x) := by
    unfold meF deactivateVariable dsh; simp only [setVarFlag]; split <;> rfl
  rw [h1]
  have ha : (meF t x).arena = t.arena := (meF_fields t x).2.2.2.2.1
  have hw : (meF t x).watches = t.watches := (meF_fields t x).2.2.2.2.2.1
  unfold dsh; dsimp only; rw [ha, hw]
  have hm : (meF t x).marks = t.marks := by unfold meF deactivateVariable; simp only [setVarFlag]; split <;> rfl
  rw [hm]
  have he : (meF t x).exportMap = t.exportMap := (meF_fields t x).2.2.2.2.2.2.2.1
  rfl

theorem markElim_asg_values (t : Solver) (x : UInt32) : (t.markEliminatedVariable x).asg.values = t.asg.values := by
  rw [markElim_eq]

theorem markElim_trail (t : Solver) (x : UInt32) : (t.markEliminatedVariable x).asg.trail = t.asg.trail := by
  rw [markElim_eq]

theorem markElim_aLevel (t : Solver) (x : UInt32) : (t.markEliminatedVariable x).asg.aLevel = t.asg.aLevel := by
  rw [markElim_eq]

/-- Marking a variable without clauses eliminated keeps the invariant of dense mode (without
  coverage). -/
theorem DI.markElim {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {x : UInt32}
    (hx : x.toNat < t.vars.toNat) (hact : actF t.flags x.toNat = true) (hun : asgF t.asg x.toNat = false)
    (hdb : ∀ a b, DBin t a b → IDX a ≠ x ∧ IDX b ≠ x)
    (hirr : ∀ r, t.LiveRef r → t.arena.redundant r = false → ∀ y ∈ t.clauseL r, IDX y ≠ x) :
    DI Φ (fun _ => True) P conn (t.markEliminatedVariable x) := by
  have hsh := markElim_shape t x
  have hA := h.shd.act.core
  have hfs : x.toNat < t.flags.size := by have := hA.fsize; exact Nat.lt_of_lt_of_le hx (by simpa [dsh] using this)
  generalize hM : t.markEliminatedVariable x = M at hsh
  have hfl : M.flags = (meF t x).flags := by rw [← hM, markElim_eq]
  have hval : M.asg.values = t.asg.values := by rw [← hM]; exact markElim_asg_values t x
  have htr : M.asg.trail = t.asg.trail := by rw [← hM]; exact markElim_trail t x
  have hlv : M.asg.aLevel = t.asg.aLevel := by rw [← hM]; exact markElim_aLevel t x
  have eT : ∀ y, M.IsTrue y ↔ t.IsTrue y := fun y => by unfold IsTrue; rw [hval]
  have eF : ∀ y, M.IsFalse y ↔ t.IsFalse y := fun y => by unfold IsFalse; rw [hval]
  have eTr : M.trailL = t.trailL := by unfold trailL; rw [htr]
  have ea : M.arena = t.arena := by rw [hsh]
  have ew : M.watches = t.watches := by rw [hsh]
  have ev : M.vars = t.vars := by rw [hsh]
  have hnv : ∀ v, v ≠ x.toNat → nvF M.flags M.asg v = nvF t.flags t.asg v := fun v hv => by
    unfold nvF asgF; rw [hfl, hval, (meF_ne t x v hv).1]
  have hel : elimF M.flags x.toNat = true := by rw [hfl]; exact (meF_self t x hfs).2.2
  have eL : ∀ r, M.LiveRef r ↔ t.LiveRef r := fun r => by unfold LiveRef refsL; rw [ea]
  have eC : ∀ r, M.clauseL r = t.clauseL r := fun r => by unfold clauseL; rw [ea]
  have eW : ∀ l, M.watchesOf l = t.watchesOf l := fun l => by unfold watchesOf; rw [ew]
  have eD : ∀ a b, DBin M a b ↔ DBin t a b := fun a b => by unfold DBin; rw [eW]
  -- the shadow
  have hshd : SearchInv Φ (dsh M) := by
    rw [← hM, dsh_markElim]
    refine markElim_searchInv h.shd ⟨hx, hact, hun, fun c hc l hl => ?_⟩
    rcases hc with ⟨r, hr, -⟩ | ⟨a, b, hab, rfl⟩
    · exact absurd hr (gAll_noLive h.lay _ rfl r)
    · rw [dsh_bin] at hab
      obtain ⟨h1, h2⟩ := hdb a b hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact fun e => h1 (UInt32.toNat_inj.mp e)
      · exact fun e => h2 (UInt32.toNat_inj.mp e)
  refine ⟨hshd, by rw [ea]; exact h.lay, by rw [hsh]; exact h.level, by rw [hsh]; exact h.incons,
    by rw [hsh]; exact h.dense, by rw [hsh]; exact h.p0, fun hc => by rw [hsh]; exact h.pconn hc,
    fun l hl w hw hb => ?_, fun l hl => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr hred y hy => ?_,
    fun r hr y hy => ?_, fun hc r hr hred y hy => ?_, fun r hr hred => ?_, fun r hr hred => ?_,
    CovP.of trivial, h.li.congr ea (by rw [hsh]), h.fr.congr ea (by rw [hsh]), fun r hr => ?_, fun a b hab => h.btaut a b ((eD a b).mp hab)⟩
  · rw [ev] at hl; rw [eW] at hw
    obtain ⟨k1, k2, k3⟩ := h.occ l hl w hw hb
    refine ⟨by unfold refsL; rw [ea]; exact k1, by rw [ea]; exact k2, fun hg => ?_⟩
    rw [ea] at hg; rw [eC]; exact k3 hg
  · rw [ev] at hl; rw [eW]; exact h.hiw l hl
  · rw [eL] at hr
    obtain ⟨l1, l2, l3⟩ := h.live r hr
    refine ⟨by rw [ea]; exact l1, by rw [eC]; exact l2, fun y hy => ?_⟩
    rw [eC] at hy; unfold ValidLit; rw [ev]; exact l3 y hy
  · rw [eL] at hr; rw [eC]; exact h.db r hr
  · rw [eL] at hr; rw [ea] at hred; rw [eC] at hy
    rw [hnv _ (fun e => hirr r hr hred y hy (UInt32.toNat_inj.mp e))]; exact h.act r hr hred y hy
  · rw [eL] at hr; rw [eC] at hy
    by_cases e : (IDX y).toNat = x.toNat
    · exact Or.inr (by rw [e]; exact hel)
    · rw [hnv _ e]
      rcases h.ract r hr y hy with h1 | h1
      · exact Or.inl h1
      · right; rw [hfl, (meF_ne t x _ e).2.2]; exact h1
  · rw [eL] at hr; rw [ea] at hred; rw [eC] at hy; rw [eW]
    exact h.conn hc r hr hred y hy
  · rw [eL] at hr; rw [ea] at hred
    rcases h.good r hr hred with ⟨y, hy, hyt⟩ | ⟨y, hy, hyf⟩
    · exact Or.inl ⟨y, by rw [eC]; exact hy, (eT y).mpr hyt⟩
    · refine Or.inr ⟨y, by rw [eC]; exact hy, ?_⟩
      rcases hyf with hyf | hyf
      · exact Or.inl (fun e => hyf ((eF y).mp e))
      · rw [eTr]; exact Or.inr hyf
  · rw [eL] at hr; rw [ea] at hred
    have hFF : ∀ y, FF M y ↔ FF t y := fun y => by unfold FF; rw [eF, eTr]
    rcases h.red r hr hred with ⟨y, hy, hyt⟩ | hn
    · exact Or.inl ⟨y, by rw [eC]; exact hy, (eT y).mpr hyt⟩
    · right; rw [ea, hFF, hFF]; exact hn
  · rw [eL] at hr; rw [eC]; exact h.taut r hr


/-! ### Pushing the removed clauses on the extension stack -/

/-- An extension entry for the internal literal `l` (`push_witness_literal` / `push_clause_literal`):
  the witnesses are eliminated, the other literals not never-activated. -/
def PushOK (t : Solver) (e : Extension) : Prop :=
  ∃ l, e = ⟨e.blocking, t.exportLiteral l⟩ ∧ t.ValidLit l ∧
    (e.blocking = true → t.ElimImp (t.exportMap.get! (IDX l).toNat).toNat) ∧
    (t.Imported (t.exportMap.get! (IDX l).toNat).toNat → nvF t.flags t.asg (IDX l).toNat = false)

theorem dsh_setE (t : Solver) (E : Array Extension) : dsh (setE t E) = setE (dsh t) E := rfl

theorem searchInv_pushes {t : Solver} : ∀ (Y : List Extension) (E : Array Extension),
    SearchInv Φ (setE (dsh t) E) → (∀ e ∈ Y, PushOK t e) → SearchInv Φ (setE (dsh t) ⟨E.toList ++ Y⟩) := by
  intro Y
  induction Y with
  | nil => intro E hS _; simpa using hS
  | cons e Y ih =>
    intro E hS hY
    obtain ⟨l, he, hv, hb, hn⟩ := hY e (by simp)
    have h1 := searchInv_push (s := setE (dsh t) E) hS (b := e.blocking) (l := l) hv hb hn
    have h2 : ({ setE (dsh t) E with extend := (setE (dsh t) E).extend.push ⟨e.blocking, (setE (dsh t) E).exportLiteral l⟩ } : Solver) =
        setE (dsh t) (E.push e) := by
      rw [he]; rfl
    rw [h2] at h1
    have := ih (E.push e) h1 (fun e' he' => hY e' (by simp [he']))
    simpa using this

/-- Pushing valid entries on the extension stack keeps the invariant of dense mode (without
  coverage). -/
theorem DI.pushes {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t)
    (X : List Extension) (hX : ∀ e ∈ X, PushOK t e) : DI Φ (fun _ => True) P conn (setE t ⟨t.extend.toList ++ X⟩) := by
  have hshd : SearchInv Φ (dsh (setE t ⟨t.extend.toList ++ X⟩)) := by
    rw [dsh_setE]
    exact searchInv_pushes X t.extend (by rw [show setE (dsh t) t.extend = dsh t from rfl]; exact h.shd) hX
  exact ⟨hshd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db, h.act, h.ract, h.conn,
    h.good, h.red, CovP.of trivial, h.li, h.fr, h.taut, h.btaut⟩

end Var

end Solver
end LeanKissat
