import LeanKissat.Proofs.ElimConnect

/-!
# Frames of the invariant of dense mode

The invariant of dense mode does not depend on the marks (only on their size), and only on the
`active`, `fixed` and `eliminated` flags.
-/

namespace LeanKissat
namespace Solver

section Frame
variable {Φ : (Nat → Bool) → Prop}

theorem zm_eq {m m' : ByteArray} (h : m.size = m'.size) : zm m = zm m' := by
  unfold zm; rw [h]

/-- The marks are not part of the invariant (only their size). -/
theorem DI.marks {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P conn t sb)
    (m : ByteArray) (hm : m.size = t.marks.size) : DI Φ S P conn { t with marks := m } sb := by
  have hd : dsh { t with marks := m } = dsh t := by
    show ({ t with arena := gAll t.arena, watches := t.watches.map binOnly, watching := true, marks := zm m } : Solver) = _
    rw [zm_eq hm]; rfl
  refine ⟨by rw [hd]; exact h.shd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db,
    h.act, h.ract, h.conn, h.good, h.red, h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.li, h.fr, h.taut, h.btaut, h.rclr⟩

/-- Flags with the same `active`, `fixed` and `eliminated` bits, and other statistics. -/
theorem DI.flagsStats {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P conn t sb)
    (f : U32Vec) (st : Counters) (ha : actF f = actF t.flags) (hx : fxS f = fxS t.flags) :
    DI Φ S P conn { t with flags := f, stats := st } sb := by
  have hY : SearchInv Φ ({ dsh t with flags := f, stats := st } : Solver) :=
    (sfr_of_stripX (t := { dsh t with flags := f, stats := st }) (s := dsh t) rfl rfl rfl ha hx).searchInv h.shd
  have hnv : ∀ v, nvF f t.asg v = nvF t.flags t.asg v := by
    intro v; unfold nvF; rw [ha]
  have hel : ∀ v, elimF f v = elimF t.flags v := fun v => by
    have := congrArg (fun p => (p.1 v).2) hx; exact this
  refine ⟨hY, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db,
    fun r hr hred y hy => ?_, fun r hr y hy => ?_,
    h.conn, h.good, h.red, h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.li, h.fr, h.taut, h.btaut, h.rclr⟩
  · show nvF f t.asg _ = false
    rw [hnv]; exact h.act r hr hred y hy
  · show nvF f t.asg _ = false ∨ elimF f _ = true
    rw [hnv, hel]; exact h.ract r hr y hy

end Frame

end Solver
end LeanKissat
