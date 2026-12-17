import LeanKissat.Proofs.ProbeBF
import LeanKissat.Proofs.CongSub
import LeanKissat.Proofs.ElimResumeInv
import LeanKissat.Proofs.FactorStart
import LeanKissat.Proofs.CallGEq
import LeanKissat.Proofs.BpftNoConf
import LeanKissat.Proofs.ElimRound

/-!
# Resuming sparse mode at the root with units on the trail

`kissat_resume_sparse_mode` (dense.c) after a dense phase that started from the root state `u`:
the connected large clauses are flushed, the saved irredundant binary clauses are watched again,
the large clauses are watched (`kissat_watch_large_clauses`, which sorts their literals) and the
whole trail is propagated again (`kissat_reset_propagate`).

`Walk.resume_spec` covers an empty trail. Here the trail of `u` may hold root units, all
propagated (`u.propagate = u.trailL.length`). Every clause of the resumed state is a clause of
`u`, so it is satisfied at the root or has two non-false literals, and propagating the trail again
assigns nothing: every clause is closed under unit propagation in `u` (`inDB_unit`), so the
propagation only assigns literals true in `u` (`PropOut.sub`) and finds no conflict.
-/

namespace LeanKissat
namespace Solver
namespace RR
open _root_.LeanKissat.Arena

variable {Φ : (Nat → Bool) → Prop}

/-! ### The rebuilt state of a propagated root state -/

section Rebuild
variable {u : Solver} {q : ByteArray} {A : Arena} {W : Array WVec} {P : List (Lit × Lit)}

theorem lvl0_true (hS : SearchInv Φ u) (h0 : u.level = 0) {l : Lit} (hl : u.IsTrue l) : u.lvl l = 0 := by
  have := hS.inv.levelOK.trueLe l hl; rw [h0] at this; simpa using this

/-- The watch invariant of the rebuilt state at the full propagation position. -/
theorem invS (h : RebuildPre u A W P) (hS : SearchInv Φ u) (h0 : u.level = 0)
    (hp : u.propagate = u.trailL.length)
    {c : List Lit} (hc : (rebuilt u q A W).InDB c) : (rebuilt u q A W).InvS c := by
  have hpF : ∀ w k, (rebuilt u q A W).PropFalseAt (rebuilt u q A W).propagate w k → u.IsFalse w :=
    fun w k hf => hf.1
  rcases h.inDB hS.inv hc with ⟨r, hlu, hg, rfl, hperm⟩ | ⟨a, b, rfl, _, ha, hb⟩
  · obtain ⟨h3, hnd, _, _, _, _, _⟩ := hS.inv.ws.live r hlu
    obtain ⟨_, hsz, _, hperm, k0, k1⟩ := h.live r hlu.1 hg
    -- in `u`, the clause has a true literal or two non-false watches
    have hTW : (∃ t ∈ u.arena.litsL r, u.IsTrue t) ∨
        (¬ u.IsFalse (u.arena.lit r 0) ∧ ¬ u.IsFalse (u.arena.lit r 1)) := by
      have hI : u.InvS (u.arena.litsL r) := hS.invS _ (Or.inl ⟨r, hlu, rfl⟩)
      obtain ⟨x0, x1, x2, rs, hv⟩ : ∃ x0 x1 x2 rs, u.arena.litsL r = x0 :: x1 :: x2 :: rs := by
        have hlen : 3 ≤ (u.arena.litsL r).length := by rw [length_litsL]; exact h3
        rcases hv : u.arena.litsL r with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rs⟩⟩⟩
        · rw [hv] at hlen; simp at hlen
        · rw [hv] at hlen; simp at hlen
        · rw [hv] at hlen; simp at hlen
        · exact ⟨x0, x1, x2, rs, rfl⟩
      obtain ⟨e0, e1⟩ := litsL_cons2 hv
      have hroot : ∀ w, (w = x0 ∨ w = x1) → u.IsFalse w → ∃ t ∈ u.arena.litsL r, u.IsTrue t := by
        intro w hw hf
        obtain ⟨k, hpf⟩ := Closure.propFalse_of_root hS.inv h0 hp hf
        obtain ⟨t, htm, htt, _⟩ := hI.watch hv hw hpf
        exact ⟨t, htm, htt⟩
      by_cases f0 : u.IsFalse (u.arena.lit r 0)
      · exact Or.inl (hroot _ (Or.inl e0) f0)
      · by_cases f1 : u.IsFalse (u.arena.lit r 1)
        · exact Or.inl (hroot _ (Or.inr e1) f1)
        · exact Or.inr ⟨f0, f1⟩
    have hT0 : ∀ t ∈ u.arena.litsL r, u.IsTrue t → u.lvl t = 0 := fun t _ htt => lvl0_true hS h0 htt
    have hne01 : u.arena.lit r 0 ≠ u.arena.lit r 1 := by
      intro e
      have hnd' : (u.arena.litsL r).Nodup := hnd
      have g0' : (u.arena.litsL r)[0]'(by rw [length_litsL]; omega) = u.arena.lit r 0 := getElem_litsL _ _ _ _
      have g1' : (u.arena.litsL r)[1]'(by rw [length_litsL]; omega) = u.arena.lit r 1 := getElem_litsL _ _ _ _
      have := (List.Nodup.getElem_inj hnd').mp (g0'.trans (e.trans g1'.symm))
      omega
    have hm0 : u.arena.lit r 0 ∈ u.arena.litsL r := lit_mem_litsL _ _ _ (by omega)
    have hm1 : u.arena.lit r 1 ∈ u.arena.litsL r := lit_mem_litsL _ _ _ (by omega)
    refine ⟨fun w0 w1 rest hc k f1 => ?_, fun w0 w1 z rest hc k f0 => ?_⟩
    · obtain ⟨_, e1⟩ := litsL_cons2 hc
      rcases hTW with ⟨t, htm, htt⟩ | ⟨g0, g1⟩
      · exact ⟨t, hperm.mem_iff.mpr htm, htt, show u.lvl t ≤ k by have := hT0 t htm htt; omega⟩
      · exact absurd (by rw [e1]; exact hpF _ _ f1) (k1 h3 ⟨_, hm0, _, hm1, hne01, g0, g1⟩)
    · obtain ⟨e0, _⟩ := litsL_cons2 hc
      rcases hTW with ⟨t, htm, htt⟩ | ⟨g0, g1⟩
      · exact ⟨t, hperm.mem_iff.mpr htm, htt, show u.lvl t ≤ k by have := hT0 t htm htt; omega⟩
      · exact absurd (by rw [e0]; exact hpF _ _ f0) (k0 ⟨_, hm0, g0⟩)
  · refine ⟨fun a' b' rest hc k f => ?_, fun w0 w1 z rest hc => by simp at hc⟩
    simp at hc; obtain ⟨_, rfl, _⟩ := hc
    exact absurd hb (value_ne_of_isFalse (hpF _ _ f))

/-- A false literal of a watched binary clause at a propagated root state: the clause has a true
  root-level literal. -/
theorem root_of_binary {s : Solver} (hS : SearchInv Φ s) (h0 : s.level = 0)
    (hp : s.propagate = s.trailL.length) {a b : Lit} (hab : s.BinWatched a b) (hfb : s.IsFalse b) :
    ∃ x ∈ [a, b], s.IsTrue x ∧ s.lvl x = 0 := by
  obtain ⟨k, hpf⟩ := Closure.propFalse_of_root hS.inv h0 hp hfb
  obtain ⟨x, hx, hxt, _⟩ := (hS.invS [a, b] (Or.inr ⟨a, b, hab, rfl⟩)).second rfl hpf
  exact ⟨x, hx, hxt, lvl0_true hS h0 hxt⟩

theorem irrMono (h : RebuildPre u A W P) (hS : SearchInv Φ u) (h0 : u.level = 0)
    (hp : u.propagate = u.trailL.length) : IrrMono u (rebuilt u q A W) := by
  have hrt : ∀ l, u.IsTrue l → (rebuilt u q A W).RootTrue l := fun l hl => ⟨hl, lvl0_true hS h0 hl⟩
  refine IrrMono.mk' (fun d hd => ?_) (fun l hl => hl)
  rcases hd with ⟨r, hlu, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
  · cases hg : A.garbage r
    · obtain ⟨hred', _, _, hperm, _⟩ := h.live r hlu.1 hg
      refine Or.inr ⟨A.litsL r, Or.inl ⟨r, ⟨by rw [rebuilt_refsL, h.chain]; exact hlu.1, hg⟩, ?_, rfl⟩,
        fun x hx => hperm.subset hx⟩
      show A.redundant r = false; rw [hred', hred]
    · obtain ⟨_, l, hl, hlt⟩ := h.gsat r hlu.1 hg hlu.2
      exact Or.inl ⟨l, hl, hrt l hlt⟩
  · have hbw := hS.inv.ws.bin a b hab
    have hdom : ∀ x, u.value x = 0 ∨ u.IsTrue x ∨ u.IsFalse x := fun x => hS.inv.core.domain x.toNat
    rcases hdom a with hva | hta | hfa
    · rcases hdom b with hvb | htb | hfb
      · right
        refine ⟨[a, b], Or.inr ⟨a, b, h.bin_of hS.inv ?_, rfl⟩, fun x hx => hx⟩
        have hne : a ≠ b := hbw.2.2.2
        rcases Nat.lt_or_gt_of_ne (fun e => hne (UInt32.toNat_inj.mp e)) with hlt | hlt
        · exact Or.inl (h.pcomp a b hab hva hvb (UInt32.lt_iff_toNat_lt.mpr hlt))
        · exact Or.inr (h.pcomp b a hbw.1 hvb hva (UInt32.lt_iff_toNat_lt.mpr hlt))
      · exact Or.inl ⟨b, by simp, hrt b htb⟩
      · obtain ⟨x, hx, hxt, _⟩ := root_of_binary hS h0 hp hab hfb
        exact Or.inl ⟨x, hx, hrt x hxt⟩
    · exact Or.inl ⟨a, by simp, hrt a hta⟩
    · obtain ⟨x, hx, hxt, _⟩ := root_of_binary hS h0 hp hbw.1 hfa
      have hx' : x ∈ [a, b] := by
        rcases (by simpa using hx : x = b ∨ x = a) with e | e <;> simp [e]
      exact Or.inl ⟨x, hx', hrt x hxt⟩

/-- The search invariant of the rebuilt state of a propagated root state. -/
theorem searchInv (h : RebuildPre u A W P) (hS : SearchInv Φ u) (h0 : u.level = 0)
    (hp : u.propagate = u.trailL.length) : SearchInv Φ (rebuilt u q A W) := by
  have hup := sinv_phase u q hS.inv
  have hlv0 : ∀ l, u.IsTrue l → ¬ 0 < u.lvl l := fun l hl => by
    have := lvl0_true hS h0 hl; omega
  have hL := hS.inv.levelOK
  have hxr : XInv (rebuilt u q A W) := by
    have hm : ∀ x, x ∈ (rebuilt u q A W).refsL ↔ x ∈ u.refsL := fun x => by
      show x ∈ A.chain 0 A.sizeWards ↔ x ∈ u.arena.chain 0 u.arena.sizeWards; rw [h.chain]
    have hLS : LiveSub u (rebuilt u q A W) := fun x hx => by
      have hx1 : x ∈ u.refsL := (hm x).mp hx.1
      have hg : u.arena.garbage x = false := by
        cases e : u.arena.garbage x
        · rfl
        · have h1 := h.gmono x hx1 e
          have h2 : A.garbage x = false := hx.2
          rw [h2] at h1; exact absurd h1 (by simp)
      exact ⟨⟨hx1, hg⟩, (h.live x hx1 hx.2).1⟩
    refine ⟨hS.x.li.mono (s := u) rfl hLS, hS.x.fr.mono (s := u) rfl hLS (fun x hx => (hm x).mpr hx), fun x hx => ?_,
      fun a b hab => ?_, hS.x.rclr.mono (fun x hx => ⟨(hLS x hx).1, h.rsn x ((hm x).mp hx.1)⟩)⟩
    · have hx1 : x ∈ u.refsL := (hm x).mp hx.1
      rw [clauseL_eq_litsL]
      have hpx := (h.live x hx1 hx.2).2.2.2.1
      have := hS.x.taut x (hLS x hx).1
      rw [clauseL_eq_litsL] at this
      exact this.perm hpx
    · unfold BinWatched entries watchesOf at hab
      change WEntry.bin b ∈ parseWatches (W[a.toNat]!).data.toList at hab
      by_cases ha : a.toNat < 2 * u.vars.toNat
      · obtain ⟨B, E, hBE, hB, -, hE, -⟩ := h.low a ha
        rw [hBE] at hab
        rcases List.mem_append.mp hab with h1 | h1
        · obtain ⟨b', e, hpp⟩ := hB _ h1
          cases e
          rcases hpp with hpp | hpp
          · exact hS.x.btaut a b (h.psound _ hpp).1
          · intro e; apply hS.x.btaut b a (h.psound _ hpp).1; rw [e, NOT_NOT]
        · obtain ⟨x, -, -, h2 | h2⟩ := hE _ h1 <;> exact absurd h2.1 (by simp)
      · rw [h.high a (by omega)] at hab; exact hS.x.btaut a b hab
  refine ⟨⟨core_congr (v := { u with asg := { u.asg with phaseSaved := q } }) rfl rfl hup.core,
    ⟨hL.1, hL.2, hL.3, hL.4, hL.5, hL.6, hL.7, hL.8, hL.9, hL.10, hL.11, hL.12, hL.13,
      TPos.of_eq (s := u) hL.14.size rfl (fun _ _ => rfl) (fun _ _ => rfl) hL.14⟩,
    h.watchStruct hS.inv, h.lay, fun l hl hlv => absurd hlv (hlv0 l hl), hS.inv.roots, hS.inv.rsizes,
    fun c hc => ?_, fun l hl hlv => absurd hlv (hlv0 l hl)⟩,
    fun c hc => invS h hS h0 hp hc, hS.clean, hS.clauseEmpty, hS.incons, hS.watching, hS.imp, hS.marks,
    LLOK.congr (s := u) rfl h.chain hS.ll, ActInv.of_memA (s := u) hS.act rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun d hd x hx => ?_), hxr, hS.levelsEmpty, hS.shrinkEmpty, hS.anaEmpty,
    hS.cap.mono (SzMono.of_eq rfl rfl rfl rfl rfl h.wsize rfl rfl rfl rfl rfl) rfl⟩
  · rcases h.inDB hS.inv hc with ⟨r, hlu, _, rfl, hperm⟩ | ⟨a, b, rfl, hab, _, _⟩
    · exact (hS.inv.db _ (Or.inl ⟨r, hlu, rfl⟩)).perm (fun x hx => hperm.symm.subset hx)
    · exact hS.inv.db _ (Or.inr ⟨a, b, hab, rfl⟩)
  · rcases h.inDB hS.inv hd with ⟨r, hlu, _, rfl, hperm⟩ | ⟨a, b, rfl, hab, _, _⟩
    · exact ⟨_, (inDB_iff _ _).mpr (Or.inl ⟨r, hlu, rfl⟩), hperm.subset hx⟩
    · exact ⟨_, (inDB_iff _ _).mpr (Or.inr ⟨a, b, hab, rfl⟩), hx⟩

/-- Every clause of the rebuilt state is closed under unit propagation in `u`. -/
theorem upc (h : RebuildPre u A W P) (hS : SearchInv Φ u) (h0 : u.level = 0)
    (hp : u.propagate = u.trailL.length) {c : List Lit} (hc : (rebuilt u q A W).InDB c) : UPc u c := by
  rcases h.inDB hS.inv hc with ⟨r, hlu, _, rfl, hperm⟩ | ⟨a, b, rfl, hab, _, _⟩
  · exact UPc.perm (fun x _ hF => Closure.inDB_unit hS h0 hp (Or.inl ⟨r, hlu, rfl⟩) hF) hperm
  · exact fun x hx hF => Closure.inDB_unit hS h0 hp (Or.inr ⟨a, b, hab, rfl⟩) hF

end Rebuild

/-! ### The rewatched state -/

section Rewatch
variable {u v : Solver} {irr : U32Vec}

theorem watchOther_lowBin {n : Nat} {s : Solver} (a b : Lit)
    (h : ∀ j, j < n → ∀ w ∈ (s.watches[j]!).data.toList, watchIsBinary w = true) :
    ∀ j, j < n → ∀ w ∈ ((s.watchOther a b).watches[j]!).data.toList, watchIsBinary w = true := by
  intro j hj w hw
  have hw' : w ∈ ((s.watches.modify a.toNat (·.push (binaryWatch b)))[j]!).data.toList := hw
  rw [arr_modify_get!] at hw'
  split at hw'
  · simp only [WVec.push, Array.toList_push, List.mem_append, List.mem_singleton] at hw'
    rcases hw' with hw' | hw'
    · exact h j hj w hw'
    · subst hw'; exact bw_bin b
  · exact h j hj w hw'

theorem rwb_lowBin (n : Nat) : ∀ (L : List (Lit × Lit)) (s : Solver),
    (∀ j, j < n → ∀ w ∈ (s.watches[j]!).data.toList, watchIsBinary w = true) →
    ∀ j, j < n → ∀ w ∈ ((L.foldl rwbStep s).watches[j]!).data.toList, watchIsBinary w = true
  | [], _, h => h
  | pr :: L, s, h => rwb_lowBin n L (rwbStep s pr) (watchOther_lowBin _ _ (watchOther_lowBin _ _ h))

/-- The rewatched state of `kissat_resume_sparse_mode` before the propagation, after a dense phase
  from a propagated root state `u`: a search state whose clauses are closed under unit propagation
  in `u`, with the assignment of `u`, the saved binary clauses watched and binaries first. -/
theorem rewatch (hS : SearchInv Φ u) (hc : u.inconsistent = false) (h0 : u.level = 0)
    (hp : u.propagate = u.trailL.length) (hD : DenseOut u v irr) :
    SearchInv Φ (v.resumeState irr) ∧ IMono u (v.resumeState irr) ∧
    (v.resumeState irr).asg = { u.asg with phaseSaved := v.asg.phaseSaved } ∧
    (v.resumeState irr).level = 0 ∧
    stripRW (v.resumeState irr) = stripRW ({ v with watching := true, propagate := 0 } : Solver) ∧
    actF (v.resumeState irr).flags = actF u.flags ∧
    AllBF (2 * u.vars.toNat) (v.resumeState irr).watches ∧
    (∀ d, (v.resumeState irr).InDB d → UPc u d) ∧
    (∀ p ∈ pairsOf irr, (v.resumeState irr).BinWatched p.1 p.2 ∧ (v.resumeState irr).BinWatched p.2 p.1) := by
  have ev : ∀ {α : Type} (g : Solver → α), (∀ x, g (stripX x) = g x) →
      g v = g ({ stripX u with watching := false, asg := { u.asg with phaseSaved := v.asg.phaseSaved } } : Solver) := by
    intro α g hg; rw [← hg v, hD.sx]
  have vinc : v.inconsistent = false := by rw [ev (·.inconsistent) (fun _ => rfl)]; exact hc
  have vvars : v.vars = u.vars := ev (·.vars) (fun _ => rfl)
  have vasg : v.asg = { u.asg with phaseSaved := v.asg.phaseSaved } := ev (·.asg) (fun _ => rfl)
  have hlu := hS.inv.layout
  have hlv : v.arena.Layout := hD.gset.layout hlu
  have hchv : v.arena.chain 0 v.arena.sizeWards = u.arena.chain 0 u.arena.sizeWards := hD.gset.chain hlu
  unfold resumeState
  obtain ⟨W1, e1, w1s, w1l, w1h⟩ := flushLargeConnected_spec v (by rw [vvars]; exact hD.wlow)
  rw [e1, resumeWatchingIrredundantBinaries_eq]
  have hvb := hS.inv.ws.varsBound
  have hwsz := hS.inv.ws.watchesSize
  have hpv : ∀ pr ∈ pairsOf irr, u.ValidLit pr.1 ∧ u.ValidLit pr.2 := fun pr hpr =>
    ⟨(hS.inv.ws.bin _ _ (hD.psound pr hpr).1).2.1, (hS.inv.ws.bin _ _ (hD.psound pr hpr).1).2.2.1⟩
  generalize hf2 : ({ ({ v with watches := W1 } : Solver) with watching := true } : Solver) = f2
  have f2w : f2.watches = W1 := by rw [← hf2]
  have f2ar : f2.arena = v.arena := by rw [← hf2]
  have f2a : f2.asg = v.asg := by rw [← hf2]
  have f2v : f2.vars = u.vars := by rw [← hf2]; exact vvars
  have x2 : stripX f2 = { stripX v with watching := true } := by rw [← hf2]; rfl
  have hW2 : ∀ l : Lit, WordsOK (f2.watchesOf l).data.toList := by
    intro l
    show WordsOK (f2.watches[l.toNat]!).data.toList
    rw [f2w]
    by_cases hl : l.toNat < 2 * v.vars.toNat
    · have h0' := w1l _ hl
      have hnil : (W1[l.toNat]!).data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0')
      rw [hnil]; trivial
    · rw [w1h _ (by omega), hD.whigh _ (by rw [← vvars]; omega)]; exact hS.inv.ws.words l
  obtain ⟨r1, r2, r3, r4⟩ := rwb_spec (pairsOf irr) f2 hW2 (fun pr hpr => by
    obtain ⟨k1, k2⟩ := hpv pr hpr
    have := validLit_lt k1; have := validLit_lt k2
    rw [f2w, w1s, hD.wsize]; omega)
  generalize hf3 : (pairsOf irr).foldl rwbStep f2 = f3 at r1 r2 r3 r4
  have f3ar : f3.arena = v.arena := by rw [r3]; exact f2ar
  have f3a : f3.asg = v.asg := by rw [r3]; exact f2a
  have f3v : f3.vars = u.vars := by rw [r3]; exact f2v
  have f3s : f3.watches.size = u.watches.size := by rw [r2, f2w, w1s, hD.wsize]
  have x3 : stripX f3 = { stripX v with watching := true } := by rw [r3]; exact x2
  have hlay3 : f3.arena.Layout := by rw [f3ar]; exact hlv
  have hlive3 : ∀ n ∈ f3.arena.chain 0 f3.arena.sizeWards, f3.arena.garbage n = false →
      u.LiveRef n ∧ f3.arena.litsL n = u.arena.litsL n ∧ f3.arena.size n = u.arena.size n := by
    intro n hn hg
    rw [f3ar] at hn hg ⊢
    have hn' : n ∈ u.arena.chain 0 u.arena.sizeWards := by rw [← hchv]; exact hn
    have hgu : u.arena.garbage n = false := by
      cases e : u.arena.garbage n
      · rfl
      · have := (hD.gset.flags hn').2.2 e; rw [hg] at this; exact absurd this (by simp)
    obtain ⟨g1, _, g3⟩ := hD.gset.size hlu hn'
    exact ⟨⟨hn', hgu⟩, g3, g1⟩
  have hI := watchLargeClauses_spec (t := f3) hlay3
    (fun n hn hg x hx => by
      obtain ⟨hlu', e3, _⟩ := hlive3 n hn hg
      rw [e3] at hx
      have := validLit_lt ((hS.inv.ws.live n hlu').2.2.2.2.2.2 x hx)
      rw [f3s]; omega)
    (fun n hn hg => by
      obtain ⟨hlu', _, e2⟩ := hlive3 n hn hg
      rw [e2]; have := (hS.inv.ws.live n hlu').1; omega) r1
  generalize hf4 : f3.watchLargeClauses = f4 at hI
  obtain ⟨A1, A2, A3⟩ := WLI.arena hI hlay3
  have hch3 : f3.arena.chain 0 f3.arena.sizeWards = u.arena.chain 0 u.arena.sizeWards := by rw [f3ar]; exact hchv
  have hval3 : f3.asg.values = u.asg.values := by rw [f3a, vasg]
  have hmem3 : ∀ x, x ∈ u.refsL → x ∈ f3.arena.chain 0 f3.arena.sizeWards := fun x hx => by rw [hch3]; exact hx
  have f2e : ∀ l : Lit, f2.entries l = parseWatches (W1[l.toNat]!).data.toList := by
    intro l; unfold entries watchesOf; rw [f2w]
  have hgv : ∀ x ∈ u.refsL, f4.arena.garbage x = v.arena.garbage x := fun x hx => by
    rw [(A3 x (hmem3 x hx)).1, f3ar]
  have hRB : RebuildPre u f4.arena f4.watches (pairsOf irr) := by
    refine ⟨A1, A2.trans hch3, fun x hx hg => ?_, fun x hx hg => ?_, fun x hx hg hg0 => ?_,
      by rw [hI.wsz, f3s], fun l => hI.words l, fun l hl => ?_, fun l hl => ?_, hD.psound, hD.pcomp,
      fun l hl b => ?_, fun x hx => ?_⟩
    · rw [hgv x hx]; exact (hD.gset.flags hx).2.2 hg
    · have hx3 := hmem3 x hx
      obtain ⟨g1, g2, g3⟩ := A3 x hx3
      have hg3 : f3.arena.garbage x = false := by rw [← g1]; exact hg
      obtain ⟨hlu', e3, e2⟩ := hlive3 x hx3 hg3
      obtain ⟨d1, d2, d3, d4, -⟩ := hI.done x hx3 hg3
      refine ⟨by rw [g2, f3ar]; exact (hD.gset.flags hx).1, by rw [g3, e2], d1, by rw [← e3]; exact d2, ?_, ?_⟩
      · intro ⟨y, hy, hny⟩
        apply not_false_of_vNeg (u := u)
        rw [← hval3]
        apply d3
        refine ⟨y, by rw [e3]; exact hy, ?_⟩
        rw [hval3]; exact vNeg_false_of_not_false hS.inv.core hny
      · intro h3 ⟨y, hy, z, hz, hyz, hny, hnz⟩
        apply not_false_of_vNeg (u := u)
        rw [← hval3]
        apply d4 (by rw [e2]; exact h3)
        refine ⟨y, by rw [e3]; exact hy, z, by rw [e3]; exact hz, hyz, ?_, ?_⟩
        · rw [hval3]; exact vNeg_false_of_not_false hS.inv.core hny
        · rw [hval3]; exact vNeg_false_of_not_false hS.inv.core hnz
    · have : v.arena.garbage x = true := by rw [← hgv x hx]; exact hg
      exact hD.gsat x hx this hg0
    · obtain ⟨E, hE, hEm, _⟩ := hI.ent l
      have hE0 : E = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e he
        obtain ⟨n, hn, hgn, hc⟩ := hEm e he
        obtain ⟨hlu', e3, e2⟩ := hlive3 n hn hgn
        have hsz := (hS.inv.ws.live n hlu').1
        have hperm := (hI.done n hn hgn).2.1
        have hl' : l ∈ f3.arena.litsL n := by
          rcases hc with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> apply hperm.subset <;> apply lit_mem_litsL
          · rw [(hI.sizeD n hn).2.1, e2]; omega
          · rw [(hI.sizeD n hn).2.1, e2]; omega
        rw [e3] at hl'
        have := validLit_lt ((hS.inv.ws.live n hlu').2.2.2.2.2.2 l hl')
        omega
      obtain ⟨E', hE', hE'm, _⟩ := r4 l
      have hE'0 : E' = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e he
        obtain ⟨b, _, hb⟩ := hE'm e he
        rcases hb with hb | hb
        · have := validLit_lt (hpv _ hb).1; simp at this; omega
        · have := validLit_lt (hpv _ hb).2; simp at this; omega
      have : f4.entries l = u.entries l := by
        rw [hE, hE0, List.append_nil, hE', hE'0, List.append_nil, f2e]
        unfold entries watchesOf
        rw [w1h _ (by rw [vvars]; exact hl), hD.whigh _ hl]
      exact this
    · obtain ⟨E, hE, hEm, hcnt⟩ := hI.ent l
      obtain ⟨E', hE', hE'm, hE'c, _⟩ := r4 l
      have h2nil : f2.entries l = [] := by
        rw [f2e]
        have h0' := w1l _ (by rw [vvars]; exact hl)
        have hnil : (W1[l.toNat]!).data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0')
        rw [hnil]; rfl
      refine ⟨E', E, ?_, hE'm, hE'c, fun e he => ?_, fun r => ?_⟩
      · show f4.entries l = E' ++ E
        rw [hE, hE', h2nil, List.nil_append]
      · obtain ⟨n, hn, hgn, hc⟩ := hEm e he
        exact ⟨n, by have := hn; rw [hch3] at this; exact this, by rw [(A3 n hn).1]; exact hgn, hc⟩
      · rw [hcnt r]
        by_cases hr : r ∈ u.refsL
        · have hr3 := hmem3 r hr
          have hg' := (A3 r hr3).1
          by_cases hg4 : f4.arena.garbage r = false
          · rw [ite_eq_left (And.intro hr3 (by rw [← hg']; exact hg4)), ite_eq_left (And.intro hr hg4)]
          · rw [ite_eq_right (fun h => hg4 (by rw [hg']; exact h.2)), ite_eq_right (fun h => hg4 h.2)]
        · have hr3 : r ∉ f3.arena.chain 0 f3.arena.sizeWards := by rw [hch3]; exact hr
          rw [ite_eq_right (fun h => hr3 h.1), ite_eq_right (fun h => hr h.1)]
    · obtain ⟨E, hE, hEm, _⟩ := hI.ent l
      obtain ⟨E', hE', _, _, hE'n⟩ := r4 l
      have h2nil : f2.entries l = [] := by
        rw [f2e]
        have h0' := w1l _ (by rw [vvars]; exact hl)
        have hnil : (W1[l.toNat]!).data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0')
        rw [hnil]; rfl
      show (f4.entries l).count _ = _
      have hE0 : E.count (.bin b) = 0 := List.count_eq_zero.mpr (fun he => by
        obtain ⟨n, _, _, hc⟩ := hEm _ he
        rcases hc with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e)
      rw [hE, hE', h2nil, List.nil_append, List.count_append, hE0, Nat.add_zero, hE'n b]
    · rw [WLI.reason hI x (hmem3 x hx), f3ar]; exact hD.gset.reason hx
  -- the rewatched state is the rebuilt state with the propagation position reset
  have hT : SFr ({ f4 with propagate := 0 } : Solver)
      ({ rebuilt u v.asg.phaseSaved f4.arena f4.watches with propagate := 0 } : Solver) := by
    have e4 : f4.flags = f3.flags := by have := congrArg Solver.flags hI.frame; exact this
    have e3 : f3.flags = v.flags := by rw [r3, ← hf2]
    refine sfr_of_stripX ?_ rfl rfl ?_ ?_
    rotate_left
    · show actF f4.flags = actF u.flags
      rw [e4, e3]; exact hD.act
    · show fxS f4.flags = fxS u.flags
      rw [e4, e3]; exact hD.fx
    have x4 : stripX f4 = stripX f3 := by
      have := congrArg (fun x : Solver => ({ x with flags := default, stats := default, overflowed := false } : Solver))
        hI.frame
      exact this
    show { stripX f4 with propagate := 0 } =
      stripX ({ rebuilt u v.asg.phaseSaved f4.arena f4.watches with propagate := 0 } : Solver)
    rw [x4, x3, hD.sx]
    have eT : stripX ({ rebuilt u v.asg.phaseSaved f4.arena f4.watches with propagate := 0 } : Solver) =
      { stripX u with watching := u.watching, propagate := 0, asg := { u.asg with phaseSaved := v.asg.phaseSaved } } :=
      rfl
    rw [eT, hS.watching]
  have hSR := RR.searchInv (q := v.asg.phaseSaved) hRB hS h0 hp
  have hS0 := SearchInv.lowerProp hSR h0 (Nat.zero_le _)
  have hirr0 : IrrMono (rebuilt u v.asg.phaseSaved f4.arena f4.watches)
      ({ rebuilt u v.asg.phaseSaved f4.arena f4.watches with propagate := 0 } : Solver) :=
    ⟨fun d hd => Or.inr ⟨d, hd, fun x hx => Or.inl hx⟩, fun l hl => hl⟩
  have x4' : stripRW f4 = stripRW f3 := hI.frame
  have x3' : stripRW f3 = stripRW f2 := by rw [r3]; rfl
  have x2' : stripRW f2 = stripRW ({ v with watching := true } : Solver) := by rw [← hf2]; rfl
  have hlow3 : ∀ j, j < 2 * u.vars.toNat → ∀ w ∈ (f3.watches[j]!).data.toList, watchIsBinary w = true := by
    rw [← hf3]
    apply rwb_lowBin
    intro j hj w hw
    rw [f2w] at hw
    have h0' := w1l j (by rw [vvars]; exact hj)
    have hnil : (W1[j]!).data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0')
    rw [hnil] at hw; simp at hw
  have hbf3 : AllBF (2 * u.vars.toNat) f3.watches := fun j hj => bfl_bin (hlow3 j hj)
  have hbf4 : AllBF (2 * u.vars.toNat) f4.watches := by
    rw [← hf4]; exact (watchLargeClauses_bf f3 hlay3 hbf3).1
  refine ⟨hT.searchInv hS0, IMono.of ((RR.irrMono hRB hS h0 hp).trans (hirr0.trans hT.irrMono)) (hT.flg.trans rfl),
    hT.same.asg, hT.same.level.trans h0,
    congrArg (fun x : Solver => ({ x with propagate := 0 } : Solver)) (x4'.trans (x3'.trans x2')),
    hT.act, hbf4, fun d hd => RR.upc (q := v.asg.phaseSaved) hRB hS h0 hp hd,
    fun pr hpr => ⟨hRB.bin_of (q := v.asg.phaseSaved) hS.inv (Or.inl hpr),
      hRB.bin_of (q := v.asg.phaseSaved) hS.inv (Or.inr hpr)⟩⟩

end Rewatch

/-! ### The propagation keeps `terminationFlagged` -/

theorem deactivateVariable_tf (s : Solver) (idx : UInt32) :
    (s.deactivateVariable idx).terminationFlagged = s.terminationFlagged := by
  unfold deactivateVariable; dsimp only; split <;> rfl

theorem markFixedLiteral_tf (s : Solver) (lit : Lit) :
    (s.markFixedLiteral lit).terminationFlagged = s.terminationFlagged :=
  deactivateVariable_tf _ _

theorem propLoop_tf (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) :
    ∀ (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
      (res : Option CRef),
    (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s.terminationFlagged =
      s.terminationFlagged := by
  intro ws p q a arena delayed s ticks res
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;> simp only [markFixedLiteral_tf])

theorem propagateLiteral_tf (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    (s.propagateLiteral ig b lit).1.terminationFlagged = s.terminationFlagged := by
  unfold propagateLiteral
  dsimp only
  exact propLoop_tf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem loop_tf (bound : Nat) : ∀ (s : Solver) (i : Nat),
    (searchPropagateLoopG bound s i).1.terminationFlagged = s.terminationFlagged := by
  intro s i
  fun_induction searchPropagateLoopG bound s i with
  | case1 s i h lit s' res hp hr => rw [← propagateLiteral_tf s none false lit, hp]
  | case2 s i h lit s' res hp hr ih => rw [ih, ← propagateLiteral_tf s none false lit, hp]
  | case3 s i h => rfl

theorem uct_tf (s : Solver) (c : Option CRef) (f cc : Bool) :
    (s.updateConflictsAndTrail c f cc).terminationFlagged = s.terminationFlagged := by
  unfold updateConflictsAndTrail
  split
  · dsimp only; split <;> (try split) <;> (try split) <;> rfl
  · split <;> rfl

theorem searchPropagate_tf (s : Solver) : s.searchPropagateG.1.terminationFlagged = s.terminationFlagged := by
  rw [searchPropagate_eq]
  have h := loop_tf s.vars.toNat { s with ticks := 0 } s.propagate
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at h
  obtain ⟨u, c, i⟩ := R
  rw [searchPropFinish_eq]
  unfold spTail
  dsimp only
  have e := uct_tf ({ u with propagate := i }.updateSearchPropagationStatistics s.propagate) c true true
  split
  · exact e.trans h
  · exact e.trans h

theorem probingPropagate_tf (s : Solver) :
    (s.probingPropagateG none true).1.terminationFlagged = s.terminationFlagged := by
  unfold probingPropagateG
  dsimp only
  rw [propagateTrailLoopG_none]
  have h := loop_tf s.vars.toNat { s with ticks := 0 } s.propagate
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at h ⊢
  obtain ⟨u, c, i⟩ := R
  dsimp only
  rw [uct_tf]; exact h

/-- The search propagation keeps binaries first, the variables and the binaries-first flag. -/
theorem searchPropagateG_bfl {n : Nat} (s : Solver) (h : AllBF n s.watches) :
    AllBF n s.searchPropagateG.1.watches ∧ s.searchPropagateG.1.vars = s.vars ∧
    s.searchPropagateG.1.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses := by
  unfold searchPropagateG
  dsimp only
  have hL := propagateTrailLoopG_bfv (n := n) s.vars.toNat none { s with ticks := 0 } s.propagate h
  rw [propagateTrailLoopG_none] at hL
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at hL ⊢
  obtain ⟨t, c, i⟩ := R
  dsimp only at hL ⊢
  obtain ⟨u1, u2, u3⟩ := uct_lcw (({ t with propagate := i } : Solver).updateSearchPropagationStatistics s.propagate)
    c true true
  generalize (({ t with propagate := i } : Solver).updateSearchPropagationStatistics s.propagate).updateConflictsAndTrail
    c true true = Y at u1 u2 u3 ⊢
  have hY : AllBF n Y.watches ∧ Y.vars = s.vars ∧
      Y.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses :=
    ⟨by rw [u1]; exact hL.1, by rw [u3]; exact hL.2.1, by rw [u2]; exact hL.2.2⟩
  split
  · exact hY
  · exact hY

/-! ### Propagating a unit-closed trail -/

/-- The propagation loop below a state `S` in which every clause is closed under unit propagation
  only assigns literals true in `S`. -/
theorem loop_subT {S : Solver} (hSc : S.Core) (bound : Nat) (s : Solver) (i : Nat) :
    SInv Φ s → bound = s.vars.toNat → s.propagate ≤ i → i ≤ s.trailL.length →
    (∀ c, s.InDB c → s.InvSAt i c) → (∀ d, s.InDB d → UPc S d) → SubT S s →
    SubT S (searchPropagateLoopG bound s i).1 := by
  fun_induction searchPropagateLoopG bound s i with
  | case1 s i hi lit s' res hpl hres =>
    intro hs hb hp hil hinv hU hT
    obtain ⟨po, hs'⟩ := propLit_step hs hi.1 hp hinv
    simp only [lit, hpl] at po hs'
    exact po.sub S hSc hU hT
  | case2 s i hi lit s' res hpl hres ih =>
    intro hs hb hp hil hinv hU hT
    obtain ⟨po, hs'⟩ := propLit_step hs hi.1 hp hinv
    simp only [lit, hpl] at po hs'
    have hres' : res = none := by simpa using hres
    obtain ⟨ext, hext⟩ := po.trail
    exact ih hs' (by rw [po.frame.vars]; exact hb) (by rw [po.frame.propagate]; omega)
      (by rw [hext]; simp; have := length_trailL s; omega) (po.invN hres') (upc_transfer po hU)
      (po.sub S hSc hU hT)
  | case3 s i hi => intro _ _ _ _ _ _ hT; exact hT

theorem spTail_values (saved : Nat) (c : Option CRef) (s : Solver) :
    (spTail saved c s).1.asg.values = s.asg.values := by
  unfold spTail updateConflictsAndTrail
  cases c <;> dsimp only <;> repeat' split
  all_goals rfl

/-- `kissat_search_propagate` below a unit-closed `S` only assigns literals true in `S`. -/
theorem searchPropagate_subT {s S : Solver} (hs : SInv Φ s) (hinv : ∀ c, s.InDB c → s.InvS c)
    (hSc : S.Core) (hU : ∀ d, s.InDB d → UPc S d) (hT : SubT S s) : SubT S s.searchPropagateG.1 := by
  have hs1 : SInv Φ { s with ticks := 0 } :=
    Same.sinv (t := { s with ticks := 0 }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs
  have L := loop_subT (Φ := Φ) hSc s.vars.toNat { s with ticks := 0 } s.propagate hs1 rfl
    (Nat.le_refl _) hs.levelOK.propLe hinv hU hT
  rw [searchPropagate_eq]
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at L
  obtain ⟨t, c, i⟩ := R
  rw [searchPropFinish_eq]
  intro l hl
  apply L l
  unfold IsTrue at hl ⊢
  rw [spTail_values] at hl
  exact hl

theorem searchPropagate_unflushed (s : Solver) (hn : s.searchPropagateG.2 = none)
    (hl : s.searchPropagateG.1.level = 0) : s.searchPropagateG.1.asg.unflushed = 0 := by
  rw [searchPropagate_eq] at hn hl ⊢
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at hn hl ⊢
  obtain ⟨t, c, i⟩ := R
  rw [searchPropFinish_eq] at hn hl ⊢
  have hc : c = none := hn
  subst hc
  unfold spTail at hl ⊢
  simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false] at hl ⊢
  rw [updateConflictsAndTrail_level] at hl
  exact updateConflictsAndTrail_unflushed _ true true rfl hl

/-- An assigned variable of a root state has level `0`. -/
theorem aLevel0 {s : Solver} (hc : s.Core) (hL : s.LevelOK) (h0 : s.level = 0) (hvb : s.vars.toNat < 2 ^ 30)
    {j : Nat} (hj : j < s.vars.toNat) (ha : asgF s.asg j = true) : s.asg.aLevel.get! j = 0 := by
  have hj32 : (UInt32.ofNat j).toNat = j := UInt32.toNat_ofNat_of_lt' (by show j < 4294967296; omega)
  have hx : (LIT (UInt32.ofNat j)).toNat = 2 * j := by
    rw [Queue.lit_toNat _ (by rw [hj32]; omega), hj32]
  have hidx : (IDX (LIT (UInt32.ofNat j))).toNat = j := by rw [IDX_toNat, hx]; omega
  have hlx : s.lvl (LIT (UInt32.ofNat j)) = 0 := by
    have hv : s.asg.values.get! (LIT (UInt32.ofNat j)).toNat ≠ 0 := by
      rw [hx]; unfold asgF at ha; simpa using ha
    rcases hc.domain (LIT (UInt32.ofNat j)).toNat with e | e | e
    · exact absurd e hv
    · have := hL.trueLe _ e; rw [h0] at this; simpa using this
    · have ht : s.IsTrue (NOT (LIT (UInt32.ofNat j))) :=
        (hc.valCons (NOT (LIT (UInt32.ofNat j)))).1.mpr (by rw [NOT_NOT]; exact e)
      have := hL.trueLe _ ht; rw [h0, hc.lvlVar] at this; simpa using this
  unfold lvl at hlx; rw [hidx] at hlx
  exact UInt32.toNat_inj.mp (by rw [hlx]; rfl)

/-- The activity flags of two states of the root level with the same assigned variables and the same
  never-activated variables agree. -/
theorem actF_eq {n : Nat} {T F : Solver} (AT : ActF T.flags T.asg n) (AF : ActF F.flags F.asg n)
    (hN : NSame T.flags T.asg F.flags F.asg n) (hv : ∀ j, j < n → asgF F.asg j = asgF T.asg j)
    (hlT : ∀ j, j < n → asgF T.asg j = true → T.asg.aLevel.get! j = 0)
    (hlF : ∀ j, j < n → asgF F.asg j = true → F.asg.aLevel.get! j = 0) : actF F.flags = actF T.flags := by
  funext j
  by_cases hj : j < n
  · cases ha : asgF T.asg j
    · have h := hN j hj
      unfold nvF at h; rw [hv j hj, ha] at h; simpa using h
    · have hfT := (AT.fixd j hj).mpr ⟨ha, hlT j hj ha⟩
      have haF : asgF F.asg j = true := by rw [hv j hj]; exact ha
      have hfF := (AF.fixd j hj).mpr ⟨haF, hlF j hj haF⟩
      rw [AT.fna j hfT, AF.fna j hfF]
  · cases e1 : actF F.flags j
    · cases e2 : actF T.flags j
      · rfl
      · exact absurd (AT.bound j e2) hj
    · exact absurd (AF.bound j e1) hj

/-- Two states with the same true literals have the same values. -/
theorem values_eq {F T : Solver} (cF : F.Core) (cT : T.Core) (h : ∀ l, F.IsTrue l ↔ T.IsTrue l) (l : Lit) :
    F.asg.values.get! l.toNat = T.asg.values.get! l.toNat := by
  have hf : F.IsFalse l ↔ T.IsFalse l := by
    have e1 := (cF.valCons (NOT l)).1
    have e2 := (cT.valCons (NOT l)).1
    rw [NOT_NOT] at e1 e2
    rw [← e1, ← e2]; exact h (NOT l)
  by_cases ht : T.IsTrue l
  · exact ((h l).mpr ht).trans ht.symm
  by_cases hfl : T.IsFalse l
  · exact (hf.mpr hfl).trans hfl.symm
  have hT0 : T.asg.values.get! l.toNat = 0 := by
    rcases cT.domain l.toNat with b | b | b
    · exact b
    · exact absurd b ht
    · exact absurd b hfl
  have hF0 : F.asg.values.get! l.toNat = 0 := by
    rcases cF.domain l.toNat with b | b | b
    · exact b
    · exact absurd ((h l).mp b) ht
    · exact absurd (hf.mp b) hfl
  rw [hF0, hT0]

/-- The final propagation of `kissat_resume_sparse_mode` on a search state at the root whose clauses
  are closed under unit propagation in a state `u` with the same true literals: no conflict, no new
  assignment, the activity flags and the binary watches are kept and the trail is flushed. -/
theorem propRoot_noop {n : Nat} {T u : Solver} (hT : SearchInv Φ T) (hl : T.level = 0) (hu : u.Core)
    (hU : ∀ d, T.InDB d → UPc u d) (hTu : ∀ l, T.IsTrue l ↔ u.IsTrue l) (hbf : AllBF n T.watches) :
    (propRoot T).inconsistent = T.inconsistent ∧
    (∀ l : Lit, (propRoot T).asg.values.get! l.toNat = T.asg.values.get! l.toNat) ∧
    actF (propRoot T).flags = actF T.flags ∧ (propRoot T).asg.unflushed = 0 ∧
    (propRoot T).vars = T.vars ∧ AllBF n (propRoot T).watches ∧
    (propRoot T).largeClausesWatchedAfterBinaryClauses = T.largeClausesWatchedAfterBinaryClauses ∧
    (propRoot T).terminationFlagged = T.terminationFlagged ∧ (propRoot T).options = T.options ∧
    (∀ a b, (propRoot T).BinWatched a b ↔ T.BinWatched a b) := by
  have sp := searchPropagate_spec hT.inv hT.invS
  have hn : T.searchPropagateG.2 = none :=
    searchPropagate_noConf hT.inv hT.invS hu hU (fun l hl' => (hTu l).mp hl')
  have hsub := searchPropagate_subT hT.inv hT.invS hu hU (fun l hl' => (hTu l).mp hl')
  have hS1 := (searchProp_spec hT).2.1 hn
  have hlev1 : T.searchPropagateG.1.level = 0 := sp.level.trans hl
  have htr : ∀ l, T.searchPropagateG.1.IsTrue l ↔ T.IsTrue l :=
    fun l => ⟨fun h => (hTu l).mpr (hsub l h), fun h => (sp.db.persist l h).1⟩
  have hval := values_eq hS1.1.inv.core hT.inv.core htr
  have hvb : T.vars.toNat < 2 ^ 30 := hT.inv.ws.varsBound
  have hact : actF T.searchPropagateG.1.flags = actF T.flags := by
    obtain ⟨A1, N1, -, -⟩ := sp.act hT.act.db hT.act.core hT.act.dec hT.act.units
    have hv1 : T.searchPropagateG.1.vars = T.vars := sp.vars
    refine actF_eq hT.act.core A1 N1 (fun j hj => ?_) (fun j hj ha => aLevel0 hT.inv.core hT.inv.levelOK hl hvb hj ha)
      (fun j hj ha => aLevel0 hS1.1.inv.core hS1.1.inv.levelOK hlev1 (by rw [hv1]; exact hvb)
        (by rw [hv1]; exact hj) ha)
    have hj32 : (UInt32.ofNat j).toNat = j := UInt32.toNat_ofNat_of_lt' (by show j < 4294967296; omega)
    have hx : (LIT (UInt32.ofNat j)).toNat = 2 * j := by
      rw [Queue.lit_toNat _ (by rw [hj32]; omega), hj32]
    have := hval (LIT (UInt32.ofNat j))
    rw [hx] at this
    unfold asgF; rw [this]
  have hinc : T.searchPropagateG.1.inconsistent = T.inconsistent := searchProp_incons hT hn
  have hunf := searchPropagate_unflushed T hn hlev1
  obtain ⟨b1, b2, b3⟩ := searchPropagateG_bfl T hbf
  have hbin : ∀ a b, T.searchPropagateG.1.BinWatched a b ↔ T.BinWatched a b := sp.db.bins
  unfold propRoot
  split
  · obtain ⟨-, e2, -, -⟩ := probingPropagate_sf T
    obtain ⟨c1, c2, c3⟩ := probingPropagateG_bfv T none true hbf
    have hw : (T.probingPropagateG none true).1.watches = T.searchPropagateG.1.watches := e2.same.watches
    refine ⟨(Flg.inconsistent e2.flg).trans hinc, fun l => by rw [e2.same.asg]; exact hval l,
      e2.act.trans hact, by rw [e2.same.asg]; exact hunf, c2, c1, c3, probingPropagate_tf T,
      e2.same.options.trans sp.options, fun a b => ?_⟩
    unfold BinWatched entries watchesOf; rw [hw]; exact hbin a b
  · exact ⟨hinc, hval, hact, hunf, b2, b1, b3, searchPropagate_tf T, sp.options, hbin⟩

end RR
end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- Resuming sparse mode after a dense phase from a propagated root state: the propagation of the
  trail finds no conflict and assigns nothing, the activity flags are kept, binaries come first in
  every watch list and the saved binary clauses are watched in both directions. -/
theorem resumeR_spec {Φ : (Nat → Bool) → Prop} {u v : Solver} {irr : U32Vec} (hS : SearchInv Φ u)
    (hc : u.inconsistent = false) (h0 : u.level = 0) (hp : u.propagate = u.trailL.length)
    (hD : DenseOut u v irr) :
    v.ResumePre irr ∧ ∀ h,
      SearchInv Φ (v.resumeSparseMode irr h) ∧ IMono u (v.resumeSparseMode irr h) ∧
      (v.resumeSparseMode irr h).inconsistent = false ∧ (v.resumeSparseMode irr h).level = 0 ∧
      (v.resumeSparseMode irr h).propagate = (v.resumeSparseMode irr h).trailL.length ∧
      (u.asg.unflushed = 0 → (v.resumeSparseMode irr h).asg.unflushed = 0) ∧
      (v.resumeSparseMode irr h).vars = u.vars ∧
      (∀ l, (v.resumeSparseMode irr h).value l = u.value l) ∧
      actF (v.resumeSparseMode irr h).flags = actF u.flags ∧
      AllBF (2 * (v.resumeSparseMode irr h).vars.toNat) (v.resumeSparseMode irr h).watches ∧
      (v.resumeSparseMode irr h).terminationFlagged = v.terminationFlagged ∧
      (v.resumeSparseMode irr h).largeClausesWatchedAfterBinaryClauses =
        v.largeClausesWatchedAfterBinaryClauses ∧
      (v.resumeSparseMode irr h).options = v.options ∧
      (v.resumeSparseMode irr h).outOfResources = v.outOfResources ∧
      (v.resumeSparseMode irr h).notPorted = v.notPorted ∧
      (∀ p ∈ pairsOf irr, (v.resumeSparseMode irr h).BinWatched p.1 p.2 ∧
        (v.resumeSparseMode irr h).BinWatched p.2 p.1) := by
  have vinc : v.inconsistent = false := by
    have := congrArg Solver.inconsistent hD.sx; exact this.trans hc
  have vvars : v.vars = u.vars := by have := congrArg Solver.vars hD.sx; exact this
  obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8, R9⟩ := RR.rewatch hS hc h0 hp hD
  refine ⟨fun _ => propPre_of_sinv R1.inv R1.invS, fun h => ?_⟩
  rw [resumeSparseMode_eqG, resumeSparseModeG_eq_propRoot v irr vinc]
  generalize v.resumeState irr = T at R1 R2 R3 R4 R5 R6 R7 R8 R9
  have Ttf : T.terminationFlagged = v.terminationFlagged := by
    have := congrArg Solver.terminationFlagged R5; exact this
  have Tlcw : T.largeClausesWatchedAfterBinaryClauses = v.largeClausesWatchedAfterBinaryClauses := by
    have := congrArg Solver.largeClausesWatchedAfterBinaryClauses R5; exact this
  have Topt : T.options = v.options := by
    have := congrArg Solver.options R5; exact this
  have Toor : T.outOfResources = v.outOfResources := by
    have := congrArg Solver.outOfResources R5; exact this
  have Tnp : T.notPorted = v.notPorted := by
    have := congrArg Solver.notPorted R5; exact this
  have Tvars : T.vars = v.vars := by
    have := congrArg Solver.vars R5; exact this
  have Tinc : T.inconsistent = v.inconsistent := by
    have := congrArg Solver.inconsistent R5; exact this
  have hTu : ∀ l, T.IsTrue l ↔ u.IsTrue l := fun l => by unfold IsTrue; rw [R3]
  obtain ⟨N1, N2, N3, N4, N5, N6, N7, N8, N9, N10⟩ := RR.propRoot_noop R1 R4 hS.inv.core R8 hTu R7
  obtain ⟨-, P2, P3, -, P5, P6⟩ := propRoot_spec R1 R4
  have hinc : (propRoot T).inconsistent = false := N1.trans (Tinc.trans vinc)
  obtain ⟨Q1, Q2, Q3⟩ := P2 hinc
  refine ⟨Q1, R2.trans Q3, hinc, P3, Q2, fun _ => N4, N5.trans (Tvars.trans vvars), fun l => ?_, N3.trans R6, ?_,
    N8.trans Ttf, N7.trans Tlcw, N9.trans Topt, P5.trans Toor, P6.trans Tnp,
    fun pr hpr => ⟨(N10 _ _).mpr (R9 pr hpr).1, (N10 _ _).mpr (R9 pr hpr).2⟩⟩
  · show (propRoot T).asg.values.get! l.toNat = u.asg.values.get! l.toNat
    rw [N2 l, R3]
  · rw [N5, Tvars, vvars]; exact N6

end Solver
end LeanKissat
