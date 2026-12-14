import LeanKissat.Proofs.SubstGS

/-!
# The end of `substitute_rounds`

After the rounds the large clauses are watched again and the whole trail is propagated again
(`propagate := 0`): the false literals of the live clauses are on the trail (`NoFF`), so the watch
invariant holds with nothing propagated (`bst_final`).
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The false literals of the live large clauses are on the trail (not flushed). -/
def NoFF (t : Solver) : Prop := ∀ r, t.LiveRef r → ∀ y ∈ t.clauseL r, t.IsFalse y → NOT y ∈ t.trailL

section Final
variable {Φ : (Nat → Bool) → Prop}

theorem BSt.binComp {t : Solver} (hB : BSt Φ t) {a b : Lit} (hab : t.BinWatched a b) (hf : t.IsFalse b) : t.IsTrue a :=
  binComp_of (Y := sh t) hB.shd hB.level hB.prop hab hf

/-- Watching the large clauses again with nothing propagated gives the search invariants. -/
theorem bst_final {t : Solver} (hB : BSt Φ t) (hN : NoFF t) :
    SearchInv Φ ({ t.watchLargeClauses with largeClausesWatchedAfterBinaryClauses := true, propagate := 0 } : Solver) := by
  have hY := hB.shd
  have hc : t.Core := core_congr (t := t) (v := sh t) rfl rfl hY.inv.core
  have hws : (sh t).WatchStruct := hY.inv.ws
  have hlay := hB.lay
  have hval : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31 := by
    intro n hn hg x hx
    have := validLit_lt ((hB.live n ⟨hn, hg⟩).2.2 x hx)
    have := hws.watchesSize; have := hws.varsBound
    constructor <;> (simp only [sh] at *; omega)
  have h2 : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat :=
    fun n hn hg => by have := (hB.live n ⟨hn, hg⟩).1; omega
  have hI := watchLargeClauses_spec hlay hval h2 hws.words
  obtain ⟨A1, A2, A3⟩ := hI.arena hlay
  have A4 := hI.reason
  have hfr := eq_of_stripRW hI.frame
  generalize t.watchLargeClauses = u at hI A1 A2 A3 A4 hfr
  rw [← hfr] at hI A1 A2 A3 A4 ⊢
  generalize hA : u.arena = A at hI A1 A2 A3 A4
  generalize hW : u.watches = W at hI
  -- the arena
  have hrefs : ({ t with watches := W, arena := A } : Solver).refsL = t.refsL := A2
  have hgar : ∀ r ∈ t.refsL, A.garbage r = t.arena.garbage r := fun r hr => (A3 r hr).1
  have hlive : ∀ r, ({ t with watches := W, arena := A } : Solver).LiveRef r ↔ t.LiveRef r := by
    intro r; unfold LiveRef; rw [hrefs]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hgar r h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hgar r h1]; exact h2⟩
  have hdone : ∀ r, t.LiveRef r → A.searched r = 2 ∧ (A.litsL r).Perm (t.arena.litsL r) := by
    intro r hr
    obtain ⟨d1, d2, -⟩ := hI.done r hr.1 hr.2
    exact ⟨d1, d2⟩
  have hsz : ∀ r, t.LiveRef r → A.size r = t.arena.size r := fun r hr => (A3 r hr.1).2.2
  -- the watches
  have hent : ∀ l, ∃ E, ({ t with watches := W, arena := A } : Solver).entries l = t.entries l ++ E ∧
      (∀ e ∈ E, ∃ n ∈ t.refsL, t.arena.garbage n = false ∧ ((e = .large (A.lit n 1) n ∧ l = A.lit n 0) ∨
        (e = .large (A.lit n 0) n ∧ l = A.lit n 1))) ∧
      (∀ r, countRef r E = if r ∈ t.refsL ∧ t.arena.garbage r = false then
        (if l = A.lit r 0 then 1 else 0) + (if l = A.lit r 1 then 1 else 0) else 0) := hI.ent
  have hbinE : ∀ l y, WEntry.bin y ∈ ({ t with watches := W, arena := A } : Solver).entries l ↔
      WEntry.bin y ∈ t.entries l := by
    intro l y
    obtain ⟨E, hE, hEm, _⟩ := hent l
    rw [hE, List.mem_append]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · obtain ⟨n, _, _, e⟩ := hEm _ h1; rcases e with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e
    · exact Or.inl
  have hbin : ∀ a b, ({ t with watches := W, arena := A } : Solver).BinWatched a b ↔ t.BinWatched a b :=
    fun a b => hbinE a b
  have hcntB : ∀ l y, (({ t with watches := W, arena := A } : Solver).entries l).count (.bin y) =
      (t.entries l).count (.bin y) := by
    intro l y
    obtain ⟨E, hE, hEm, _⟩ := hent l
    rw [hE, List.count_append]
    have : E.count (.bin y) = 0 := List.count_eq_zero.mpr (fun hm => by
      obtain ⟨n, _, _, e⟩ := hEm _ hm; rcases e with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e)
    omega
  have hcref0 : ∀ r, t.LiveRef r → ∀ l, countRef r (t.entries l) = 0 := fun r hr l =>
    countRef_zero r _ (fun b hb => by have := (hB.large l b r hb).2; rw [hr.2] at this; exact absurd this (by simp))
  have hWS : ({ t with watches := W, arena := A } : Solver).WatchStruct := by
    refine ⟨fun l => hI.words l, fun l b r hm => ?_, fun r hr => ?_, fun a b hab => ?_, hws.delayed,
      by show 2 * t.vars.toNat ≤ ({ t with watches := W, arena := A } : Solver).watches.size
         rw [hI.wsz]; exact hws.watchesSize, hws.varsBound,
      fun a b => by rw [hcntB, hcntB]; exact hws.binCnt a b, fun l hl => ?_⟩
    rotate_left 3
    · obtain ⟨E, hE, hEm, _⟩ := hent l
      rw [hE, show t.entries l = [] from hws.high l hl, List.nil_append]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨n, hn, hg, e1⟩ := hEm _ he
      have hlv := hB.live n ⟨hn, hg⟩
      have hs3 : 3 ≤ (A.size n).toNat := by rw [hsz n ⟨hn, hg⟩]; exact hlv.1
      have hmem : l ∈ t.clauseL n := by
        rcases e1 with ⟨_, e2⟩ | ⟨_, e2⟩ <;> rw [e2]
        · exact (hdone n ⟨hn, hg⟩).2.subset (lit_mem_litsL' A n 0 (by omega))
        · exact (hdone n ⟨hn, hg⟩).2.subset (lit_mem_litsL' A n 1 (by omega))
      have := validLit_lt (hlv.2.2 l hmem); simp only at hl; omega
    · obtain ⟨E, hE, hEm, _⟩ := hent l
      rw [hE] at hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨hr, hg⟩ := hB.large l b r hm
        refine ⟨by rw [hrefs]; exact hr, fun hg' => ?_⟩
        have : A.garbage r = false := hg'
        rw [hgar r hr, hg] at this; exact absurd this (by simp)
      · obtain ⟨n, hn, hg, e⟩ := hEm _ hm
        have h3 := (hB.live n ⟨hn, hg⟩).1
        have hs3 : 3 ≤ (A.size n).toNat := by rw [hsz n ⟨hn, hg⟩]; exact h3
        rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · obtain ⟨eb, er⟩ := WEntry.large.inj e1
          subst er; subst eb
          exact ⟨by rw [hrefs]; exact hn, fun _ => ⟨Or.inl e2, lit_mem_litsL' A r 1 (by omega)⟩⟩
        · obtain ⟨eb, er⟩ := WEntry.large.inj e1
          subst er; subst eb
          exact ⟨by rw [hrefs]; exact hn, fun _ => ⟨Or.inr e2, lit_mem_litsL' A r 0 (by omega)⟩⟩
    · have hr' := (hlive r).mp hr
      obtain ⟨l3, lnd, lval⟩ := hB.live r hr'
      obtain ⟨d1, d2⟩ := hdone r hr'
      have hs3 : 3 ≤ (A.size r).toNat := by rw [hsz r hr']; exact l3
      have hnd : (A.litsL r).Nodup := d2.nodup_iff.mpr lnd
      have hne : A.lit r 0 ≠ A.lit r 1 := nodup_lit01 hnd (by omega)
      have hcnt : ∀ l, countRef r (({ t with watches := W, arena := A } : Solver).entries l) =
          (if l = A.lit r 0 then 1 else 0) + (if l = A.lit r 1 then 1 else 0) := by
        intro l
        obtain ⟨E, hE, _, hc'⟩ := hent l
        rw [hE, countRef_append, hcref0 r hr' l, hc' r, ite_eq_left ⟨hr'.1, hr'.2⟩, Nat.zero_add]
      refine ⟨hs3, hnd, by show 2 ≤ (A.searched r).toNat; rw [d1]; decide,
        by show (A.searched r).toNat < (A.size r).toNat; rw [d1]; simp; omega, ?_, ?_, fun x hx => ?_⟩
      · show countRef r (({ t with watches := W, arena := A } : Solver).entries (A.lit r 0)) = 1
        rw [hcnt, ite_eq_left rfl, ite_eq_right hne]
      · show countRef r (({ t with watches := W, arena := A } : Solver).entries (A.lit r 1)) = 1
        rw [hcnt, ite_eq_left rfl, ite_eq_right (Ne.symm hne)]
      · have := lval x (d2.subset hx); unfold ValidLit at this ⊢; exact this
    · obtain ⟨k1, k2, k3, k4⟩ := hws.bin a b ((hbin a b).mp hab)
      exact ⟨(hbin b a).mpr k1, k2, k3, k4⟩
  have hInDB : ∀ c, ({ t with watches := W, arena := A } : Solver).InDB c →
      (∃ r, t.LiveRef r ∧ c = A.litsL r) ∨ (∃ a b, t.BinWatched a b ∧ c = [a, b]) := by
    intro c hc'
    rcases (inDB_iff _ _).mp hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact Or.inl ⟨r, (hlive r).mp hr, rfl⟩
    · exact Or.inr ⟨a, b, (hbin a b).mp hab, rfl⟩
  have hlv0 : ∀ l, t.IsTrue l → t.lvl l = 0 := fun l hl => by
    have := hY.inv.levelOK.trueLe l hl; rw [show (sh t).level = 0 from hB.level] at this
    have e : (sh t).lvl l = t.lvl l := rfl
    rw [e] at this; simpa using this
  have hTF : ∀ x, t.IsTrue x → ¬ t.IsFalse x := fun x ht hf => (hc.valCons x).2 ⟨ht, hf⟩
  have hL0 : t.framesL = [] := by
    have := hY.inv.levelOK.len
    rw [show (sh t).level = 0 from hB.level] at this
    exact List.eq_nil_of_length_eq_zero this
  have hL : ({ ({ t with watches := W, arena := A } : Solver) with
      largeClausesWatchedAfterBinaryClauses := true, propagate := 0 } : Solver).LevelOK :=
    { hY.inv.levelOK with
      framesLe := fun f hf => by
        have : f ∈ t.framesL := hf
        rw [hL0] at this; simp at this
      propLe := Nat.zero_le _
      tpos := TPos.congr (s := sh t) rfl hY.inv.levelOK.tpos }
  have hsu : SInv Φ ({ ({ t with watches := W, arena := A } : Solver) with
      largeClausesWatchedAfterBinaryClauses := true, propagate := 0 } : Solver) := by
    refine ⟨core_congr (t := ({ ({ t with watches := W, arena := A } : Solver) with
        largeClausesWatchedAfterBinaryClauses := true, propagate := 0 } : Solver)) (v := t) rfl rfl hc,
      hL, { hWS with }, A1, fun l hl hl0 => absurd hl0 (by show ¬ 0 < t.lvl l; rw [hlv0 l hl]; omega),
      rootImplied_transfer rfl hY.inv.roots,
      hY.inv.rsizes, fun c hc' => ?_, fun l hl hl0 => absurd hl0 (by show ¬ 0 < t.lvl l; rw [hlv0 l hl]; omega)⟩
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact (hB.db r hr).perm (fun x hx => (hdone r hr).2.symm.subset hx)
    · exact hY.inv.db _ (Or.inr ⟨a, b, hab, rfl⟩)
  have hXt : XInv t := hB.xl.xinv hlay hY
  have hx : XInv ({ ({ t with watches := W, arena := A } : Solver) with
      largeClausesWatchedAfterBinaryClauses := true, propagate := 0 } : Solver) := by
    refine hXt.of_new rfl (fun r hr => ⟨(hlive r).mp hr, (A3 r ((hlive r).mp hr).1).2.1⟩)
      (fun x hx => by show x ∈ ({ t with watches := W, arena := A } : Solver).refsL; rw [hrefs]; exact hx)
      (fun c hc' => ?_) (fun r hr => A4 r ((hlive r).mp hr).1)
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact Or.inr (fun x hx hn => hXt.taut r hr x ((hdone r hr).2.subset hx) ((hdone r hr).2.subset hn))
    · exact Or.inl (Or.inr ⟨a, b, hab, rfl⟩)
  refine ⟨hsu, fun c hc' => ?_, hY.clean, hY.clauseEmpty, hY.incons, hY.watching,
    hY.imp.congr rfl rfl rfl rfl, hY.marks,
    LLOK.congr (t := ({ ({ t with watches := W, arena := A } : Solver) with
      largeClausesWatchedAfterBinaryClauses := true, propagate := 0 } : Solver)) (s := sh t) rfl
      (by rw [show (sh t).refsL = t.refsL from sh_refsL hlay]; exact hrefs) hY.ll,
    ⟨hY.act.core, fun c hc' x hx hlt => ?_, hY.act.dec, hY.act.units, hY.act.ext⟩, hx, hY.levelsEmpty, hY.shrinkEmpty, hY.anaEmpty,
    hY.cap.mono (SzMono.of_eq rfl rfl rfl rfl rfl hI.wsz rfl rfl rfl rfl rfl) rfl⟩
  · show InvSAt _ 0 c
    rw [invSAt_congr (t := ({ ({ t with watches := W, arena := A } : Solver) with
      largeClausesWatchedAfterBinaryClauses := true, propagate := 0 } : Solver)) (s := t) rfl rfl]
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hs3 : 3 ≤ (A.size r).toNat := by rw [hsz r hr]; exact (hB.live r hr).1
      have hno : ∀ w ∈ A.litsL r, ∀ k, ¬ t.PropFalseAt 0 w k := by
        intro w hw k f0
        have hw0 : w ∈ t.clauseL r := (hdone r hr).2.subset hw
        rcases f0.2 with ⟨p, -, hp, -⟩ | ⟨hn, -, -⟩
        · omega
        · exact absurd (hN r hr w hw0 f0.1) hn
      refine ⟨fun w0 w1 rest he k0 k1 f0 _ => absurd f0 (hno w0 (by rw [he]; simp) k0),
        fun w0 w1 rest he k f1 _ => absurd f1 (hno w1 (by rw [he]; simp) k),
        fun w0 w1 x rest he k f0 _ => absurd f0 (hno w0 (by rw [he]; simp) k)⟩
    · refine ⟨fun w0 w1 rest he k0 k1 f0 f1 => ?_, fun a' b' rest he k f _ => ?_,
        fun _ _ _ _ he => by simp at he⟩
      · simp at he; obtain ⟨rfl, rfl, -⟩ := he
        exact absurd f0.1 (hTF _ (hB.binComp hab f1.1))
      · simp at he; obtain ⟨e1, e2, -⟩ := he
        subst e1; subst e2
        have ha := hB.binComp hab f.1
        exact ⟨a, by simp, ha, by rw [hlv0 a ha]; exact Nat.zero_le _⟩
  · rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact hB.act r hr x ((hdone r hr).2.subset hx)
    · exact hY.act.db _ (Or.inr ⟨a, b, hab, rfl⟩) x hx hlt

/-- Watching the large clauses again keeps the coverage. -/
theorem cov_final {t : Solver} (hB : BSt Φ t) :
    CovRel t ({ t.watchLargeClauses with largeClausesWatchedAfterBinaryClauses := true, propagate := 0 } : Solver) := by
  have hY := hB.shd
  have hws : (sh t).WatchStruct := hY.inv.ws
  have hlay := hB.lay
  have hval : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31 := by
    intro n hn hg x hx
    have := validLit_lt ((hB.live n ⟨hn, hg⟩).2.2 x hx)
    have := hws.watchesSize; have := hws.varsBound
    constructor <;> (simp only [sh] at *; omega)
  have h2 : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat :=
    fun n hn hg => by have := (hB.live n ⟨hn, hg⟩).1; omega
  have hI := watchLargeClauses_spec hlay hval h2 hws.words
  obtain ⟨A1, A2, A3⟩ := hI.arena hlay
  have hfr := eq_of_stripRW hI.frame
  generalize t.watchLargeClauses = u at hI A1 A2 A3 hfr
  rw [← hfr] at hI A1 A2 A3 ⊢
  generalize hA : u.arena = A at hI A1 A2 A3
  generalize hW : u.watches = W at hI
  have hrefs : ({ t with watches := W, arena := A } : Solver).refsL = t.refsL := A2
  have hgar : ∀ r ∈ t.refsL, A.garbage r = t.arena.garbage r := fun r hr => (A3 r hr).1
  have hlive : ∀ r, t.LiveRef r → ({ t with watches := W, arena := A } : Solver).LiveRef r := by
    intro r ⟨h1, h2⟩
    exact ⟨by rw [hrefs]; exact h1, by show A.garbage r = false; rw [hgar r h1]; exact h2⟩
  have hbin : ∀ a b, t.BinWatched a b → ({ t with watches := W, arena := A } : Solver).BinWatched a b := by
    intro a b hab
    obtain ⟨E, hE, -, -⟩ := hI.ent a
    show WEntry.bin b ∈ ({ t with watches := W, arena := A } : Solver).entries a
    rw [hE]; exact List.mem_append_left _ hab
  refine CovRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun x hx => hτ.roots x hx⟩) rfl rfl rfl
  rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
  · obtain ⟨x, hx, hxv⟩ := hτ.irr _ (Or.inl ⟨r, hlive r hr,
      by show A.redundant r = false; rw [(A3 r hr.1).2.1]; exact hred, rfl⟩)
    obtain ⟨-, d2, -⟩ := hI.done r hr.1 hr.2
    exact ⟨x, d2.subset hx, hxv⟩
  · exact hτ.irr _ (Or.inr ⟨a, b, hbin a b hab, rfl⟩)

end Final

end Solver
end LeanKissat
