import LeanKissat.Proofs.CompactSweepStep

/-!
# The clause loop of the compacting sweep against the non-compacting one
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The hypotheses on the clauses to sweep: the literals are mapped, and the kept ones are moved. -/
structure SwMapH (w : Solver) (Q : List Ref) (m : Lit → Lit) (mv : Lit → Prop) : Prop where
  lit : ∀ r ∈ Q, w.arena.garbage r = false → ∀ x ∈ w.clauseL r, m x ≠ INVALID_LIT ∧ x ≠ INVALID_LIT
  moved : ∀ r ∈ Q, w.arena.garbage r = false → ∀ x ∈ w.clauseL r, w.rootF x = false → w.rootT x = false → mv x
  map : MvMap m mv w.watches.size

theorem rootT_congr' {s w : Solver} (h : s.asg = { w.asg with aReason := s.asg.aReason, aBits := s.asg.aBits })
    (x : Lit) : s.rootT x = w.rootT x := by
  unfold rootT value level'; rw [h]

/-- The clause loop (`start = 0`). -/
theorem sweepLoop_couple {w : Solver} {Q : List Ref} {m : Lit → Lit} {mv : Lit → Prop}
    (hp : SwPre w 0 Q) (hm : MapOK w Q mapLiteralNoCompact) (hH : SwMapH w Q m mv) :
    ∀ (rest : List Ref) (a b : Solver) (st : SweepState) (src : Ref) (D N : List Ref),
    SwI w 0 Q mapLiteralNoCompact a st src rest D N → SwK w 0 a st N →
    SwR m mv N st.dst src a b →
    ((a.sweepLoop mapLiteralNoCompact 0 (UInt32.ofNat w.arena.sizeWards) st src).1.outOfResources = true ∧
      (b.sweepLoop m 0 (UInt32.ofNat w.arena.sizeWards) st src).1.outOfResources = true) ∨
    ((a.sweepLoop mapLiteralNoCompact 0 (UInt32.ofNat w.arena.sizeWards) st src).2 =
        (b.sweepLoop m 0 (UInt32.ofNat w.arena.sizeWards) st src).2 ∧
      ∃ src' N', SwI w 0 Q mapLiteralNoCompact
          (a.sweepLoop mapLiteralNoCompact 0 (UInt32.ofNat w.arena.sizeWards) st src).1
          (a.sweepLoop mapLiteralNoCompact 0 (UInt32.ofNat w.arena.sizeWards) st src).2 src' [] Q N' ∧
        SwR m mv N' (a.sweepLoop mapLiteralNoCompact 0 (UInt32.ofNat w.arena.sizeWards) st src).2.dst src'
          (a.sweepLoop mapLiteralNoCompact 0 (UInt32.ofNat w.arena.sizeWards) st src).1
          (b.sweepLoop m 0 (UInt32.ofNat w.arena.sizeWards) st src).1) := by
  have hb := hp.lay.bound
  have hE : (UInt32.ofNat w.arena.sizeWards).toNat = w.arena.sizeWards := by
    rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
  intro rest
  induction rest with
  | nil =>
    intro a b st src D N hI hK hR
    have hsrc : src.toNat = w.arena.sizeWards := hI.lrest
    have hc : ¬ src < UInt32.ofNat w.arena.sizeWards := by rw [UInt32.lt_iff_toNat_lt, hE]; omega
    rw [sweepLoop.eq_1 a mapLiteralNoCompact 0 (UInt32.ofNat w.arena.sizeWards) st src,
      sweepLoop.eq_1 b m 0 (UInt32.ofNat w.arena.sizeWards) st src, dite_eq_right hc, dite_eq_right hc]
    have hq : D = Q := by have := hI.qsplit; simp at this; exact this.symm
    subst hq
    right; exact ⟨rfl, src, N, hI, hR⟩
  | cons x rest' ih =>
      intro a b st src D N hI hK hR
      obtain ⟨hxs, hlt, _, hnx, _⟩ := hI.lrest
      subst x
      have hwp0 := wardsOfClause_pos (w.arena.ext src)
      have hc : src < UInt32.ofNat w.arena.sizeWards := by rw [UInt32.lt_iff_toNat_lt, hE]; omega
      rw [sweepLoop.eq_1 a mapLiteralNoCompact 0 (UInt32.ofNat w.arena.sizeWards) st src,
        sweepLoop.eq_1 b m 0 (UInt32.ofNat w.arena.sizeWards) st src, dite_eq_left hc, dite_eq_left hc]
      dsimp only
      obtain ⟨_, hT, hnext, hrest, e0, e2, en, ee⟩ := hI.head
      have hle := LayoutTo.le hrest
      have hm4 := hp.lay.mult4
      have hwp := wardsOfClause_pos (w.arena.ext src)
      have hfits := wardsOfClause_fits (w.arena.ext src)
      have hsz_ext := size_le_ext w.arena src
      -- the clause at `src` reads the same in `a` and `b`
      have hEa : EqOn w.arena a.arena (4 * src.toNat) (4 * src.toNat + 4 * wardsOfClause (w.arena.ext src)) :=
        (hI.untouched.symm.mono (Nat.le_refl _) (by omega))
      obtain ⟨ea, hTa⟩ := ext_of_eqOn hEa hT
      have hEb : EqOn a.arena b.arena (4 * src.toNat) (4 * src.toNat + 4 * wardsOfClause (a.arena.ext src)) :=
        fun j h1 _ => (hR.hi j h1).symm
      obtain ⟨eb, _⟩ := ext_of_eqOn hEb hTa
      have hnb : b.arena.nextClause src = a.arena.nextClause src := nextClause_congr eb
      have hlt' : src < a.arena.nextClause src := by rw [UInt32.lt_iff_toNat_lt, en, hnx]; omega
      have hltb : src < b.arena.nextClause src := by rw [hnb]; exact hlt'
      rw [dite_eq_left hlt', dite_eq_left hltb]
      rw [hnb, en]
      have hsrcQ : src ∈ Q := by rw [hI.qsplit]; simp
      have hga : a.arena.garbage src = w.arena.garbage src := by unfold Arena.garbage; rw [flag_eq_of_word0 e0]
      have hlitA : ∀ k < (a.arena.size src).toNat, a.arena.lit src k = w.arena.lit src k := by
        intro k hk; rw [e2] at hk
        exact (hI.untouched (litPos src k) (by simp [litPos, base]; omega) (by simp [litPos, base]; omega))
      have hmemA : ∀ k < (a.arena.size src).toNat, w.arena.lit src k ∈ w.clauseL src := by
        intro k hk; rw [e2] at hk; unfold clauseL; exact List.mem_map.mpr ⟨k, by simpa using hk, rfl⟩
      obtain ⟨c1, c2, c3⟩ := sweepClause_couple hR (by rw [hI.wsz]; exact hH.map) hI.dst2
        (by rw [e2, en, hnext]; simp [litPos, base]; omega)
        (by rw [en, hI.wsize, hm4]; omega)
        (by rw [en, ee]; exact hnext)
        (fun hg k hk => by
          rw [hlitA k hk]; exact hH.lit src hsrcQ (by rw [← hga]; exact hg) _ (hmemA k hk))
        (fun hg k hk hf ht => by
          rw [hlitA k hk] at hf ht ⊢
          rw [(rootF_congr hI.asg _).1] at hf; rw [(rootF_congr hI.asg _).2.1] at ht
          exact hH.moved src hsrcQ (by rw [← hga]; exact hg) _ (hmemA k hk) hf ht)
      rw [← c1]
      rcases sweepClause_spec hp hm hI hK with hoor | ⟨N', hN', hI', hK'⟩
      · left
        have hoorb : (b.sweepClause m 0 st src).1.outOfResources = true := by
          rcases c3 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [stripC_oor h.strip]; exact hoor; exact hoor
        exact ⟨sweepLoop_oor _ _ _ _ _ _ hoor, sweepLoop_oor _ _ _ _ _ _ hoorb⟩
      · -- the old new clauses keep their layout
        have hpre : LayoutTo (a.sweepClause mapLiteralNoCompact 0 st src).1.arena 0 st.dst.toNat N :=
          (newPart_congr hI.lnew (fun j _ hj => c2 j hj)).1
        have hlay' := hI'.lnew
        have hR' : SwR m mv N' (a.sweepClause mapLiteralNoCompact 0 st src).2.dst (w.arena.nextClause src)
            (a.sweepClause mapLiteralNoCompact 0 st src).1 (b.sweepClause m 0 st src).1 := by
          rw [← en]
          rcases c3 with ⟨hd, h⟩ | ⟨hd, h⟩
          · rcases hN' with rfl | rfl
            · rw [hd]; exact h
            · exfalso; rw [hd] at hlay'
              have := LayoutTo_unique hlay' hpre; simp at this
          · rcases hN' with rfl | rfl
            · exfalso
              have e1 := hlay'.end_eq
              have e2 := hpre.end_eq
              omega
            · exact h
        exact ih _ _ _ _ (D ++ [src]) N' hI' hK' hR'


/-- The relation after the sweep: the chain clauses `N` of the non-compacting result are mapped. -/
structure SwPost (m : Lit → Lit) (mv : Lit → Prop) (N : List Ref) (a b : Solver) : Prop where
  strip : stripC b = stripC a
  wsize : b.arena.words.size = a.arena.words.size
  cl : ∀ x ∈ N, b.arena.word0 x = a.arena.word0 x ∧ b.arena.searched x = a.arena.searched x ∧
    b.arena.size x = a.arena.size x ∧ ∀ i < (a.arena.size x).toNat, b.arena.lit x i = m (a.arena.lit x i)
  wat : WRel m mv a b
  clK : ∀ x ∈ N, ∀ i < (a.arena.size x).toNat, mv (a.arena.lit x i)

theorem stripC_lastIrr {a b : Solver} (h : stripC b = stripC a) : b.lastIrredundant = a.lastIrredundant := by
  have := congrArg Solver.lastIrredundant h; exact this

def frVal (d : Ref) : Option Ref → Ref
  | none => INVALID_REF
  | some r => if r ≥ d then INVALID_REF else r

def liVal (d : Ref) : Option Ref → Ref
  | none => INVALID_REF
  | some r => if d ≤ r then INVALID_REF else r

theorem sweepFinal_eq (t : Solver) (d : Ref) (fr li : Option Ref) :
    ((t.updateFirstReducibleEnd d fr).updateLastIrredundantEnd d li).resetLastLearned =
      { t with firstReducible := frVal d fr, lastIrredundant := liVal d li, lastLearned := #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] } := by
  unfold updateFirstReducibleEnd updateLastIrredundantEnd resetLastLearned frVal liVal
  cases fr <;> cases li <;> dsimp only <;> (try split) <;> (try split) <;> rfl

theorem sweepFinal_stripC {x y : Solver} (h : stripC y = stripC x) (d : Ref) (fr li : Option Ref) :
    stripC ((y.updateFirstReducibleEnd d fr).updateLastIrredundantEnd d li).resetLastLearned =
      stripC ((x.updateFirstReducibleEnd d fr).updateLastIrredundantEnd d li).resetLastLearned := by
  rw [sweepFinal_eq, sweepFinal_eq]
  show { stripC y with firstReducible := frVal d fr, lastIrredundant := liVal d li, lastLearned := #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] } = { stripC x with firstReducible := frVal d fr, lastIrredundant := liVal d li, lastLearned := #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] }
  rw [h]

/-- The compacting sweep against the non-compacting one (`start = 0`). -/
theorem sparseSweep_couple {w v : Solver} {Q : List Ref} {m : Lit → Lit} {mv : Lit → Prop}
    (hp : SwPre w 0 Q) (hm : MapOK w Q mapLiteralNoCompact) (hH : SwMapH w Q m mv)
    (hR0 : SwR m mv [] 0 0 w v) :
    ((w.sparseSweepGarbageClauses 0 mapLiteralNoCompact).2.outOfResources = true ∧
      (v.sparseSweepGarbageClauses 0 m).2.outOfResources = true) ∨
    ((w.sparseSweepGarbageClauses 0 mapLiteralNoCompact).1 = (v.sparseSweepGarbageClauses 0 m).1 ∧
      SwPost m mv (w.sparseSweepGarbageClauses 0 mapLiteralNoCompact).2.refsL
        (w.sparseSweepGarbageClauses 0 mapLiteralNoCompact).2 (v.sparseSweepGarbageClauses 0 m).2) := by
  have hsw : v.arena.sizeWards = w.arena.sizeWards := by unfold Arena.sizeWards; rw [hR0.wsize]
  have hli := stripC_lastIrr hR0.strip
  unfold sparseSweepGarbageClauses
  dsimp only
  rw [hsw, hli]
  have hlen := hp.lq.length_le
  have L := sweepLoop_couple hp hm hH Q w v _ 0 [] [] (sweep_init hp
    { dst := 0, lastIrredundant := if (0 : Ref) != 0 then
        (if w.lastIrredundant == INVALID_REF then none else some w.lastIrredundant) else none } rfl rfl)
    (swk_init0 w) hR0
  generalize w.sweepLoop mapLiteralNoCompact 0 (UInt32.ofNat w.arena.sizeWards)
    { dst := 0, lastIrredundant := if (0 : Ref) != 0 then
        (if w.lastIrredundant == INVALID_REF then none else some w.lastIrredundant) else none }
    0 = Ra at L ⊢
  generalize v.sweepLoop m 0 (UInt32.ofNat w.arena.sizeWards)
    { dst := 0, lastIrredundant := if (0 : Ref) != 0 then
        (if w.lastIrredundant == INVALID_REF then none else some w.lastIrredundant) else none }
    0 = Rb at L ⊢
  obtain ⟨r1, st⟩ := Ra
  obtain ⟨r1b, stb⟩ := Rb
  dsimp only at L ⊢
  obtain ⟨f1, f2, f3, f4, f5⟩ := sweepFinal_fields r1 st.dst st.firstReducible st.lastIrredundant
  obtain ⟨g1, g2, g3, g4, g5⟩ := sweepFinal_fields r1b stb.dst stb.firstReducible stb.lastIrredundant
  rcases L with ⟨h1, h2⟩ | ⟨hst, src', N, hI, hR⟩
  · left
    exact ⟨by show _ = true; rw [show ∀ t : Solver, ({ t with arena := { words := t.arena.words.shrink (4 * st.dst.toNat) } } : Solver).outOfResources = t.outOfResources from fun _ => rfl, f4]; exact h1,
      by show _ = true; rw [show ∀ t : Solver, ({ t with arena := { words := t.arena.words.shrink (4 * stb.dst.toNat) } } : Solver).outOfResources = t.outOfResources from fun _ => rfl, g4]; exact h2⟩
  subst hst
  right
  refine ⟨rfl, ?_⟩
  have hd1 := hI.dst1
  have hd2 := hI.dst2
  have hsrc : src'.toNat = w.arena.sizeWards := hI.lrest
  have hm4 := hp.lay.mult4
  have hbd := hp.lay.bound
  have hrs : r1.arena.words.size = 4 * w.arena.sizeWards := by rw [hI.wsize, hm4]
  have hrsb : r1b.arena.words.size = 4 * w.arena.sizeWards := by rw [hR.wsize, hrs]
  have hS3 := sweepFinal_stripC hR.strip st.dst st.firstReducible st.lastIrredundant
  generalize ((r1.updateFirstReducibleEnd st.dst st.firstReducible).updateLastIrredundantEnd st.dst
    st.lastIrredundant).resetLastLearned = s3 at f1 f2 f3 f4 f5 hS3 ⊢
  generalize ((r1b.updateFirstReducibleEnd st.dst st.firstReducible).updateLastIrredundantEnd st.dst
    st.lastIrredundant).resetLastLearned = s3b at g1 g2 g3 g4 g5 hS3 ⊢
  generalize ht : ({ s3 with arena := { words := s3.arena.words.shrink (4 * st.dst.toNat) } } : Solver) = t
  generalize htb : ({ s3b with arena := { words := s3b.arena.words.shrink (4 * st.dst.toNat) } } : Solver) = tb
  have tA : t.arena.words = r1.arena.words.shrink (4 * st.dst.toNat) := by rw [← ht, f1]
  have tAb : tb.arena.words = r1b.arena.words.shrink (4 * st.dst.toNat) := by rw [← htb, g1]
  have tsz : t.arena.words.size = 4 * st.dst.toNat := by rw [tA, U32Vec.size_shrink]; omega
  have tszb : tb.arena.words.size = 4 * st.dst.toNat := by rw [tAb, U32Vec.size_shrink]; omega
  have tsw : t.arena.sizeWards = st.dst.toNat := by unfold Arena.sizeWards; rw [tsz]; omega
  have tEq : EqOn t.arena r1.arena 0 (4 * st.dst.toNat) := by
    intro j _ hj; rw [tA, U32Vec.get!_shrink, ite_eq_left hj]
  have tEqb : EqOn tb.arena r1b.arena 0 (4 * st.dst.toNat) := by
    intro j _ hj; rw [tAb, U32Vec.get!_shrink, ite_eq_left hj]
  obtain ⟨n1, _⟩ := newPart_congr hI.lnew (tEq.mono (Nat.zero_le _) (Nat.le_refl _))
  have hall : LayoutTo t.arena 0 t.arena.sizeWards N := by rw [tsw]; exact n1
  have hch : t.arena.chain 0 t.arena.sizeWards = N := hall.chain_eq _ (by
    have := hall.length_le; simp at this ⊢; omega)
  have hS : stripC tb = stripC t := by
    rw [← ht, ← htb, stripC_arena s3b, stripC_arena s3]; exact hS3
  show SwPost m mv t.refsL t tb
  unfold refsL; rw [hch]
  have twat : t.watches = r1.watches := by rw [← ht]; exact f3
  have twatb : tb.watches = r1b.watches := by rw [← htb]; exact g3
  refine ⟨hS, by rw [tsz, tszb], fun x hx => ?_, hR.wat.congr twat twatb, fun x hx i hi => ?_⟩
  rotate_left
  · have hbx := hR.below x hx
    have e2 : t.arena.words.get! (4 * x.toNat + 2) = r1.arena.words.get! (4 * x.toNat + 2) :=
      tEq _ (Nat.zero_le _) (by omega)
    have hsx : t.arena.size x = r1.arena.size x := e2
    rw [hsx] at hi
    have ei : t.arena.words.get! (4 * x.toNat + 3 + i) = r1.arena.words.get! (4 * x.toNat + 3 + i) :=
      tEq _ (Nat.zero_le _) (by omega)
    show mv (t.arena.words.get! (4 * x.toNat + 3 + i))
    rw [ei]; exact hR.clK x hx i hi
  obtain ⟨c1, c2, c3, c4⟩ := hR.cl x hx
  have hbx := hR.below x hx
  have e : ∀ j, j < 4 * x.toNat + 3 + (r1.arena.size x).toNat →
      tb.arena.words.get! j = r1b.arena.words.get! j ∧ t.arena.words.get! j = r1.arena.words.get! j :=
    fun j hj => ⟨tEqb j (Nat.zero_le _) (by omega), tEq j (Nat.zero_le _) (by omega)⟩
  have e0 := e (4 * x.toNat) (by omega)
  have e1 := e (4 * x.toNat + 1) (by omega)
  have e2 := e (4 * x.toNat + 2) (by omega)
  have hsx : t.arena.size x = r1.arena.size x := e2.2
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · show tb.arena.words.get! (4 * x.toNat) = t.arena.words.get! (4 * x.toNat); rw [e0.1, e0.2]; exact c1
  · show tb.arena.words.get! (4 * x.toNat + 1) = t.arena.words.get! (4 * x.toNat + 1); rw [e1.1, e1.2]; exact c2
  · show tb.arena.words.get! (4 * x.toNat + 2) = t.arena.words.get! (4 * x.toNat + 2); rw [e2.1, e2.2]; exact c3
  · rw [hsx] at hi
    have ei := e (4 * x.toNat + 3 + i) (by omega)
    show tb.arena.words.get! (4 * x.toNat + 3 + i) = m (t.arena.words.get! (4 * x.toNat + 3 + i))
    rw [ei.1, ei.2]; exact c4 i hi

end Solver
end LeanKissat
