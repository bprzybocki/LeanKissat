import LeanKissat.Proofs.ElimGenInner

/-!
# The outer loop of `generate_resolvents`

`genOuter` marks the literals of each first antecedent, resolves it against the second
antecedents and unmarks them: every pair of antecedents is covered (`genOuter_spec`).
-/

namespace LeanKissat
namespace Solver

/-! ### Marking the literals of a clause -/

theorem foldl_mark (lit : Lit) (v : UInt8) : ∀ (L : List Lit) (m : ByteArray),
    (L.foldl (fun m o => if o == lit then m else m.set! o.toNat v) m).size = m.size ∧
    ∀ j, (L.foldl (fun m o => if o == lit then m else m.set! o.toNat v) m).get! j =
      if (∃ o ∈ L, o ≠ lit ∧ o.toNat = j) ∧ j < m.size then v else m.get! j := by
  intro L
  induction L with
  | nil => intro m; simp
  | cons x L ih =>
    intro m
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (if x == lit then m else m.set! x.toNat v)
    have hs : (if x == lit then m else m.set! x.toNat v).size = m.size := by split <;> simp
    refine ⟨h1.trans hs, fun j => ?_⟩
    rw [h2 j, hs]
    by_cases e : (x == lit) = true
    · have e' : x = lit := by simpa using e
      simp only [e, ite_true]
      congr 1
      apply propext
      constructor
      · rintro ⟨⟨o, ho, hne, hj⟩, hl⟩; exact ⟨⟨o, List.mem_cons_of_mem _ ho, hne, hj⟩, hl⟩
      · rintro ⟨⟨o, ho, hne, hj⟩, hl⟩
        rcases List.mem_cons.mp ho with rfl | ho
        · exact absurd e' hne
        · exact ⟨⟨o, ho, hne, hj⟩, hl⟩
    · have e' : x ≠ lit := by simpa using e
      simp only [e, Bool.false_eq_true, ite_false]
      rw [ByteArray.get!_set!]
      by_cases hj : (∃ o ∈ L, o ≠ lit ∧ o.toNat = j) ∧ j < m.size
      · rw [ite_eq_left hj, ite_eq_left ⟨⟨hj.1.choose, List.mem_cons_of_mem _ hj.1.choose_spec.1,
          hj.1.choose_spec.2⟩, hj.2⟩]
      · rw [ite_eq_right hj]
        by_cases hx : x.toNat = j ∧ x.toNat < m.size
        · rw [ite_eq_left hx, ite_eq_left ⟨⟨x, List.mem_cons_self, e', hx.1⟩, by rw [← hx.1]; exact hx.2⟩]
        · rw [ite_eq_right hx, ite_eq_right ?_]
          rintro ⟨⟨o, ho, hne, hoj⟩, hl⟩
          rcases List.mem_cons.mp ho with rfl | ho
          · exact hx ⟨hoj, by rw [hoj]; exact hl⟩
          · exact hj ⟨⟨o, ho, hne, hoj⟩, hl⟩

/-! ### The outer loop -/

section Outer
variable {Φ : (Nat → Bool) → Prop}

/-- The fixed context of the outer loop: clean marks and the antecedent watches. -/
structure GOCtx (lit : Lit) (w0s w1s : Array UInt32) (s0 : Solver) : Prop where
  clean : ∀ j, s0.marks.get! j = 0
  msize : 2 * s0.vars.toNat ≤ s0.marks.size
  wof0 : ∀ k, k < w0s.size → WOf s0 lit w0s[k]!
  wof1 : ∀ k, k < w1s.size → WOf s0 (NOT lit) w1s[k]!

/-- The invariant of the outer loop before position `i`. -/
structure GOInv (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (lit : Lit) (w0s w1s : Array UInt32)
    (s0 : Solver) (i : Nat) (s : Solver) (res : Array Lit) (Rs : List (List Lit)) : Prop where
  di : DI Φ S P conn s
  fr : GFr s0 s
  un : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit
  rl : ResList res Rs
  rv : ∀ R ∈ Rs, ResV Φ s lit R
  cov : ∀ i', i' < i → i' < w0s.size → ∀ k, k < w1s.size → wlive s w0s[i']! → wlive s w1s[k]! →
    Cov2 s Rs lit (wcl s0 lit w0s[i']!) (wcl s0 (NOT lit) w1s[k]!)

/-- The outcome of the outer loop. -/
structure GOOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (lit : Lit) (w0s w1s : Array UInt32)
    (s0 : Solver) (Rs : List (List Lit)) (r : GenState) : Prop where
  incons : r.2.1.inconsistent = true → ¬ ∃ β, Φ β
  di : r.2.1.inconsistent = false → DI Φ S P conn r.2.1
  fr : GFr s0 r.2.1
  un : ¬ r.2.1.IsTrue lit ∧ ¬ r.2.1.IsFalse lit
  cons : r.1 = false → r.2.1.inconsistent = false
  ok : r.1 = false → ∃ Rs', ResList r.2.2.1 (Rs ++ Rs') ∧ (∀ R ∈ Rs ++ Rs', ResV Φ r.2.1 lit R) ∧
    ∀ i, i < w0s.size → ∀ k, k < w1s.size → wlive r.2.1 w0s[i]! → wlive r.2.1 w1s[k]! →
      Cov2 r.2.1 (Rs ++ Rs') lit (wcl s0 lit w0s[i]!) (wcl s0 (NOT lit) w1s[k]!)

theorem GOOut.app {S : Solver → Prop} {P : Nat} {conn : Bool} {lit : Lit} {w0s w1s : Array UInt32}
    {s0 : Solver} {Rs X : List (List Lit)} {r : GenState} (h : GOOut Φ S P conn lit w0s w1s s0 (Rs ++ X) r) :
    GOOut Φ S P conn lit w0s w1s s0 Rs r := by
  refine ⟨h.incons, h.di, h.fr, h.un, h.cons, fun hf => ?_⟩
  obtain ⟨Rs', h1, h2, h3⟩ := h.ok hf
  exact ⟨X ++ Rs', by rw [← List.append_assoc]; exact h1, by rw [← List.append_assoc]; exact h2,
    fun i hi k hk h0 h1' => by rw [← List.append_assoc]; exact h3 i hi k hk h0 h1'⟩

theorem GOInv.next {S : Solver → Prop} {P : Nat} {conn : Bool} {lit : Lit} {w0s w1s : Array UInt32}
    {s0 s s' : Solver} {i : Nat} {res res' : Array Lit} {Rs Rs' : List (List Lit)}
    (I : GOInv Φ S P conn lit w0s w1s s0 i s res Rs) (D' : DI Φ S P conn s') (F : GFr s s')
    (hun : ¬ s'.IsTrue lit ∧ ¬ s'.IsFalse lit) (hrl : ResList res' (Rs ++ Rs')) (hrv : ∀ R ∈ Rs ++ Rs', ResV Φ s' lit R)
    (hcov : ∀ k, k < w1s.size → wlive s' w0s[i]! → wlive s' w1s[k]! →
      Cov2 s' (Rs ++ Rs') lit (wcl s0 lit w0s[i]!) (wcl s0 (NOT lit) w1s[k]!)) :
    GOInv Φ S P conn lit w0s w1s s0 (i + 1) s' res' (Rs ++ Rs') := by
  refine ⟨D', I.fr.trans F, hun, hrl, hrv, fun i' hi' hi'' k hk h0 h1 => ?_⟩
  by_cases e : i' = i
  · subst e; exact hcov k hk h0 h1
  · have hl : ∀ w, wlive s' w → wlive s w := fun w h => by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (F.live _ h)
    exact (I.cov i' (by omega) hi'' k hk (hl _ h0) (hl _ h1)).mono F.tru (fun R hR => List.mem_append_left _ hR)

theorem genOuter_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {lit : Lit} {w0s w1s : Array UInt32}
    {s0 : Solver} (limit : UInt64) (clslim : Nat) (hC : GOCtx lit w0s w1s s0) :
    ∀ m i s res Rs resolved, w0s.size - i = m → GOInv Φ S P conn lit w0s w1s s0 i s res Rs →
      GOOut Φ S P conn lit w0s w1s s0 Rs (genOuter lit w0s w1s limit clslim i s res resolved) := by
  intro m
  induction m with
  | zero =>
    intro i s res Rs resolved hm I
    rw [genOuter, ite_eq_right (by omega)]
    exact ⟨fun h => by rw [I.di.incons] at h; simp at h, fun _ => I.di, I.fr, I.un, fun _ => I.di.incons,
      fun _ => ⟨[], by simp; exact I.rl, by simp; exact I.rv, fun i' hi' k hk h0 h1 => by
        rw [List.append_nil]; exact I.cov i' (by omega) hi' k hk h0 h1⟩⟩
  | succ m ih =>
    intro i s res Rs resolved hm I
    have hi : i < w0s.size := by omega
    have D := I.di
    have hc : s.Core := D.core
    have hw0 : WOf s0 lit w0s[i]! := hC.wof0 i hi
    have hw : WOf s lit w0s[i]! := hw0.congr I.fr
    have hwcl : wcl s lit w0s[i]! = wcl s0 lit w0s[i]! := wcl_congr hw0 I.fr
    have next : ∀ s' res', GOInv Φ S P conn lit w0s w1s s0 (i + 1) s' res' Rs →
        GOOut Φ S P conn lit w0s w1s s0 Rs (genOuter lit w0s w1s limit clslim (i + 1) s' res' resolved) :=
      fun s' res' I' => ih (i + 1) s' res' Rs resolved (by omega) I'
    rw [genOuter, ite_eq_left hi]
    dsimp only
    split
    · rename_i hg
      have := I.next (Rs' := []) D (GFr.refl s) I.un (by rw [List.append_nil]; exact I.rl)
        (by rw [List.append_nil]; exact I.rv) (fun k _ h0 _ => by
          exfalso
          unfold watchGarbage at hg
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
          rcases h0 with h0 | h0
          · rw [h0] at hg; simp at hg
          · rw [h0.2] at hg; simp at hg)
      rw [List.append_nil] at this
      exact next _ _ this
    rename_i hg
    have hl : wlive s w0s[i]! := by
      unfold watchGarbage at hg
      by_cases hb : watchIsBinary w0s[i]! = true
      · exact Or.inl hb
      · have hb' : watchIsBinary w0s[i]! = false := by simpa using hb
        right
        refine ⟨(hw.2 hb').1, ?_⟩
        revert hg; rw [hb']; cases s.arena.garbage (watchRef w0s[i]!) <;> simp
    have hA := D.ante hw hl
    have hcs : (s.watchLits lit w0s[i]!).toList = wcl s lit w0s[i]! := watchLits_toList _ _ _
    have SL := satLit_spec hc lit (s.watchLits lit w0s[i]!) _ 0 rfl
    split
    · -- a satisfied first antecedent
      rename_i o ho
      obtain ⟨o1, o2, o3⟩ := SL.1 o ho
      rw [hcs, hwcl] at o1
      split
      · have := I.next (Rs' := []) D (GFr.refl s) I.un (by rw [List.append_nil]; exact I.rl)
          (by rw [List.append_nil]; exact I.rv) (fun k _ _ _ => cov2_left o1 o2 o3)
        rw [List.append_nil] at this
        exact next _ _ this
      · rename_i hb
        have hb' : watchIsBinary w0s[i]! = false := by simpa using hb
        have hr : s.LiveRef (watchRef w0s[i]!) := by
          rcases hl with hl | hl
          · rw [hl] at hb'; simp at hb'
          · exact hl
        have ho' : o ∈ s.clauseL (watchRef w0s[i]!) := by
          rw [← hwcl] at o1; unfold wcl at o1; rw [ite_eq_right (by rw [hb']; simp)] at o1; exact o1
        have hS := updateAfterRemovingClause_sched (s.markClauseAsGarbage (watchRef w0s[i]!)) (watchRef w0s[i]!) o
        have D2 := (D.garbageSat hr.1 ⟨o, ho', o3⟩).sched hS
        have Fl : GFr s (s.eliminateClause (watchRef w0s[i]!) o) :=
          (GFr.mcg D.lay hr.1 ⟨o, ho', o3⟩).trans (GFr.sched hS)
        have hasg : (s.eliminateClause (watchRef w0s[i]!) o).asg = s.asg := by
          unfold eliminateClause; rw [hS.fields.2.2.1, mcg_asg]
        have hT : ∀ x, (s.eliminateClause (watchRef w0s[i]!) o).IsTrue x ↔ s.IsTrue x :=
          fun x => by unfold IsTrue; rw [hasg]
        have hF : ∀ x, (s.eliminateClause (watchRef w0s[i]!) o).IsFalse x ↔ s.IsFalse x :=
          fun x => by unfold IsFalse; rw [hasg]
        have := I.next (Rs' := []) D2 Fl ⟨fun h => I.un.1 ((hT _).mp h), fun h => I.un.2 ((hF _).mp h)⟩
          (by rw [List.append_nil]; exact I.rl)
          (fun R hR => by
            rw [List.append_nil] at hR
            exact (I.rv R hR).congr Fl.vars (fun x hx => Fl.nv x ((I.rv R hR).valid x hx)))
          (fun k _ _ _ => cov2_left o1 o2 ((hT _).mpr o3))
        rw [List.append_nil] at this
        exact next _ _ this
    · -- resolving the first antecedent
      rename_i ho
      have hn := SL.2 ho
      have hnt : ∀ x ∈ (s.watchLits lit w0s[i]!).toList, x ≠ lit → ¬ s.IsTrue x := by
        intro x hx hne
        obtain ⟨k, hk, e⟩ := List.getElem_of_mem hx
        have hk' : k < (s.watchLits lit w0s[i]!).size := by simpa using hk
        have e' : (s.watchLits lit w0s[i]!)[k]! = x := by rw [getElem!_pos _ k hk', ← e]; simp
        rw [← e']; exact hn k (Nat.zero_le _) hk' (by rw [e']; exact hne)
      have hclean : ∀ j, s.marks.get! j = 0 := fun j => by rw [I.fr.marks]; exact hC.clean j
      have hmsz : 2 * s.vars.toNat ≤ s.marks.size := by rw [I.fr.marks, I.fr.vars]; exact hC.msize
      obtain ⟨FM1, FM2⟩ := foldl_mark lit 1 (s.watchLits lit w0s[i]!).toList s.marks
      rw [Array.foldl_toList] at FM1 FM2
      have hctx : GICtx Φ lit (s.watchLits lit w0s[i]!) w1s
          { s with marks := (s.watchLits lit w0s[i]!).foldl (fun m o => if o == lit then m else m.set! o.toNat 1) s.marks } := by
        refine ⟨by rw [hcs]; exact hA.congr rfl (fun _ _ => rfl), fun x hx => ?_,
          fun k hk => (show WOf s (NOT lit) w1s[k]! from (hC.wof1 k hk).congr I.fr)⟩
        show _ ↔ _
        rw [FM2]
        have hxs : x.toNat < s.marks.size := by have := validLit_lt hx; simp at this; omega
        constructor
        · intro h
          split at h
          · rename_i h'
            obtain ⟨⟨o, ho, hne, hoe⟩, -⟩ := h'
            have : o = x := UInt32.toNat_inj.mp hoe
            subst this; exact ⟨ho, hne⟩
          · exact absurd (hclean _) h
        · rintro ⟨h1, h2⟩
          rw [ite_eq_left ⟨⟨x, h1, h2, rfl⟩, hxs⟩]; decide
      have hinv : GIInv Φ S P conn lit (s.watchLits lit w0s[i]!) w1s
          { s with marks := (s.watchLits lit w0s[i]!).foldl (fun m o => if o == lit then m else m.set! o.toNat 1) s.marks }
          0 { s with marks := (s.watchLits lit w0s[i]!).foldl (fun m o => if o == lit then m else m.set! o.toNat 1) s.marks }
          res Rs :=
        ⟨D.marks _ FM1, GFr.refl _, I.un, hnt, I.rl, fun R hR => (I.rv R hR).congr rfl (fun _ _ => rfl),
          fun k hk => absurd hk (by omega)⟩
      have GO := genInner_spec (S := S) (P := P) (conn := conn) limit clslim hctx _ 0 _ res Rs resolved rfl hinv
      generalize genInner lit (s.watchLits lit w0s[i]!) w1s limit clslim 0
        { s with marks := (s.watchLits lit w0s[i]!).foldl (fun m o => if o == lit then m else m.set! o.toNat 1) s.marks }
        res resolved = r at GO ⊢
      obtain ⟨failed, s2, res2, resolved2⟩ := r
      dsimp only
      -- the marks are cleared again
      have hm2 : s2.marks = (s.watchLits lit w0s[i]!).foldl (fun m o => if o == lit then m else m.set! o.toNat 1) s.marks :=
        GO.fr.marks
      obtain ⟨FN1, FN2⟩ := foldl_mark lit 0 (s.watchLits lit w0s[i]!).toList s2.marks
      rw [Array.foldl_toList] at FN1 FN2
      have hclr : (s.watchLits lit w0s[i]!).foldl (fun m o => if o == lit then m else m.set! o.toNat 0) s2.marks = s.marks := by
        apply ByteArray.ext_get! _ _ (by rw [FN1, hm2, FM1])
        intro j
        rw [FN2, hm2, FM2, FM1, hclean]
        by_cases h : (∃ o ∈ (s.watchLits lit w0s[i]!).toList, o ≠ lit ∧ o.toNat = j) ∧ j < s.marks.size
        · rw [ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h]
      rw [hclr]
      have hDs : s2.inconsistent = false → DI Φ S P conn { s2 with marks := s.marks } := fun h =>
        (GO.di h).marks _ (by rw [hm2, FM1])
      have F3 : GFr s { s2 with marks := s.marks } :=
        ⟨rfl, GO.fr.watches, GO.fr.refs, GO.fr.cls, GO.fr.red, GO.fr.live, GO.fr.vars, GO.fr.prop, GO.fr.tru, GO.fr.nv,
          GO.fr.gsat, GO.fr.oor, GO.fr.opts⟩
      cases failed
      · -- go on
        obtain ⟨Rs', h1, h2, h3⟩ := GO.ok rfl
        simp only [Bool.false_eq_true, ite_false]
        have hinc' : s2.inconsistent = false := GO.cons rfl
        have := I.next (Rs' := Rs') (hDs hinc') F3 GO.un h1 (fun R hR => (h2 R hR).congr rfl (fun _ _ => rfl))
          (fun k hk h0 h1' => by
            have h4 := h3 k hk h1'
            rw [hcs, hwcl] at h4
            have e : wcl { s with marks := (s.watchLits lit w0s[i]!).foldl (fun m o => if o == lit then m else m.set! o.toNat 1) s.marks } (NOT lit) w1s[k]! = wcl s0 (NOT lit) w1s[k]! :=
              wcl_congr (s := s) (hC.wof1 k hk) I.fr
            rw [e] at h4
            exact h4)
        exact (ih (i + 1) _ _ (Rs ++ Rs') resolved2 (by omega) this).app
      · -- failure
        simp only [ite_true]
        exact ⟨fun h => GO.incons h, hDs, I.fr.trans F3, GO.un, fun h => absurd h (by simp),
          fun h => absurd h (by simp)⟩

end Outer

end Solver
end LeanKissat
