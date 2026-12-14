import LeanKissat.Proofs.SubstSCEnd

/-!
# Eliminating a substituted variable

`kissat_mark_eliminated_variable` on an active unassigned variable that occurs in no clause keeps
the search invariants (`markElim_searchInv`): the variable becomes inactive and never-activated, its
external variable eliminated with a fresh position on the `eliminated` stack.
-/

namespace LeanKissat
namespace Solver

section Fields

/-- The flags, queue and heap of `kissat_mark_eliminated_variable`. -/
def meF (s : Solver) (x : UInt32) : Solver := (s.setVarFlag x VarFlags.eliminated true).deactivateVariable x

theorem markElim_eq (s : Solver) (x : UInt32) : s.markEliminatedVariable x =
    { meF s x with
      importLit := s.importLit.set! (s.exportLiteral (LIT x)).natAbs (UInt32.ofNat s.eliminated.size)
      importBits := s.importBits.set! (s.exportLiteral (LIT x)).natAbs
        (s.importBits.get! (s.exportLiteral (LIT x)).natAbs ||| ImportBits.eliminated)
      eliminated := s.eliminated.push 0
      asg := { s.asg with unassigned := s.asg.unassigned - 1 } } := by
  unfold markEliminatedVariable meF deactivateVariable
  simp only [setVarFlag]
  split <;> rfl

theorem meF_fields (s : Solver) (x : UInt32) :
    (meF s x).queue = s.queue.dequeue x ∧
    (meF s x).scores = (if s.scores.contains x then s.scores.pop x else s.scores) ∧
    (meF s x).stable = s.stable ∧ (meF s x).asg = s.asg ∧ (meF s x).arena = s.arena ∧
    (meF s x).watches = s.watches ∧ (meF s x).vars = s.vars ∧ (meF s x).exportMap = s.exportMap ∧
    (meF s x).importLit = s.importLit ∧ (meF s x).importBits = s.importBits ∧ (meF s x).units = s.units ∧
    (meF s x).extend = s.extend ∧ (meF s x).eliminated = s.eliminated := by
  unfold meF deactivateVariable
  simp only [setVarFlag]
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem meF_flag_ne (s : Solver) (x : UInt32) (v : Nat) (hv : v ≠ x.toNat) :
    (meF s x).flags.get! v = s.flags.get! v := by
  unfold meF deactivateVariable
  simp only [setVarFlag]
  split <;> simp only [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hv)]

theorem meF_flag_self (s : Solver) (x : UInt32) (hx : x.toNat < s.flags.size) :
    (meF s x).flags.get! x.toNat = (s.flags.get! x.toNat ||| VarFlags.eliminated) &&& ~~~VarFlags.active := by
  unfold meF deactivateVariable
  simp only [setVarFlag, varFlags]
  split <;> simp [U32Vec.get!_set!, hx]

theorem meF_size (s : Solver) (x : UInt32) : (meF s x).flags.size = s.flags.size := by
  unfold meF deactivateVariable; simp only [setVarFlag]; split <;> simp

theorem meF_self (s : Solver) (x : UInt32) (hx : x.toNat < s.flags.size) :
    actF (meF s x).flags x.toNat = false ∧ fixF (meF s x).flags x.toNat = fixF s.flags x.toNat ∧
    elimF (meF s x).flags x.toNat = true := by
  unfold actF fixF elimF; rw [meF_flag_self s x hx]
  generalize s.flags.get! x.toNat = w
  simp only [VarFlags.fixed, VarFlags.active, VarFlags.eliminated]
  refine ⟨?_, ?_, ?_⟩
  · have : ((w ||| 16) &&& ~~~1) &&& 1 = 0 := by bv_k
    rw [this]; rfl
  · have : ((w ||| 16) &&& ~~~1) &&& 128 = w &&& 128 := by bv_k
    rw [this]
  · have : ((w ||| 16) &&& ~~~1) &&& 16 = 16 := by bv_k
    rw [this]; decide

theorem meF_ne (s : Solver) (x : UInt32) (v : Nat) (hv : v ≠ x.toNat) :
    actF (meF s x).flags v = actF s.flags v ∧ fixF (meF s x).flags v = fixF s.flags v ∧
    elimF (meF s x).flags v = elimF s.flags v := by
  unfold actF fixF elimF; rw [meF_flag_ne s x v hv]; exact ⟨rfl, rfl, rfl⟩

/-- The solver without the fields written by `meF`. -/
def stD (s : Solver) : Solver := { s with flags := default, active := 0, queue := default, scores := default }

theorem stD_meF (s : Solver) (x : UInt32) : stD (meF s x) = stD s := by
  unfold meF deactivateVariable stD
  simp only [setVarFlag]
  split <;> rfl

theorem meF_same (s : Solver) (x : UInt32) : Same (meF s x) s := by
  have h := stD_meF s x
  have e : ∀ {α : Type} (g : Solver → α), (∀ y, g (stD y) = g y) → g (meF s x) = g s := by
    intro α g hg; rw [← hg (meF s x), ← hg s, h]
  exact ⟨e (·.asg) (fun _ => rfl), e (·.arena) (fun _ => rfl), e (·.watches) (fun _ => rfl),
    e (·.delayed) (fun _ => rfl), e (·.vars) (fun _ => rfl), e (·.level) (fun _ => rfl),
    e (·.frameTrail) (fun _ => rfl), e (·.propagate) (fun _ => rfl), e (·.options) (fun _ => rfl),
    e (·.frameDecision) (fun _ => rfl), e (·.frameUsed) (fun _ => rfl), e (·.levels) (fun _ => rfl), e (·.shrinkable) (fun _ => rfl), (congrArg U32Vec.size (e (·.analyzed) (fun _ => rfl)))⟩

end Fields

section Act

/-- The activity invariant after eliminating the active unassigned variable `x`. -/
theorem ActF.elimVar {f f' : U32Vec} {a : Asg} {n : Nat} (h : ActF f a n) {x : Nat} (hx : x < n)
    (hact : actF f x = true) (hun : asgF a x = false)
    (hne : ∀ v, v ≠ x → actF f' v = actF f v ∧ fixF f' v = fixF f v ∧ elimF f' v = elimF f v)
    (hself : actF f' x = false ∧ fixF f' x = fixF f x ∧ elimF f' x = true) (hsz : f'.size = f.size) :
    ActF f' { a with unassigned := a.unassigned - 1 } n := by
  have hnv : nvF f a x = false := by unfold nvF; rw [hact]; rfl
  have hnv' : nvF f' a x = true := by unfold nvF; rw [hself.1, hun]; rfl
  have hN : ∀ v, v ≠ x → nvF f' a v = nvF f a v := fun v hv => by unfold nvF; rw [(hne v hv).1]
  have hcnt := h.count
  have hA : ∀ v, asgF { a with unassigned := a.unassigned - 1 } v = asgF a v := fun _ => rfl
  have hAL : ({ a with unassigned := a.unassigned - 1 } : Asg).aLevel = a.aLevel := rfl
  have hlt := countP_disj_lt (asgF a) (nvF f a) (fun w hw => asgF_nvF f a w hw) x hun hnv n hx
  have hcf : cntNF f' { a with unassigned := a.unassigned - 1 } n = cntNF f a n + 1 :=
    countP_range_succ_one (nvF f a) (nvF f' a) x n (fun i _ hi => (hN i hi).symm) hnv hnv' n (Nat.le_refl _) hx
  have hca : cntAF { a with unassigned := a.unassigned - 1 } n = cntAF a n := rfl
  have hu1 : 1 ≤ a.unassigned.toNat := by unfold cntAF cntNF at hcnt; omega
  have hfix : fixF f x = false := by
    cases e : fixF f x
    · rfl
    · have := (h.fixd x hx).mp e; rw [hun] at this; simp at this
  refine ⟨?_, fun v hv h1 h2 => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv he => ?_, by rw [hsz]; exact h.fsize,
    fun v hv => ?_, fun v hv => ?_⟩
  · show (a.unassigned - 1).toNat + _ + _ = n
    rw [hca, hcf]
    have : (a.unassigned - 1).toNat = a.unassigned.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp
    rw [this]; omega
  · rw [hA] at h1; rw [hAL] at h2
    have hvx : v ≠ x := fun e => by subst e; rw [hun] at h1; simp at h1
    rw [(hne v hvx).1]; exact h.shape v hv h1 h2
  · by_cases e : v = x
    · subst e; rw [hself.1] at hv; simp at hv
    · rw [(hne v e).1] at hv; exact h.bound v hv
  · by_cases e : v = x
    · subst e; rw [hself.2.1, hfix, hA, hun]; simp
    · rw [(hne v e).2.1, hA, hAL]; exact h.fixd v hv
  · by_cases e : v = x
    · subst e; exact ⟨hself.1, by rw [hself.2.1, hfix], by rw [hA]; exact hun⟩
    · rw [(hne v e).2.2] at he
      obtain ⟨k1, k2, k3⟩ := h.elim v hv he
      exact ⟨by rw [(hne v e).1]; exact k1, by rw [(hne v e).2.1]; exact k2, by rw [hA]; exact k3⟩
  · have e : v ≠ x := by omega
    rw [(hne v e).2.1, (hne v e).2.2]; exact h.hi v hv
  · by_cases e : v = x
    · subst e; exact hself.1
    · rw [(hne v e).2.1] at hv; rw [(hne v e).1]; exact h.fna v hv

/-- A queue linking exactly the variables `A` is well formed for every predicate holding on them. -/
theorem qok_of_ql {A : Nat → Bool} {n : Nat} {q : Queue} {G : UInt32 → Prop} (h : Queue.QL A n q)
    (hG : ∀ x : UInt32, x.toNat < n → A x.toNat = true → G x) (hGn : ∀ x, G x → x.toNat < n) :
    Queue.QOK G q := by
  obtain ⟨L, hL, hs⟩ := h
  have hmemG : ∀ x ∈ L, G x := fun x hx => hG x ((hL.mem x).mp hx).1 ((hL.mem x).mp hx).2
  have gd : ∀ x, x = DISCONNECT ∨ x ∈ L → Queue.GoodD G x := fun x h => by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (hmemG x h)
  refine ⟨gd _ hs, gd _ hL.last_mem, fun v hv => ?_, fun v hv => ?_⟩
  · by_cases hvL : v ∈ L
    · rcases hL.bwd.link_mem (List.mem_reverse.mpr hvL) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hmemG _ (List.mem_reverse.mp h1))
    · have hvn := hGn v hv
      exact Or.inl (hL.outP _ (by have := hL.size.1; omega) (fun ⟨a, b⟩ => hvL ((hL.mem v).mpr ⟨a, b⟩)))
  · by_cases hvL : v ∈ L
    · rcases hL.fwd.link_mem hvL with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hmemG _ h1)
    · have hvn := hGn v hv
      exact Or.inl (hL.outN _ (by have := hL.size.2; omega) (fun ⟨a, b⟩ => hvL ((hL.mem v).mpr ⟨a, b⟩)))

/-- The decision structures after eliminating the active unassigned variable `x`. -/
theorem DecF.elimVar {s : Solver} {n : Nat} (hd : DecF s.flags s.asg n s.queue s.scores s.stable) {x : UInt32}
    (hx : x.toNat < n) (hact : actF s.flags x.toNat = true)
    (hfs : x.toNat < s.flags.size) :
    DecF (meF s x).flags { s.asg with unassigned := s.asg.unassigned - 1 } n (meF s x).queue (meF s x).scores
      (meF s x).stable := by
  obtain ⟨e1, e2, e3, -⟩ := meF_fields s x
  have hself := meF_self s x hfs
  have hne : ∀ v, v ≠ x.toNat → actF (meF s x).flags v = actF s.flags v := fun v hv => (meF_ne s x v hv).1
  have hN : ∀ v, v ≠ x.toNat → nvF (meF s x).flags { s.asg with unassigned := s.asg.unassigned - 1 } v =
      nvF s.flags s.asg v := fun v hv => by unfold nvF; rw [hne v hv]; rfl
  have hql : Queue.QVA (actF (meF s x).flags) n (asgF s.asg) s.stable (s.queue.dequeue x) :=
    Queue.QVA.dequeue hd.vq hx hact hself.1 hne
  rw [e1, e2, e3]
  have hq : Queue.QOK (goodV (meF s x).flags { s.asg with unassigned := s.asg.unassigned - 1 } n)
      (s.queue.dequeue x) := by
    refine qok_of_ql hql.ql (fun v hv ha => ⟨hv, ?_⟩) (fun v h => h.1)
    unfold nvF; rw [ha]; rfl
  obtain ⟨sz1, sz2⟩ := dequeue_sizes s.queue x
  split
  · rename_i hc
    obtain ⟨p1, p2, p3, -, p5⟩ := Heap.pop_spec s.scores hd.wf x hc
    refine ⟨hq, by rw [sz1, sz2]; exact hd.qsize, p1, by rw [p3]; exact hd.hsize, by rw [p2]; exact hd.hvars,
      fun v hv => ?_, fun hs v hv h1 h2 => ?_, hql, by rw [Queue.dequeue_stamps, sz1]; exact hd.ssize⟩
    · rw [p5] at hv; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hv
      obtain ⟨g1, g2⟩ := hd.sound v hv.1
      exact ⟨g1, by rw [hN v hv.2]; exact g2⟩
    · have hvx : v ≠ x.toNat := fun e => by subst e; rw [hself.1] at h1; simp at h1
      rw [p5, hd.complete hs v hv (by rw [← hne v hvx]; exact h1) h2]; simp [hvx]
  · rename_i hc
    refine ⟨hq, by rw [sz1, sz2]; exact hd.qsize, hd.wf, hd.hsize, hd.hvars, fun v hv => ?_, fun hs v hv h1 h2 => ?_,
      hql, by rw [Queue.dequeue_stamps, sz1]; exact hd.ssize⟩
    · have hvx : v ≠ x.toNat := fun e => by subst e; rw [← Heap.contains_eq] at hv; simp [hv] at hc
      obtain ⟨g1, g2⟩ := hd.sound v hv
      exact ⟨g1, by rw [hN v hvx]; exact g2⟩
    · have hvx : v ≠ x.toNat := fun e => by subst e; rw [hself.1] at h1; simp at h1
      exact hd.complete hs v hv (by rw [← hne v hvx]; exact h1) h2

end Act

section Imp

/-- The external variable of the internal variable `x`. -/
abbrev eOf (s : Solver) (x : UInt32) : Nat := (s.exportMap.get! x.toNat).toNat

theorem exportLiteral_LIT (s : Solver) (x : UInt32) (hx : x.toNat < 2 ^ 31) (h0 : 0 < eOf s x) :
    (s.exportLiteral (LIT x)).natAbs = eOf s x := by
  unfold exportLiteral eOf at *
  dsimp only
  rw [IDX_LIT' x hx, NEGATED_LIT']
  generalize s.exportMap.get! x.toNat = e at h0 ⊢
  have : (e == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e'; rw [e'] at h0; simp at h0
  rw [this]; simp

theorem bits_elim (B : ByteArray) (e : Nat) (he : e < B.size) (e' : Nat) :
    ((B.set! e (B.get! e ||| ImportBits.eliminated)).get! e' &&& ImportBits.imported) = (B.get! e' &&& ImportBits.imported) ∧
    (e' ≠ e → (B.set! e (B.get! e ||| ImportBits.eliminated)).get! e' = B.get! e') ∧
    (e' = e → ((B.set! e (B.get! e ||| ImportBits.eliminated)).get! e' &&& ImportBits.eliminated) ≠ 0) := by
  by_cases h : e' = e
  · subst h
    rw [ByteArray.get!_set!_self _ _ _ he]
    refine ⟨by simp only [ImportBits.eliminated, ImportBits.imported]; generalize B.get! e' = b; bv_k,
      fun h => absurd rfl h, fun _ => by simp only [ImportBits.eliminated]; generalize B.get! e' = b; bv_k⟩
  · rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm h)]
    exact ⟨rfl, fun _ => rfl, fun h' => absurd h' h⟩

/-- The import data after eliminating the active variable `x`. -/
theorem markElim_imp {Y : Solver} {x : UInt32} (hImp : ImportOK Y) (hU : UnitsOK Y)
    (hA : ActF Y.flags Y.asg Y.vars.toNat) (hx : x.toNat < Y.vars.toNat) (hx31 : x.toNat < 2 ^ 31)
    (hact : actF Y.flags x.toNat = true) :
    0 < eOf Y x ∧ Y.Imported (eOf Y x) ∧ Y.importLit.get! (eOf Y x) = LIT x ∧ eOf Y x < Y.importBits.size ∧
    eOf Y x < Y.importLit.size ∧
    (∀ e', (Y.markEliminatedVariable x).ImpBit e' ↔ Y.ImpBit e') ∧
    (∀ e', (Y.markEliminatedVariable x).Imported e' ↔ Y.Imported e' ∧ e' ≠ eOf Y x) ∧
    (∀ e', (Y.markEliminatedVariable x).ElimImp e' ↔ Y.ElimImp e' ∨ e' = eOf Y x) ∧
    (∀ e', e' ≠ eOf Y x → (Y.markEliminatedVariable x).importLit.get! e' = Y.importLit.get! e') ∧
    (Y.markEliminatedVariable x).importLit.get! (eOf Y x) = UInt32.ofNat Y.eliminated.size ∧
    (Y.markEliminatedVariable x).importLit.size = Y.importLit.size ∧
    (Y.markEliminatedVariable x).importBits.size = Y.importBits.size ∧
    (∀ e', e' ≠ eOf Y x → (Y.markEliminatedVariable x).importBits.get! e' = Y.importBits.get! e') ∧
    (Y.markEliminatedVariable x).eliminated = Y.eliminated.push 0 ∧
    (Y.markEliminatedVariable x).exportMap = Y.exportMap ∧ (Y.markEliminatedVariable x).vars = Y.vars ∧
    (Y.markEliminatedVariable x).extend = Y.extend ∧ (Y.markEliminatedVariable x).units = Y.units ∧
    (Y.markEliminatedVariable x).etrail = Y.etrail ∧ (Y.markEliminatedVariable x).extended = Y.extended := by
  obtain ⟨h0, hcase⟩ := hU.1 x.toNat hx
  have hnv : nvF Y.flags Y.asg x.toNat = false := by unfold nvF; rw [hact]; rfl
  have helim : elimF Y.flags x.toNat = false := hA.elim_of_nv hx hnv
  have hnE : ¬ Y.ElimImp (eOf Y x) := fun h => by
    have := (hU.2.2.2.2.2 x.toNat hx).mpr h; rw [helim] at this; simp at this
  obtain ⟨hI, hl⟩ : Y.Imported (eOf Y x) ∧ Y.importLit.get! (eOf Y x) = LIT x := by
    rcases hcase with h | h
    · exact absurd h hnE
    · refine ⟨h.1, ?_⟩; rw [h.2]; congr 1; exact UInt32.toNat_inj.mp (by simp)
  have hbsz : eOf Y x < Y.importBits.size := by
    apply Classical.byContradiction; intro hn
    have := hI.1; rw [ByteArray.get!_oob _ _ hn] at this; exact this rfl
  have hlsz : eOf Y x < Y.importLit.size := (hImp.1 _ hI).1
  have hab := exportLiteral_LIT Y x hx31 h0
  rw [markElim_eq, hab]
  obtain ⟨-, -, -, -, -, -, -, f8, f9, f10, f11, f12, f13⟩ := meF_fields Y x
  have hbit := bits_elim Y.importBits (eOf Y x) hbsz
  have hT := stD_meF Y x
  have het : (meF Y x).etrail = Y.etrail := by have := congrArg Solver.etrail hT; exact this
  have hed : (meF Y x).extended = Y.extended := by have := congrArg Solver.extended hT; exact this
  refine ⟨h0, hI, hl, hbsz, hlsz, fun e' => ?_, fun e' => ?_, fun e' => ?_, fun e' he' => ?_, ?_, by simp, by simp,
    fun e' he' => (hbit e').2.1 he', rfl, f8, by rw [(meF_same Y x).vars], f12, f11, het, hed⟩
  · unfold ImpBit; show ((Y.importBits.set! _ _).get! e' &&& _) ≠ 0 ↔ _; rw [(hbit e').1]
  · unfold Imported
    show ((Y.importBits.set! _ _).get! e' &&& _) ≠ 0 ∧ ((Y.importBits.set! _ _).get! e' &&& _) = 0 ↔ _
    rw [(hbit e').1]
    by_cases e : e' = eOf Y x
    · have := (hbit e').2.2 e
      constructor
      · intro ⟨_, h2⟩; exact absurd h2 this
      · intro ⟨_, h2⟩; exact absurd e h2
    · rw [(hbit e').2.1 e]; simp [e]
  · unfold ElimImp
    show ((Y.importBits.set! _ _).get! e' &&& _) ≠ 0 ∧ ((Y.importBits.set! _ _).get! e' &&& _) ≠ 0 ↔ _
    rw [(hbit e').1]
    by_cases e : e' = eOf Y x
    · have := (hbit e').2.2 e
      subst e
      refine ⟨fun _ => Or.inr rfl, fun _ => ⟨hI.1, this⟩⟩
    · rw [(hbit e').2.1 e]; simp [e]
  · show (Y.importLit.set! _ _).get! e' = _; rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm he')]
  · show (Y.importLit.set! _ _).get! _ = _; rw [U32Vec.get!_set!_self _ _ _ hlsz]

/-- At most `2^31` variables are eliminated: their external variables are distinct. -/
theorem ExtS.elim_size {s : Solver} (h : ExtS s) : s.eliminated.size ≤ 2 ^ 31 := by
  classical
  let f : Nat → Nat := fun i => if hi : i < s.eliminated.size then Classical.choose (h.surj i hi) else 0
  have hf : ∀ i, i < s.eliminated.size → s.ElimImp (f i) ∧ (s.importLit.get! (f i)).toNat = i := by
    intro i hi
    have e : f i = Classical.choose (h.surj i hi) := by simp only [f, dite_eq_left hi]
    rw [e]; exact Classical.choose_spec (h.surj i hi)
  have hnd : ((List.range s.eliminated.size).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp_of_mem
    intro i j hi hj hne e
    apply hne
    have := (hf i (List.mem_range.mp hi)).2; rw [e, (hf j (List.mem_range.mp hj)).2] at this; exact this.symm
  have hsub : (List.range s.eliminated.size).map f ⊆ List.range (2 ^ 31) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (h.bnd _ (hf i (List.mem_range.mp hi)).1)
  have := hnd.length_le_of_subset hsub
  simpa using this

theorem byteArray_get!_push (b : ByteArray) (v : UInt8) (j : Nat) :
    (b.push v).get! j = if j < b.size then b.get! j else if j = b.size then v else 0 := by
  cases b with
  | mk data =>
    show (data.push v)[j]! = if j < data.size then data[j]! else if j = data.size then v else 0
    by_cases h1 : j < data.size
    · rw [ite_eq_left h1, getElem!_pos _ j (by simp; omega), getElem!_pos data j h1, Array.getElem_push_lt]
    · rw [ite_eq_right h1]
      by_cases h2 : j = data.size
      · subst h2; rw [ite_eq_left rfl, getElem!_pos _ _ (by simp), Array.getElem_push_eq]
      · rw [ite_eq_right h2, getElem!_neg _ j (by simp; omega)]; rfl

theorem LIT_inj {x y : UInt32} (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) (h : LIT x = LIT y) : x = y := by
  rw [← IDX_LIT' x hx, ← IDX_LIT' y hy, h]

/-- The only imported external variable of the unassigned internal variable `x` is `eOf Y x`. -/
theorem imp_idx {Y : Solver} (hU : UnitsOK Y) (hc : Y.Core) (hv30 : Y.vars.toNat < 2 ^ 30) {x : UInt32}
    (hun : asgF Y.asg x.toNat = false) {e' : Nat} (hI : Y.Imported e') (hidx : IDX (Y.importLit.get! e') = x) :
    e' = eOf Y x := by
  rcases hU.2.2.1 e' hI with ⟨y, hy, hye, -⟩ | ⟨i, hi, hie⟩
  · rcases hU.1 y hy with ⟨-, h | ⟨-, hl⟩⟩
    · rw [hye] at h; exact absurd hI.2 h.2
    · rw [hye] at hl
      rw [hl] at hidx
      have hy31 : (UInt32.ofNat y).toNat < 2 ^ 31 := by
        rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega
      rw [IDX_LIT' _ hy31] at hidx
      have : y = x.toNat := by rw [← hidx]; rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
      unfold eOf; rw [← this, hye]
  · exfalso
    have hr := (hU.2.1 i hi).2.1
    unfold intLit at hr; dsimp only at hr; rw [hie] at hr
    split at hr
    · have := asgF_of_true hc hr; rw [IDX_NOT, hidx, hun] at this; simp at this
    · have := asgF_of_true hc hr; rw [hidx, hun] at this; simp at this

end Imp


section Inv
variable {Φ : (Nat → Bool) → Prop}

theorem sinv_unassigned {s : Solver} (h : SInv Φ s) (u : UInt32) :
    SInv Φ { s with asg := { s.asg with unassigned := u } } :=
  have hT : TPos { s with asg := { s.asg with unassigned := u } } :=
    TPos.of_eq (s := s) h.levelOK.tpos.size rfl (fun _ _ => rfl) (fun _ _ => rfl) h.levelOK.tpos
  { h with core := { h.core with }, levelOK := { h.levelOK with tpos := hT }, ws := { h.ws with } }

/-- The hypotheses on the eliminated variable. -/
structure ElimPre (Y : Solver) (x : UInt32) : Prop where
  lt : x.toNat < Y.vars.toNat
  act : actF Y.flags x.toNat = true
  un : asgF Y.asg x.toNat = false
  db : ∀ c, Y.InDB c → ∀ l ∈ c, (IDX l).toNat ≠ x.toNat

theorem markElim_exportOK {Y : Solver} {x : UInt32} (hImp : ImportOK Y) (hU : UnitsOK Y)
    (hA : ActF Y.flags Y.asg Y.vars.toNat) (hv30 : Y.vars.toNat < 2 ^ 30) (hP : ElimPre Y x) :
    ExportOK (Y.markEliminatedVariable x) := by
  have hx31 : x.toNat < 2 ^ 31 := by have := hP.lt; omega
  obtain ⟨M0, MI, ML, -, -, -, MImp, MEl, MLne, -, -, -, -, -, Mexp, Mvars, -⟩ :=
    markElim_imp hImp hU hA hP.lt hx31 hP.act
  intro v hv
  rw [Mvars] at hv; rw [Mexp]
  obtain ⟨h0, hc⟩ := hU.1 v hv
  refine ⟨h0, ?_⟩
  by_cases hvx : v = x.toNat
  · subst hvx; exact Or.inl ((MEl _).mpr (Or.inr rfl))
  · rcases hc with hc | ⟨hc1, hc2⟩
    · exact Or.inl ((MEl _).mpr (Or.inl hc))
    · have hne : (Y.exportMap.get! v).toNat ≠ eOf Y x := by
        intro e
        rw [e, ML] at hc2
        have hv31 : (UInt32.ofNat v).toNat < 2 ^ 31 := by
          rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega
        have := LIT_inj hx31 hv31 hc2
        apply hvx; rw [this, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
      exact Or.inr ⟨(MImp _).mpr ⟨hc1, hne⟩, by rw [MLne _ hne]; exact hc2⟩

theorem markElim_importOK {Y : Solver} {x : UInt32} (hImp : ImportOK Y) (hU : UnitsOK Y)
    (hA : ActF Y.flags Y.asg Y.vars.toNat) (hv30 : Y.vars.toNat < 2 ^ 30) (hP : ElimPre Y x) :
    ImportOK (Y.markEliminatedVariable x) := by
  have hx31 : x.toNat < 2 ^ 31 := by have := hP.lt; omega
  obtain ⟨M0, MI, ML, MBs, MLs, MImpB, MImp, MEl, MLne, MLe, MLsz, MBsz, MBne, Melim, Mexp, Mvars, Mext, Munits,
    Metr, Mextd⟩ := markElim_imp hImp hU hA hP.lt hx31 hP.act
  have hS := hImp.2.2.1
  have hsz := hS.elim_size
  have hpos : (UInt32.ofNat Y.eliminated.size).toNat = Y.eliminated.size :=
    UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hnE : ¬ Y.ElimImp (eOf Y x) := fun h => h.2 MI.2
  have hopt : (Y.markEliminatedVariable x).options = Y.options := by
    rw [markElim_eq]; exact (meF_same Y x).options
  refine ⟨fun e' he' => ?_, markElim_exportOK hImp hU hA hv30 hP, ⟨fun e' he' => ?_, fun y hy => ?_,
    fun y hy hb => ?_, fun e' he' => ?_, fun e1 e2 h1 h2 hq => ?_, fun i hi => ?_, fun e' he' => ?_,
    by rw [Mexp, Mvars]; exact hS.einj, by rw [MBsz, MLsz]; exact hS.bsize⟩, ?_,
    hImp.2.2.2.2.congr hopt⟩
  · obtain ⟨hI', hne⟩ := (MImp e').mp he'
    obtain ⟨a1, a2, a3⟩ := hImp.1 e' hI'
    exact ⟨by rw [MLsz]; exact a1, by rw [MLne e' hne, Mvars]; exact a2, by rw [MBne e' hne]; exact a3⟩
  · rw [MLsz]; exact hS.size e' ((MImpB e').mp he')
  · rw [Mext] at hy; obtain ⟨a, b⟩ := hS.lits y hy; exact ⟨a, (MImpB _).mpr b⟩
  · rw [Mext] at hy; exact (MEl _).mpr (Or.inl (hS.wit y hy hb))
  · rw [Melim, ByteArray.size_push]
    rcases (MEl e').mp he' with h | rfl
    · have hne : e' ≠ eOf Y x := fun e => hnE (e ▸ h)
      rw [MLne e' hne]; have := hS.pos e' h; omega
    · rw [MLe, hpos]; omega
  · rcases (MEl e1).mp h1 with h1 | rfl <;> rcases (MEl e2).mp h2 with h2 | rfl
    · have n1 : e1 ≠ eOf Y x := fun e => hnE (e ▸ h1)
      have n2 : e2 ≠ eOf Y x := fun e => hnE (e ▸ h2)
      rw [MLne e1 n1, MLne e2 n2] at hq; exact hS.inj e1 e2 h1 h2 hq
    · have n1 : e1 ≠ eOf Y x := fun e => hnE (e ▸ h1)
      rw [MLne e1 n1, MLe] at hq
      have := hS.pos e1 h1; rw [hq, hpos] at this; omega
    · have n2 : e2 ≠ eOf Y x := fun e => hnE (e ▸ h2)
      rw [MLne e2 n2, MLe] at hq
      have := hS.pos e2 h2; rw [← hq, hpos] at this; omega
    · rfl
  · rw [Melim, ByteArray.size_push] at hi
    by_cases hi' : i < Y.eliminated.size
    · obtain ⟨e', he', hq⟩ := hS.surj i hi'
      have hne : e' ≠ eOf Y x := fun e => hnE (e ▸ he')
      exact ⟨e', (MEl e').mpr (Or.inl he'), by rw [MLne e' hne]; exact hq⟩
    · have : i = Y.eliminated.size := by omega
      exact ⟨eOf Y x, (MEl _).mpr (Or.inr rfl), by rw [MLe, hpos, this]⟩
  · rcases (MEl e').mp he' with h | rfl
    · exact hS.bnd e' h
    · exact hU.2.2.2.1 _ MI
  · refine ⟨by rw [Mextd]; exact hImp.2.2.2.1.1, by rw [Metr]; exact hImp.2.2.2.1.2.1, fun i => ?_⟩
    rw [Melim, byteArray_get!_push]
    split
    · exact hImp.2.2.2.1.2.2 i
    · split <;> rfl

theorem markElim_unitsOK {Y : Solver} {x : UInt32} (hImp : ImportOK Y) (hU : UnitsOK Y)
    (hA : ActF Y.flags Y.asg Y.vars.toNat) (hc : Y.Core) (hv30 : Y.vars.toNat < 2 ^ 30) (hP : ElimPre Y x) :
    UnitsOK (Y.markEliminatedVariable x) := by
  have hx31 : x.toNat < 2 ^ 31 := by have := hP.lt; omega
  have hfs : x.toNat < Y.flags.size := by have := hA.fsize; have := hP.lt; omega
  obtain ⟨M0, MI, ML, MBs, MLs, MImpB, MImp, MEl, MLne, MLe, MLsz, MBsz, MBne, Melim, Mexp, Mvars, Mext, Munits,
    Metr, Mextd⟩ := markElim_imp hImp hU hA hP.lt hx31 hP.act
  have hE := markElim_eq Y x
  have hfl : (Y.markEliminatedVariable x).flags = (meF Y x).flags := by rw [hE]
  have has : (Y.markEliminatedVariable x).asg = { Y.asg with unassigned := Y.asg.unassigned - 1 } := by rw [hE]
  have hRT : ∀ l, (Y.markEliminatedVariable x).RootTrue l ↔ Y.RootTrue l := fun l => by
    unfold RootTrue IsTrue lvl; rw [has]
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := hU
  refine ⟨markElim_exportOK hImp ⟨u0, u1, u2, u3, u4, u5⟩ hA hv30 hP, fun i hi => ?_, fun e' he' => ?_,
    fun e' he' => u3 e' ((MImp e').mp he').1, by rw [Mexp, Mvars]; exact u4, fun v hv => ?_⟩
  · rw [Munits] at hi ⊢
    obtain ⟨k1, k2⟩ := u1 i hi
    have hne : (u32ToInt (Y.units.get! i)).natAbs ≠ eOf Y x := by
      intro e
      unfold intLit at k2; dsimp only at k2; rw [e, ML] at k2
      split at k2
      · have := asgF_of_true hc k2.1; rw [IDX_NOT, IDX_LIT' x hx31, hP.un] at this; simp at this
      · have := asgF_of_true hc k2.1; rw [IDX_LIT' x hx31, hP.un] at this; simp at this
    refine ⟨(MImp _).mpr ⟨k1, hne⟩, (hRT _).mpr ?_⟩
    have : (Y.markEliminatedVariable x).intLit (u32ToInt (Y.units.get! i)) = Y.intLit (u32ToInt (Y.units.get! i)) := by
      unfold intLit; dsimp only; rw [MLne _ hne]
    rw [this]; exact k2
  · rcases u2 e' ((MImp e').mp he').1 with ⟨y, hy, hye, hfx⟩ | ⟨i, hi, hie⟩
    · refine Or.inl ⟨y, by rw [Mvars]; exact hy, by rw [Mexp]; exact hye, ?_⟩
      rw [hfl]
      by_cases hyx : y = x.toNat
      · subst hyx; rw [(meF_self Y x hfs).2.1]; exact hfx
      · rw [(meF_ne Y x y hyx).2.1]; exact hfx
    · exact Or.inr ⟨i, by rw [Munits]; exact hi, by rw [Munits]; exact hie⟩
  · rw [Mvars] at hv
    rw [hfl, Mexp, MEl]
    by_cases hvx : v = x.toNat
    · subst hvx; rw [(meF_self Y x hfs).2.2]; simp
    · rw [(meF_ne Y x v hvx).2.2, u5 v hv]
      have hne : (Y.exportMap.get! v).toNat ≠ eOf Y x := by
        intro e
        rcases u0 v hv with ⟨-, h | ⟨-, hl⟩⟩
        · rw [e] at h; exact h.2 MI.2
        · rw [e, ML] at hl
          have hv31 : (UInt32.ofNat v).toNat < 2 ^ 31 := by
            rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega
          have := LIT_inj hx31 hv31 hl
          apply hvx; rw [this, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
      simp [hne]

theorem markElim_extAct {Y : Solver} {x : UInt32} (hImp : ImportOK Y) (hU : UnitsOK Y)
    (hA : ActF Y.flags Y.asg Y.vars.toNat) (hc : Y.Core) (hv30 : Y.vars.toNat < 2 ^ 30) (hP : ElimPre Y x)
    (hX : ExtAct Y) : ExtAct (Y.markEliminatedVariable x) := by
  have hx31 : x.toNat < 2 ^ 31 := by have := hP.lt; omega
  obtain ⟨M0, MI, ML, MBs, MLs, MImpB, MImp, MEl, MLne, MLe, MLsz, MBsz, MBne, Melim, Mexp, Mvars, Mext, Munits,
    Metr, Mextd⟩ := markElim_imp hImp hU hA hP.lt hx31 hP.act
  have hE := markElim_eq Y x
  have hfl : (Y.markEliminatedVariable x).flags = (meF Y x).flags := by rw [hE]
  have has : (Y.markEliminatedVariable x).asg = { Y.asg with unassigned := Y.asg.unassigned - 1 } := by rw [hE]
  intro y hy hI hlt
  rw [Mext] at hy
  obtain ⟨hI', hne⟩ := (MImp _).mp hI
  rw [MLne _ hne] at hlt ⊢
  rw [Mvars] at hlt
  have hold := hX y hy hI' hlt
  have hidx : (IDX (Y.importLit.get! y.lit.natAbs)).toNat ≠ x.toNat := by
    intro e
    exact hne (imp_idx hU hc hv30 hP.un hI' (UInt32.toNat_inj.mp e))
  unfold nvF at hold ⊢
  rw [hfl, has, (meF_ne Y x _ hidx).1]; exact hold

/-- `kissat_mark_eliminated_variable` on an active unassigned variable occurring in no clause keeps
  the search invariants. -/
theorem markElim_searchInv {Y : Solver} (hY : SearchInv Φ Y) {x : UInt32} (hP : ElimPre Y x) :
    SearchInv Φ (Y.markEliminatedVariable x) := by
  have hv30 : Y.vars.toNat < 2 ^ 30 := hY.inv.ws.varsBound
  have hA := hY.act.core
  have hfs : x.toNat < Y.flags.size := by have := hA.fsize; have := hP.lt; omega
  have hE := markElim_eq Y x
  have m := meF_same Y x
  have hT := stD_meF Y x
  have g : ∀ {α : Type} (f : Solver → α), (∀ y, f (stD y) = f y) → f (meF Y x) = f Y := by
    intro α f hf; rw [← hf (meF Y x), ← hf Y, hT]
  have hSame : Same (Y.markEliminatedVariable x) { Y with asg := { Y.asg with unassigned := Y.asg.unassigned - 1 } } :=
    ⟨by rw [hE], by rw [hE]; exact m.arena, by rw [hE]; exact m.watches, by rw [hE]; exact m.delayed,
      by rw [hE]; exact m.vars, by rw [hE]; exact m.level, by rw [hE]; exact m.frameTrail, by rw [hE]; exact m.propagate,
      by rw [hE]; exact m.options, by rw [hE]; exact m.frameDecision, by rw [hE]; exact m.frameUsed,
      by rw [hE]; exact m.levels, by rw [hE]; exact m.shrinkable, by rw [hE]; exact m.analyzed⟩
  have hSZ := sinv_unassigned hY.inv (Y.asg.unassigned - 1)
  have hfl : (Y.markEliminatedVariable x).flags = (meF Y x).flags := by rw [hE]
  have has : (Y.markEliminatedVariable x).asg = { Y.asg with unassigned := Y.asg.unassigned - 1 } := by rw [hE]
  have hvars : (Y.markEliminatedVariable x).vars = Y.vars := hSame.vars
  have hnv : ∀ v, v ≠ x.toNat → nvF (Y.markEliminatedVariable x).flags (Y.markEliminatedVariable x).asg v =
      nvF Y.flags Y.asg v := fun v hv => by unfold nvF; rw [hfl, has, (meF_ne Y x v hv).1]; rfl
  obtain ⟨q1, q2, q3, -⟩ := meF_fields Y x
  refine ⟨hSame.sinv hSZ, fun c hc => ?_, fun i b hb => ?_, ?_, fun h => ?_, ?_, markElim_importOK hY.imp hY.act.units hA hv30 hP,
    ?_, ?_, ⟨?_, fun c hc l hl hlt => ?_, ?_, markElim_unitsOK hY.imp hY.act.units hA hY.inv.core hv30 hP,
      markElim_extAct hY.imp hY.act.units hA hY.inv.core hv30 hP hY.act.ext⟩,
    hY.x.congr (s := Y) hSame.arena hSame.watches (by rw [hE]; exact g LKey (fun _ => rfl)),
    by rw [hSame.levels]; exact hY.levelsEmpty, by rw [hSame.shrinkable]; exact hY.shrinkEmpty, by rw [hSame.analyzed]; exact hY.anaEmpty,
    hY.cap.mono (markElim_sz Y x) hvars⟩
  · unfold InvS; rw [hSame.invSAt, hSame.propagate]; exact hY.invS c ((hSame.inDB c).mp hc)
  · unfold abit abits; rw [has]; exact hY.clean i b hb
  · rw [hE]; rw [g (·.clause) (fun _ => rfl)]; exact hY.clauseEmpty
  · rw [hE] at h; rw [g (·.inconsistent) (fun _ => rfl)] at h; exact hY.incons h
  · rw [hE]; rw [g (·.watching) (fun _ => rfl)]; exact hY.watching
  · have hm : (Y.markEliminatedVariable x).marks = Y.marks := by rw [hE]; exact g (·.marks) (fun _ => rfl)
    exact hY.marks.congr hm hvars
  · have hll : (Y.markEliminatedVariable x).lastLearned = Y.lastLearned := by
      rw [hE]; exact g (·.lastLearned) (fun _ => rfl)
    exact hY.ll.congr hll (by unfold refsL; rw [hSame.arena])
  · rw [hfl, has, hvars]
    exact hA.elimVar hP.lt hP.act hP.un (fun v hv => meF_ne Y x v hv) (meF_self Y x hfs) (meF_size Y x)
  · have hc' : Y.InDB c := (hSame.inDB c).mp hc
    rw [hvars] at hlt
    rw [hnv _ (hP.db c hc' l hl)]; exact hY.act.db c hc' l hl hlt
  · have hq : (Y.markEliminatedVariable x).queue = (meF Y x).queue := by rw [hE]
    have hh : (Y.markEliminatedVariable x).scores = (meF Y x).scores := by rw [hE]
    have hst : (Y.markEliminatedVariable x).stable = (meF Y x).stable := by rw [hE]
    rw [hfl, has, hvars, hq, hh, hst]
    exact DecF.elimVar hY.act.dec hP.lt hP.act hfs

theorem exportLiteral_natAbs (s : Solver) (l : Lit) (h0 : 0 < (s.exportMap.get! (IDX l).toNat).toNat) :
    (s.exportLiteral l).natAbs = (s.exportMap.get! (IDX l).toNat).toNat := by
  unfold exportLiteral
  dsimp only
  generalize s.exportMap.get! (IDX l).toNat = e at h0 ⊢
  have : (e == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e'; rw [e'] at h0; simp at h0
  rw [this]; simp only [Bool.false_eq_true, ite_false]
  split
  · simp
  · rfl

theorem exportLiteral_ne (s : Solver) (l : Lit) (h0 : 0 < (s.exportMap.get! (IDX l).toNat).toNat) :
    s.exportLiteral l ≠ 0 := by
  intro h; have := exportLiteral_natAbs s l h0; rw [h] at this; simp at this; omega

/-- Pushing an external literal on the extension stack keeps the search invariants. -/
theorem searchInv_push {s : Solver} (hs : SearchInv Φ s) {b : Bool} {l : Lit} (hl : s.ValidLit l)
    (hb : b = true → s.ElimImp (s.exportMap.get! (IDX l).toNat).toNat)
    (hn : s.Imported (s.exportMap.get! (IDX l).toNat).toNat → nvF s.flags s.asg (IDX l).toNat = false) :
    SearchInv Φ { s with extend := s.extend.push ⟨b, s.exportLiteral l⟩ } := by
  have hE := hs.imp.2.1 _ hl
  obtain ⟨h0, hcase⟩ := hE
  have hab := exportLiteral_natAbs s l h0
  have hS := hs.imp.2.2.1
  have hsame : Same { s with extend := s.extend.push ⟨b, s.exportLiteral l⟩ } s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmem : ∀ y ∈ (s.extend.push ⟨b, s.exportLiteral l⟩).toList, y ∈ s.extend.toList ∨ y = ⟨b, s.exportLiteral l⟩ := by
    intro y hy; simpa using hy
  have himpb : s.ImpBit (s.exportMap.get! (IDX l).toNat).toNat := by
    rcases hcase with h | h
    · exact h.1
    · exact h.1.1
  refine ⟨hsame.sinv hs.inv, fun c hc => hs.invS c hc, hs.clean, hs.clauseEmpty, hs.incons, hs.watching,
    ⟨hs.imp.1, hs.imp.2.1, ⟨hS.1, fun y hy => ?_, fun y hy hy' => ?_, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
      hS.2.2.2.2.2.2⟩, hs.imp.2.2.2.1, hs.imp.2.2.2.2⟩, hs.marks, hs.ll,
    ⟨hs.act.core, hs.act.db, hs.act.dec, hs.act.units, fun y hy hI hlt => ?_⟩, hs.x.congr (s := s) rfl rfl rfl, hs.levelsEmpty, hs.shrinkEmpty, hs.anaEmpty, hs.cap⟩
  · rcases hmem y hy with h | rfl
    · exact hS.2.1 y h
    · exact ⟨exportLiteral_ne s l h0, by show s.ImpBit (s.exportLiteral l).natAbs; rw [hab]; exact himpb⟩
  · rcases hmem y hy with h | rfl
    · exact hS.2.2.1 y h hy'
    · show s.ElimImp (s.exportLiteral l).natAbs; rw [hab]; exact hb hy'
  · rcases hmem y hy with h | rfl
    · exact hs.act.ext y h hI hlt
    · have hI' : s.Imported (s.exportLiteral l).natAbs := hI
      rw [hab] at hI'
      rcases hcase with h | ⟨-, hl'⟩
      · exact absurd hI'.2 h.2
      · show nvF s.flags s.asg (IDX (s.importLit.get! (s.exportLiteral l).natAbs)).toNat = false
        rw [hab, hl']
        have hv31 : (IDX l).toNat < 2 ^ 31 := by have := hs.inv.ws.varsBound; unfold ValidLit at hl; omega
        have : IDX (LIT (UInt32.ofNat (IDX l).toNat)) = IDX l := by
          rw [IDX_LIT' _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]; simp
        rw [this]; exact hn hI'

end Inv

end Solver
end LeanKissat
