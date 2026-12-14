import LeanKissat.Proofs.Import

/-!
# Importing one literal (`kissat_import_literal`)

An imported external variable keeps its internal literal. With `tumble ≠ 0` a new external
variable gets the next internal index `vars`; the arrays are already large enough
(`kissat_reserve` enlarged them to the declared number of variables), so only `vars`, the
import/export maps and the statistics change.
-/

namespace LeanKissat
namespace Solver

theorem growU32_of_le (a : U32Vec) (n : Nat) (v : UInt32) (h : n ≤ a.size) : growU32 a n v = a := by
  unfold growU32; rw [ite_eq_right (by omega)]

theorem growBytes_of_le (b : ByteArray) (n : Nat) (h : n ≤ b.size) : growBytes b n = b := by
  unfold growBytes; rw [ite_eq_right (by omega)]

/-- Importing an already imported external variable changes nothing. -/
theorem importLiteralAux_old (s : Solver) (elit : Int) (hok : ImportOKS s) (hi : s.Imported elit.natAbs) :
    s.importLiteralAux elit false =
      ((if elit < 0 then NOT (s.importLit.get! elit.natAbs) else s.importLit.get! elit.natAbs), s) := by
  obtain ⟨hsz, _, _, hel⟩ := hok.1 _ hi
  unfold importLiteralAux
  dsimp only
  have hA : s.adjustImports elit.natAbs = s := by unfold adjustImports; rw [ite_eq_left hsz]
  rw [hA]
  have c1 : (s.importBitsAt elit.natAbs &&& ImportBits.eliminated != 0) = false := by
    unfold importBitsAt; simp [hel]
  have c2 : (s.importBitsAt elit.natAbs &&& ImportBits.imported == 0) = false := by
    have : (s.importBits.get! elit.natAbs &&& ImportBits.imported) ≠ 0 := hi.1
    unfold importBitsAt; simpa using this
  simp only [c1, c2, Bool.false_eq_true, ite_false]

theorem importLiteral_old (s : Solver) (elit : Int) (hok : ImportOKS s) (hi : s.Imported elit.natAbs) :
    s.importLiteral elit =
      ((if elit < 0 then NOT (s.importLit.get! elit.natAbs) else s.importLit.get! elit.natAbs), s) := by
  obtain ⟨hsz, _⟩ := hok.1 _ hi
  unfold importLiteral
  split
  · exact importLiteralAux_old s elit hok hi
  · dsimp only
    rw [ite_eq_left hsz]
    exact importLiteralAux_old s elit hok hi

/-- Importing a new external variable (`tumble ≠ 0`, no enlargement needed). -/
theorem importLiteralAux_new (s : Solver) (elit : Int) (hsz : s.importBits.size = s.importLit.size)
    (hz : s.importBits.get! elit.natAbs = 0) (hcap : s.vars.toNat + 1 ≤ s.size.toNat) (hsm : s.vars.toNat + 1 < 2 ^ 32) :
    ∃ ST, s.importLiteralAux elit false =
      (if elit < 0 then NOT (2 * s.vars) else 2 * s.vars,
       { s with vars := s.vars + 1,
                importLit := (growU32 s.importLit (elit.natAbs + 1)).set! elit.natAbs (2 * s.vars),
                importBits := (growBytes s.importBits (elit.natAbs + 1)).set! elit.natAbs ImportBits.imported,
                stats := ST,
                exportMap := (growU32 s.exportMap (s.vars.toNat + 1)).set! s.vars.toNat (UInt32.ofNat elit.natAbs) }) := by
  generalize he : elit.natAbs = e at hz
  unfold importLiteralAux
  simp only [he]
  have hA : s.adjustImports e = { s with importLit := growU32 s.importLit (e + 1), importBits := growBytes s.importBits (e + 1) } := by
    unfold adjustImports
    split
    · rename_i h
      rw [growU32_of_le _ _ _ (by omega), growBytes_of_le _ _ (by omega)]
    · rfl
  rw [hA]
  have hb0 : (growBytes s.importBits (e + 1)).get! e = 0 := by
    rw [growBytes_get]; split
    · exact hz
    · rfl
  generalize hs1 : ({ s with importLit := growU32 s.importLit (e + 1), importBits := growBytes s.importBits (e + 1) } : Solver) = s1
  have e1 : s1.importBitsAt e = 0 := by rw [← hs1]; exact hb0
  have s1v : s1.vars = s.vars := by rw [← hs1]
  have s1s : s1.size = s.size := by rw [← hs1]
  simp only [e1, UInt8.zero_and, bne_self_eq_false, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  unfold adjustExports
  dsimp only
  have hlt : s1.vars < s1.vars + 1 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, s1v]; simp; omega
  have hle : (s1.vars + 1).toNat ≤ s1.size.toNat := by
    rw [UInt32.toNat_add, s1s, s1v]; simp; omega
  rw [enlargeVariables_noinc s1 hlt hle]
  have hil : ((growU32 s.importLit (e + 1)).set! e (2 * s.vars)).get! e = 2 * s.vars := by
    rw [U32Vec.get!_set!]; simp [growU32_size]; omega
  subst hs1
  simp only [Bool.false_eq_true, ite_false, hil]
  have hbits : ((0 : UInt8) ||| ImportBits.imported) = ImportBits.imported := by
    simp [ImportBits.imported]
  simp only [hbits]
  exact ⟨_, rfl⟩

/-! ### One more variable -/

/-- The state after importing a new variable. -/
def newVar (s : Solver) (IL : U32Vec) (IB : ByteArray) (ST : Counters) (EM : U32Vec) : Solver :=
  { s with vars := s.vars + 1, importLit := IL, importBits := IB, stats := ST, exportMap := EM }

theorem newVar_vars (s : Solver) (IL : U32Vec) (IB : ByteArray) (ST : Counters) (EM : U32Vec)
    (hsm : s.vars.toNat + 1 < 2 ^ 32) : (newVar s IL IB ST EM).vars.toNat = s.vars.toNat + 1 := by
  show (s.vars + 1).toNat = _
  rw [UInt32.toNat_add]; simp; omega

/-- Capacity for one more variable. -/
structure Room (s : Solver) : Prop where
  small : s.vars.toNat + 1 < 2 ^ 30
  values : 2 * (s.vars.toNat + 1) ≤ s.asg.values.size
  aLevel : s.vars.toNat + 1 ≤ s.asg.aLevel.size
  aReason : s.vars.toNat + 1 ≤ s.asg.aReason.size
  aBits : s.vars.toNat + 1 ≤ s.asg.aBits.size
  watches : 2 * (s.vars.toNat + 1) ≤ s.watches.size
  qprev : s.vars.toNat + 1 ≤ s.queue.prev.size
  qnext : s.vars.toNat + 1 ≤ s.queue.next.size
  hpos : s.vars.toNat + 1 ≤ s.scores.pos.size
  flags : s.vars.toNat + 1 ≤ s.flags.size

theorem sinv_newVar {Φ : (Nat → Bool) → Prop} {s : Solver} (IL : U32Vec) (IB : ByteArray) (ST : Counters)
    (EM : U32Vec) (hs : SInv Φ s) (hr : Room s) : SInv Φ (newVar s IL IB ST EM) := by
  have hv := newVar_vars s IL IB ST EM (by have := hr.small; omega)
  have mono : ∀ x : Lit, s.ValidLit x → (newVar s IL IB ST EM).ValidLit x := by
    intro x hx; unfold ValidLit at *; rw [hv]; omega
  refine ⟨⟨hs.core.1, hs.core.2, hs.core.3, hs.core.4, ⟨by rw [hv]; exact hr.values, by rw [hv]; exact hr.aLevel⟩,
    hs.core.6⟩,
   ⟨hs.levelOK.1, hs.levelOK.2, hs.levelOK.3, hs.levelOK.4, hs.levelOK.5, hs.levelOK.6, hs.levelOK.7,
    hs.levelOK.8, hs.levelOK.9, hs.levelOK.10, hs.levelOK.11, hs.levelOK.12, hs.levelOK.13,
    TPos.congr (s := s) rfl hs.levelOK.14⟩,
   ⟨hs.ws.1, hs.ws.2, fun r hr' => ?_, fun a b hab => ?_, hs.ws.5, by rw [hv]; exact hr.watches,
    by rw [hv]; exact hr.small, hs.ws.binCnt, fun l hl => hs.ws.high l (by rw [hv] at hl; omega)⟩,
    hs.layout, hs.reasons, hs.roots, ?_, hs.db, hs.binImp⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hs.ws.live r hr'
    exact ⟨l1, l2, l3, l4, l5, l6, fun x hx => mono x (l7 x hx)⟩
  · obtain ⟨b1, b2, b3, b4⟩ := hs.ws.bin a b hab
    exact ⟨b1, mono a b2, mono b b3, b4⟩
  · obtain ⟨r1, r2, r3, r4, r5⟩ := hs.rsizes
    refine ⟨by rw [hv]; exact hr.aReason, by rw [hv]; exact hr.aBits, fun j hj => r3 j (by rw [hv] at hj; omega),
      r4, r5⟩

theorem actInv_newVar {Φ : (Nat → Bool) → Prop} {s : Solver} (IL : U32Vec) (IB : ByteArray) (ST : Counters)
    (EM : U32Vec) (hs : SInv Φ s) (hr : Room s) (ha : ActInv s) (hU : UnitsOK (newVar s IL IB ST EM))
    (hX : ExtAct (newVar s IL IB ST EM)) : ActInv (newVar s IL IB ST EM) := by
  have hv := newVar_vars s IL IB ST EM (by have := hr.small; omega)
  have hA0 : asgF s.asg s.vars.toNat = false := by
    unfold asgF; rw [hs.rsizes.2.2.1 _ (Nat.le_refl _)]; rfl
  have hF0 : actF s.flags s.vars.toNat = false := by
    cases e : actF s.flags s.vars.toNat
    · rfl
    · have := ha.core.bound _ e; omega
  have hN0 : nvF s.flags s.asg s.vars.toNat = true := by unfold nvF; rw [hA0, hF0]; rfl
  have hc := ha.core.count
  have cA : cntAF s.asg (s.vars.toNat + 1) = cntAF s.asg s.vars.toNat := by
    unfold cntAF; rw [List.range_succ, List.countP_append]; simp [hA0]
  have cN : cntNF s.flags s.asg (s.vars.toNat + 1) = cntNF s.flags s.asg s.vars.toNat + 1 := by
    unfold cntNF; rw [List.range_succ, List.countP_append]; simp [hN0]
  have hgood : ∀ x : UInt32, goodV s.flags s.asg (s.vars.toNat + 1) x ↔ goodV s.flags s.asg s.vars.toNat x := by
    intro x; unfold goodV
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_cases e : x.toNat = s.vars.toNat
      · rw [e, hN0] at h2; exact absurd h2 (by decide)
      · omega
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  have hd := ha.dec
  refine ⟨⟨?_, fun v hv' h1 h2 => ?_, fun v h1 => ?_, fun v hv' => ?_, fun v hv' => ?_,
    by show (newVar s IL IB ST EM).vars.toNat ≤ s.flags.size; rw [hv]; exact hr.flags,
    fun v hv' => ha.core.hi v (by rw [hv] at hv'; omega), ha.core.fna⟩, fun c hc' x hx hxv => ?_, ?_, hU, hX⟩
  · show s.asg.unassigned.toNat + cntAF s.asg (newVar s IL IB ST EM).vars.toNat +
      cntNF s.flags s.asg (newVar s IL IB ST EM).vars.toNat = (newVar s IL IB ST EM).vars.toNat
    rw [hv, cA, cN]; omega
  · rw [hv] at hv'
    by_cases e : v = s.vars.toNat
    · subst e; have : asgF s.asg s.vars.toNat = true := h1
      rw [hA0] at this; exact absurd this (by decide)
    · exact ha.core.shape v (by omega) h1 h2
  · rw [hv]; have := ha.core.bound v h1; omega
  · show fixF s.flags v = true ↔ asgF s.asg v = true ∧ s.asg.aLevel.get! v = 0
    rw [hv] at hv'
    by_cases e : v = s.vars.toNat
    · subst e; rw [(ha.core.hi _ (Nat.le_refl _)).1, hA0]; simp
    · exact ha.core.fixd v (by omega)
  · show elimF s.flags v = true → actF s.flags v = false ∧ fixF s.flags v = false ∧ asgF s.asg v = false
    intro he
    rw [hv] at hv'
    by_cases e : v = s.vars.toNat
    · subst e; rw [(ha.core.hi _ (Nat.le_refl _)).2] at he; exact absurd he (by simp)
    · exact ha.core.elim v (by omega) he
  · have hxv' := db_valid hs hc' hx
    exact ha.db c hc' x hx hxv'
  · show DecF s.flags s.asg (newVar s IL IB ST EM).vars.toNat s.queue s.scores s.stable
    rw [hv]
    refine ⟨hd.queue.congr hgood, ⟨hr.qprev, hr.qnext⟩, hd.wf, hr.hpos, by have := hd.hvars; omega,
      fun v hv' => ?_, fun hst v hv' h1 h2 => ?_, hd.vq.succ hF0 ⟨hr.qprev, hr.qnext⟩, hd.ssize⟩
    · obtain ⟨a, b⟩ := hd.sound v hv'; exact ⟨by omega, b⟩
    · exact hd.complete hst v (by have := ha.core.bound v h1; omega) h1 h2

/-- The import maps after importing the new external variable `e`. -/
def newIL (s : Solver) (e : Nat) : U32Vec := (growU32 s.importLit (e + 1)).set! e (2 * s.vars)
def newIB (s : Solver) (e : Nat) : ByteArray := (growBytes s.importBits (e + 1)).set! e ImportBits.imported

theorem newIB_get (s : Solver) (e j : Nat) :
    (newIB s e).get! j = if j = e then ImportBits.imported else if j < s.importBits.size then s.importBits.get! j else 0 := by
  unfold newIB
  rw [ByteArray.get!_set!]
  by_cases h : j = e
  · subst h; rw [ite_eq_left ⟨rfl, by rw [growBytes_size]; omega⟩]; simp
  · rw [ite_eq_right (fun h' => h h'.1.symm), ite_eq_right h, growBytes_get]

theorem newIL_get (s : Solver) (e j : Nat) (hj : j ≠ e) (hl : j < s.importLit.size) :
    (newIL s e).get! j = s.importLit.get! j := by
  unfold newIL
  rw [U32Vec.get!_set!, ite_eq_right (fun h' => hj h'.1.symm), growU32_get, ite_eq_left hl]

theorem newIL_get_self (s : Solver) (e : Nat) : (newIL s e).get! e = 2 * s.vars := by
  unfold newIL; rw [U32Vec.get!_set!]; simp [growU32_size]; omega

theorem newVar_imported (s : Solver) (e : Nat) (ST : Counters) (EM : U32Vec) (j : Nat) :
    (newVar s (newIL s e) (newIB s e) ST EM).Imported j ↔ j = e ∨ s.Imported j := by
  unfold Imported
  show (((newIB s e).get! j &&& ImportBits.imported) ≠ 0 ∧ ((newIB s e).get! j &&& ImportBits.eliminated) = 0) ↔ _
  rw [newIB_get]
  by_cases h : j = e
  · simp [h, ImportBits.imported, ImportBits.eliminated]
  · rw [ite_eq_right h]
    split
    · simp [h]
    · rename_i hj
      have : s.importBits.get! j = 0 := ByteArray.get!_oob _ _ hj
      simp [h, this]

theorem two_mul_LIT (v : UInt32) : 2 * v = LIT v := by unfold LIT; rw [UInt32.mul_comm, BitTac.u32_mul_two]

theorem importOKS_newVar {s : Solver} (e : Nat) (ST : Counters) (EM : U32Vec) (hok : ImportOKS s)
    (hsz : s.importBits.size = s.importLit.size) (hni : ¬ s.Imported e) (hsm : s.vars.toNat + 1 < 2 ^ 31) :
    ImportOKS (newVar s (newIL s e) (newIB s e) ST EM) := by
  have hv := newVar_vars s (newIL s e) (newIB s e) ST EM (by omega)
  have hiv : (IDX (2 * s.vars)).toNat = s.vars.toNat := by rw [two_mul_LIT]; exact IDX_LIT_toNat _ (by omega)
  have hILsz : e < (newIL s e).size := by unfold newIL; simp [growU32_size]; omega
  refine ⟨fun j hj => ?_, fun j j' hj hj' heq => ?_⟩
  · rcases (newVar_imported s e ST EM j).mp hj with rfl | hj
    · refine ⟨hILsz, ?_, ?_, ?_⟩
      · show (IDX ((newIL s j).get! j)).toNat < (s.vars + 1).toNat
        rw [newIL_get_self, hiv, UInt32.toNat_add]; simp; omega
      · show (newIL s j).get! j = LIT (IDX ((newIL s j).get! j))
        rw [newIL_get_self, two_mul_LIT, IDX_LIT' _ (by omega)]
      · show ((newIB s j).get! j &&& ImportBits.eliminated) = 0
        rw [newIB_get]; simp [ImportBits.imported, ImportBits.eliminated]
    · obtain ⟨g1, g2, g3, g4⟩ := hok.1 j hj
      have hne : j ≠ e := fun h => hni (h ▸ hj)
      refine ⟨by show j < (newIL s e).size; unfold newIL; simp [growU32_size]; omega, ?_, ?_, ?_⟩
      · show (IDX ((newIL s e).get! j)).toNat < (s.vars + 1).toNat
        rw [newIL_get s e j hne g1, UInt32.toNat_add]; simp; omega
      · show (newIL s e).get! j = LIT (IDX ((newIL s e).get! j))
        rw [newIL_get s e j hne g1]; exact g3
      show ((newIB s e).get! j &&& ImportBits.eliminated) = 0
      rw [newIB_get, ite_eq_right hne, ite_eq_left (by omega)]; exact g4
  · have hgetI : ∀ k, (newVar s (newIL s e) (newIB s e) ST EM).Imported k →
        (newVar s (newIL s e) (newIB s e) ST EM).importLit.get! k =
          if k = e then 2 * s.vars else s.importLit.get! k := by
      intro k hk
      show (newIL s e).get! k = _
      by_cases hke : k = e
      · subst hke; rw [newIL_get_self]; simp
      · rw [ite_eq_right hke]
        rcases (newVar_imported s e ST EM k).mp hk with h | h
        · exact absurd h hke
        · exact newIL_get s e k hke (hok.1 k h).1
    rw [hgetI j hj, hgetI j' hj'] at heq
    have hidx : ∀ k, s.Imported k → (IDX (s.importLit.get! k)).toNat < s.vars.toNat := fun k hk => (hok.1 k hk).2.1
    by_cases h1 : j = e
    · by_cases h2 : j' = e
      · rw [h1, h2]
      · rw [ite_eq_left h1, ite_eq_right h2] at heq
        rcases (newVar_imported s e ST EM j').mp hj' with h | h
        · exact absurd h h2
        · have := hidx j' h; rw [← heq, hiv] at this; omega
    · rw [ite_eq_right h1] at heq
      rcases (newVar_imported s e ST EM j).mp hj with h | h
      · exact absurd h h1
      · by_cases h2 : j' = e
        · rw [ite_eq_left h2] at heq
          have := hidx j h; rw [heq, hiv] at this; omega
        · rw [ite_eq_right h2] at heq
          rcases (newVar_imported s e ST EM j').mp hj' with h' | h'
          · exact absurd h' h2
          · exact hok.2 j j' h h' heq

/-- The export map of a new variable: `exportMap[vars] = e`. -/
def newEM (s : Solver) (e : Nat) : U32Vec := (growU32 s.exportMap (s.vars.toNat + 1)).set! s.vars.toNat (UInt32.ofNat e)

theorem exportOK_newVar {s : Solver} (e : Nat) (ST : Counters) (hok : ImportOKS s) (hex : ExportOK s)
    (hni : ¬ s.Imported e) (he : 0 < e) (he2 : e < 2 ^ 32) (hsm : s.vars.toNat + 1 < 2 ^ 31)
    (hne : ∀ j, ¬ s.ElimImp j) :
    ExportOK (newVar s (newIL s e) (newIB s e) ST (newEM s e)) := by
  have hv := newVar_vars s (newIL s e) (newIB s e) ST (newEM s e) (by omega)
  intro v hvl
  rw [hv] at hvl
  have hI := newVar_imported s e ST (newEM s e)
  refine (fun (h : 0 < ((newEM s e).get! v).toNat ∧
    (newVar s (newIL s e) (newIB s e) ST (newEM s e)).Imported ((newEM s e).get! v).toNat ∧
    (newIL s e).get! ((newEM s e).get! v).toNat = LIT (UInt32.ofNat v)) => ⟨h.1, Or.inr h.2⟩) ?_
  by_cases hvv : v = s.vars.toNat
  · subst hvv
    have hg : (newEM s e).get! s.vars.toNat = UInt32.ofNat e := by
      unfold newEM; rw [U32Vec.get!_set!_self]; rw [growU32_size]; omega
    have hE : (UInt32.ofNat e).toNat = e := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    rw [hg, hE]
    refine ⟨he, (hI e).mpr (Or.inl rfl), ?_⟩
    rw [newIL_get_self, two_mul_LIT]; simp
  · have hvs : v < s.vars.toNat := by omega
    have g1 := (hex v hvs).1
    obtain ⟨g2, g3⟩ := hex.live hvs (hne _)
    have hlt : v < s.exportMap.size := by
      apply Classical.byContradiction; intro hc
      rw [U32Vec.get!_eq, dite_eq_right hc] at g1; simp at g1
    have hg : (newEM s e).get! v = s.exportMap.get! v := by
      unfold newEM; rw [U32Vec.get!_set!_ne _ _ _ _ (by omega), growU32_get, ite_eq_left hlt]
    rw [hg]
    have hne : (s.exportMap.get! v).toNat ≠ e := fun h => hni (h ▸ g2)
    refine ⟨g1, (hI _).mpr (Or.inr g2), ?_⟩
    rw [newIL_get s e _ hne (hok.1 _ g2).1]; exact g3

/-- Different internal variables export different external variables when no exported external
  variable is eliminated. -/
theorem einj_of_live {s : Solver} (h : ExportOK s) (hne : ∀ v < s.vars.toNat, ¬ s.ElimImp (s.exportMap.get! v).toNat)
    (hsm : s.vars.toNat < 2 ^ 31) :
    ∀ v < s.vars.toNat, ∀ w < s.vars.toNat, s.exportMap.get! v = s.exportMap.get! w → v = w := by
  intro v hv w hw hq
  have h1 := (h.live hv (hne v hv)).2
  have h2 := (h.live hw (hne w hw)).2
  rw [hq, h2] at h1
  have hv' : (UInt32.ofNat v).toNat = v := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hw' : (UInt32.ofNat w).toNat = w := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have := congrArg IDX h1
  rw [IDX_LIT' _ (by rw [hw']; omega), IDX_LIT' _ (by rw [hv']; omega)] at this
  rw [← hv', ← hw', this]

/-- The external units after importing a new external variable `e` (a fresh unfixed variable). -/
theorem unitsOK_newVar {s : Solver} (e : Nat) (ST : Counters) (hok : ImportOKS s) (hu : UnitsOK s)
    (hni : ¬ s.Imported e) (he : 0 < e) (he31 : e < 2 ^ 31) (hsm : s.vars.toNat + 1 < 2 ^ 31)
    (hfx : fixF s.flags s.vars.toNat = false) (hel : elimF s.flags s.vars.toNat = false)
    (hne : ∀ j, ¬ s.ElimImp j) :
    UnitsOK (newVar s (newIL s e) (newIB s e) ST (newEM s e)) := by
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := hu
  have hv := newVar_vars s (newIL s e) (newIB s e) ST (newEM s e) (by omega)
  have hI := newVar_imported s e ST (newEM s e)
  have hIL : ∀ j, s.Imported j → (newIL s e).get! j = s.importLit.get! j := fun j hj =>
    newIL_get s e j (fun h => hni (h ▸ hj)) (hok.1 j hj).1
  have hsz : (newEM s e).size = (newVar s (newIL s e) (newIB s e) ST (newEM s e)).vars.toNat := by
    rw [hv]; unfold newEM; simp [growU32_size, u4]
  have hne' : ∀ j, ¬ (newVar s (newIL s e) (newIB s e) ST (newEM s e)).ElimImp j := by
    intro j h
    unfold ElimImp at h
    have hb : (newVar s (newIL s e) (newIB s e) ST (newEM s e)).importBits.get! j = (newIB s e).get! j := rfl
    rw [hb, newIB_get] at h
    by_cases hj : j = e
    · rw [ite_eq_left hj] at h; exact h.2 (by decide)
    · rw [ite_eq_right hj] at h
      split at h
      · exact hne j h
      · exact h.1 (by decide)
  have hEL : ElimLink (newVar s (newIL s e) (newIB s e) ST (newEM s e)) := by
    intro v hv'
    rw [hv] at hv'
    refine ⟨fun h => ?_, fun h => absurd h (hne' _)⟩
    have h' : elimF s.flags v = true := h
    by_cases e1 : v = s.vars.toNat
    · rw [e1, hel] at h'; exact absurd h' (by simp)
    · exact absurd ((u5 v (by omega)).mp h') (hne _)
  refine ⟨exportOK_newVar e ST hok u0 hni he (by omega) hsm hne, fun i hi => ?_, fun j hj => ?_, fun j hj => ?_, hsz, hEL⟩
  · obtain ⟨a1, a2⟩ := u1 i hi
    refine ⟨(hI _).mpr (Or.inr a1), ?_⟩
    have : (newVar s (newIL s e) (newIB s e) ST (newEM s e)).intLit (u32ToInt (s.units.get! i)) =
        s.intLit (u32ToInt (s.units.get! i)) := by
      unfold intLit; show (if _ then NOT ((newIL s e).get! _) else (newIL s e).get! _) = _; rw [hIL _ a1]
    show (newVar s (newIL s e) (newIB s e) ST (newEM s e)).RootTrue
      ((newVar s (newIL s e) (newIB s e) ST (newEM s e)).intLit (u32ToInt (s.units.get! i)))
    rw [this]; exact a2
  · rcases (hI j).mp hj with rfl | hj'
    · left
      refine ⟨s.vars.toNat, by rw [hv]; omega, ?_, hfx⟩
      show ((newEM s j).get! s.vars.toNat).toNat = j
      have hg : (newEM s j).get! s.vars.toNat = UInt32.ofNat j := by
        unfold newEM; rw [U32Vec.get!_set!_self]; rw [growU32_size]; omega
      rw [hg]; exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    · rcases u2 j hj' with ⟨x, hx, ex, fx⟩ | ⟨i, hi, ei⟩
      · left
        have hlt : x < s.exportMap.size := by
          apply Classical.byContradiction; intro hc
          have g1 := (u0 x hx).1
          rw [U32Vec.get!_eq, dite_eq_right hc] at g1; simp at g1
        refine ⟨x, by rw [hv]; omega, ?_, fx⟩
        show ((newEM s e).get! x).toNat = j
        unfold newEM; rw [U32Vec.get!_set!_ne _ _ _ _ (by omega), growU32_get, ite_eq_left hlt]; exact ex
      · right; exact ⟨i, hi, ei⟩
  · rcases (hI j).mp hj with rfl | hj'
    · exact he31
    · exact u3 j hj'

end Solver
end LeanKissat
