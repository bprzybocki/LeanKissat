import LeanKissat.Proofs.KittenSem
import LeanKissat.Proofs.KittenCore
import LeanKissat.Proofs.KittenCoreShrink

/-!
# Kitten proofs: the semantics of the clausal core

`kitten_compute_clausal_core` marks the core: the clause it starts from (the inconsistent or the
failing clause) and, transitively, the antecedents of learned core clauses. It keeps the
semantic invariant and counts the original and learned core clauses. Every model of the
original core clauses satisfies all core clauses, so the original core clauses are inconsistent
(or falsify a failed assumption). `kitten_traverse_core_ids` visits the identifiers of the
original core clauses in arena order, and `kitten_shrink_to_clausal_core` keeps exactly the
original core clauses.
-/

namespace LeanKissat
namespace Kitten

/-- The original clauses in the core, in arena order. -/
def coreRefs (k : Kitten) : List Nat :=
  (starts k.antecedents k.klauses 0).filter (fun c => !LBit k.klauses c && k.isCore c)

/-- The identifiers of the original core clauses (what `kitten_traverse_core_ids` visits). -/
def coreIds (k : Kitten) : List UInt32 := (coreRefs k).map (fun c => k.klauses[c]!)

/-- The learned clauses in the core. -/
def coreLearned (k : Kitten) : List Nat :=
  (starts k.antecedents k.klauses 0).filter (fun c => LBit k.klauses c && k.isCore c)

/-! ### Clause starts -/

private theorem starts_ge_aux {ant : Bool} {A : Array UInt32} :
    ∀ n c, A.size - c = n → ∀ d ∈ starts ant A c, c ≤ d := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c hn d hd
  rw [starts] at hd
  split at hd
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact Nat.le_refl _
    · have := nextK_gt ant A c
      have := ih _ (by omega) _ rfl d hd
      omega
  · exact absurd hd List.not_mem_nil

/-- The clause starts from `c` are at least `c`. -/
private theorem starts_ge {ant : Bool} {A : Array UInt32} {c d : Nat} (hd : d ∈ starts ant A c) : c ≤ d :=
  starts_ge_aux _ c rfl d hd

private theorem starts_nodup_aux {ant : Bool} {A : Array UInt32} :
    ∀ n c, A.size - c = n → (starts ant A c).Nodup := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c hn
  rw [starts]
  split
  · have := nextK_gt ant A c
    refine List.nodup_cons.mpr ⟨fun h => ?_, ih _ (by omega) _ rfl⟩
    have := starts_ge h
    omega
  · exact List.nodup_nil

/-- The clause starts are distinct. -/
private theorem starts_nodup (ant : Bool) (A : Array UInt32) (c : Nat) : (starts ant A c).Nodup :=
  starts_nodup_aux _ c rfl

/-! ### The core is unsatisfiable -/

/-- In status 21, every core clause holds in an assignment that satisfies the original core
  clauses: the learned core clauses follow from their antecedents, which are earlier core
  clauses. -/
theorem core_satC {k : Kitten} (hw : KW k) (hsem : KSemU k) (hcp : CoreP k) (M : Nat → Bool)
    (hM : ∀ c, IsClK k c → LBit k.klauses c = false → k.isCore c = true → SatC M k.klauses c) :
    ∀ c, IsClK k c → k.isCore c = true → SatC M k.klauses c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
  intro hc hcore
  cases hl : LBit k.klauses c
  · exact hM c hc hl hcore
  · refine hsem.antSound hcp.ant c hc hl M fun j hj => ?_
    obtain ⟨hjc, hjlt⟩ := hw.ant hcp.ant c hc hl j hj
    exact ih _ hjlt hjc (hcp.closed c hc hcore hl j hj)

/-- The original core clauses are unsatisfiable: an assignment that satisfies them contradicts
  an inconsistent clause and falsifies a failed assumption. -/
theorem coreUnsat {k : Kitten} (h : KInv k) (hsem : KSemU k) (hst : k.status = 21) :
    ∀ M, (∀ c, IsClK k c → LBit k.klauses c = false → k.isCore c = true → SatC M k.klauses c) →
      (k.inconsistent ≠ INVALID → False) ∧
        ∃ a ∈ k.assumptions, k.failed[a.toNat]! = true ∧ ¬ LitT M a.toNat := by
  intro M hM
  have hks := h.1
  have hf : k.outOfResources = false := hks.status_flag (by rw [hst]; decide)
  have hw := h.2.2 hf
  have hcp := hsem.core hst
  have hsat := core_satC hw hsem hcp M hM
  have hinc : k.inconsistent ≠ INVALID → False := fun hne => by
    have hcs : k.coreStart = k.inconsistent := by
      unfold coreStart; rw [ite_eq_right (by simpa using hne)]
    have hc : IsClK k k.inconsistent.toNat := by
      rcases hks.inc with e | e
      · exact absurd e hne
      · exact e
    have hcore := hcp.start (by rw [hcs]; exact hne)
    rw [hcs] at hcore
    exact not_satC_empty (hsem.incAnt hcp.ant hne) (hsat _ hc hcore)
  refine ⟨hinc, ?_⟩
  by_cases hi : k.inconsistent = INVALID
  · refine hsem.fail (Or.inr hst) hi M fun hne => ?_
    have hcs : k.coreStart = k.failing := by
      unfold coreStart; rw [ite_eq_left (by simp [hi])]
    have hc : IsClK k k.failing.toNat := by
      rcases hks.failing with e | ⟨_, _, e⟩
      · exact absurd e hne
      · exact e hf
    have hcore := hcp.start (by rw [hcs]; exact hne)
    rw [hcs] at hcore
    exact hsat _ hc hcore
  · exact (hinc hi).elim

/-! ### Traversing the identifiers of the core -/

private theorem traverseIdsLoop_eq {σ : Type} (k : Kitten) (f : σ → UInt32 → σ)
    (hE : k.endOriginalRef ≤ k.klauses.size) :
    ∀ n c (st : σ), k.endOriginalRef - c = n → k.traverseIdsLoop f c st =
      (((starts k.antecedents k.klauses c).filter fun d =>
        decide (d < k.endOriginalRef) && !LBit k.klauses d && k.isCore d).map
          fun d => k.klauses[d]!).foldl f st := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c st hn
  rw [traverseIdsLoop]
  by_cases hc : c < k.endOriginalRef
  · rw [ite_eq_left hc]
    dsimp only
    have hgt := nextK_gt k.antecedents k.klauses c
    rw [nextKlause_eq, starts, ite_eq_left (show c < k.klauses.size by omega), List.filter_cons]
    by_cases hl : k.isLearned c = true
    · rw [ite_eq_left hl, ite_eq_right (by rw [← isLearned_eq, hl]; simp)]
      exact ih _ (by omega) _ st rfl
    · rw [ite_eq_right hl]
      have hl' : LBit k.klauses c = false := by rw [← isLearned_eq]; simpa using hl
      by_cases hcore : k.isCore c = true
      · rw [ite_eq_right (by simp [hcore]), ite_eq_left (by simp [hc, hl', hcore]), List.map_cons,
          List.foldl_cons]
        exact ih _ (by omega) _ _ rfl
      · rw [ite_eq_left (by simpa using hcore), ite_eq_right (by simp [hcore])]
        exact ih _ (by omega) _ st rfl
  · rw [ite_eq_right hc]
    have e : ((starts k.antecedents k.klauses c).filter fun d =>
        decide (d < k.endOriginalRef) && !LBit k.klauses d && k.isCore d) = [] :=
      List.filter_eq_nil_iff.mpr fun d hd => by
        have := starts_ge hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro h; omega
    rw [e]
    rfl

/-- `kitten_traverse_core_ids` folds over the identifiers of the original core clauses in arena
  order. -/
theorem kittenTraverseCoreIds_eq {σ : Type} {k : Kitten} (hks : KS k) (hsem : KSemU k) (st : σ)
    (f : σ → UInt32 → σ) (h : k.status = 21) :
    k.kittenTraverseCoreIds st f h = (coreIds k).foldl f st := by
  have hE : k.endOriginalRef ≤ k.klauses.size := by
    rcases hks.endOrig with e | e
    · have := IsCl.bounds hks.arena.parse e; omega
    · omega
  unfold kittenTraverseCoreIds coreIds coreRefs
  rw [traverseIdsLoop_eq k f hE _ 0 st rfl]
  congr 2
  apply List.filter_congr
  intro d hd
  cases hl : LBit k.klauses d
  · simp [hsem.origLt d hd hl]
  · simp

/-! ### Computing the core -/

private theorem coreStart_isCl {k : Kitten} (hks : KS k) (hf : k.outOfResources = false)
    (hI : k.coreStart ≠ INVALID) : IsClK k k.coreStart.toNat := by
  unfold coreStart at hI ⊢
  by_cases hi : k.inconsistent = INVALID
  · rw [ite_eq_left (by simp [hi])] at hI ⊢
    rcases hks.failing with e | ⟨_, _, e⟩
    · exact absurd e hI
    · exact e hf
  · rw [ite_eq_right (by simpa using hi)] at hI ⊢
    rcases hks.inc with e | e
    · exact absurd e hi
    · exact e

/-- An arena with the same clause starts that agrees outside the flag words and in the learned
  bits keeps the clauses. -/
private theorem keeps_flags {A0 A : Array UInt32} (hp : Parse true A0 0 (starts true A0 0))
    (hst : starts true A 0 = starts true A0 0)
    (hfr : ∀ c, IsCl true A0 c → ∀ i, c ≤ i → i < nextK true A0 c → i ≠ c + 2 → A[i]! = A0[i]!)
    (hlb : ∀ c, A[c + 2]! &&& LEARNED_FLAG = A0[c + 2]! &&& LEARNED_FLAG) :
    Keeps true A0 A ∧ (∀ c, IsCl true A c ↔ IsCl true A0 c) ∧ (∀ c, LBit A c = LBit A0 c) ∧
      ∀ c, IsCl true A0 c → ∀ i, i < csize A0 c → clit A c i = clit A0 c i := by
  have hcl : ∀ c, IsCl true A c ↔ IsCl true A0 c := fun c => by unfold IsCl; rw [hst]
  have hlb' : ∀ c, LBit A c = LBit A0 c := fun c => by unfold LBit; rw [hlb]
  have hsz : ∀ c, IsCl true A0 c → csize A c = csize A0 c := fun c hc => by
    have := IsCl.bounds hp hc
    unfold csize; rw [hfr c hc (c + 1) (by omega) (by omega) (by omega)]
  have hcli : ∀ c, IsCl true A0 c → ∀ i, i < csize A0 c → clit A c i = clit A0 c i :=
    fun c hc i hi => by
      have := IsCl.bounds hp hc
      unfold clit; rw [hfr c hc (c + 3 + i) (by omega) (by omega) (by omega)]
  refine ⟨⟨fun c hc => (hcl c).mpr hc, fun c hc => ?_, hsz, fun c _ => hlb' c, fun c hc x => ?_,
    fun c hc _ hl j hj => ?_⟩, hcl, hlb', hcli⟩
  · have := IsCl.bounds hp hc
    exact hfr c hc c (Nat.le_refl _) (by omega) (by omega)
  · unfold InCl
    rw [hsz c hc]
    constructor
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by rw [← hcli c hc i hi]; exact e⟩
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by rw [hcli c hc i hi]; exact e⟩
  · have hb := IsCl.bounds hp hc
    have hn : nextK true A0 c = c + 3 + csize A0 c + A0[c]!.toNat := by
      unfold nextK csize; unfold LBit at hl; rw [hl]; rfl
    unfold antRef
    rw [hsz c hc, hfr c hc _ (by omega) (by omega) (by omega)]

/-- Counting the clauses with the core bit whose core bits are those of the distinct clauses
  `CN`. -/
private theorem count_core {ant : Bool} {A : Array UInt32} {CN : List Nat} (q : Nat → Bool)
    (hnd : CN.Nodup) (hcl : ∀ c ∈ CN, IsCl ant A c)
    (hflag : ∀ c, IsCl ant A c → ((A[c + 2]! &&& CORE_FLAG != 0) = true ↔ c ∈ CN)) :
    ((starts ant A 0).filter fun c => q c && (A[c + 2]! &&& CORE_FLAG != 0)).length =
      (CN.filter q).length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((starts_nodup ant A 0).sublist List.filter_sublist)
    (hnd.sublist List.filter_sublist)).mpr
  intro c
  rw [List.mem_filter, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨hc, hq, hcore⟩; exact ⟨(hflag c hc).mp hcore, hq⟩
  · rintro ⟨hc, hq⟩; exact ⟨hcl c hc, hq, (hflag c (hcl c hc)).mpr hc⟩

/-- Everything about computing the core from a state with a semantic invariant. -/
private theorem ccc_all {k : Kitten} (h : KInv k) (hsem : KSemU k)
    (hs : k.status = 20 ∧ k.antecedents = true)
    (hacc : Acc (WhileR coreCont coreBody) ({ k with resolved := k.resolved.push k.coreStart }, 0, 0)) :
    ∃ (A : Array UInt32) (C : List UInt32),
      (k.computeClausalCore hacc).2.2 = { k with klauses := A, core := k.core ++ C.toArray, status := 21 } ∧
      A.size = k.klauses.size ∧
      (∀ i, (∀ c, IsClK k c → i ≠ c + 2) → A[i]! = k.klauses[i]!) ∧
      starts k.antecedents A 0 = starts k.antecedents k.klauses 0 ∧
      Keeps k.antecedents k.klauses A ∧ NewL k.antecedents k.klauses A ∧
      (∀ c, LBit A c = LBit k.klauses c) ∧
      (∀ c, IsClK k c → ∀ i, i < csize k.klauses c → clit A c i = clit k.klauses c i) ∧
      (C.map (·.toNat)).Nodup ∧
      (∀ c, c ∈ C.map (·.toNat) ↔ IsCl k.antecedents A c ∧ (A[c + 2]! &&& CORE_FLAG != 0) = true) ∧
      KSemU { k with klauses := A, core := k.core ++ C.toArray, status := 21 } ∧
      (k.computeClausalCore hacc).1.toNat =
        (coreIds { k with klauses := A, core := k.core ++ C.toArray, status := 21 }).length ∧
      (k.computeClausalCore hacc).2.1.toNat =
        (coreLearned { k with klauses := A, core := k.core ++ C.toArray, status := 21 }).length := by
  have hant := hs.2
  have hks := h.1
  have hf : k.outOfResources = false := hks.status_flag (by rw [hs.1]; decide)
  have hw := h.2.2 hf
  have hp : Parse true k.klauses 0 (starts true k.klauses 0) := by
    have := hks.arena.parse; rw [hant] at this; exact this
  have toT : ∀ c, IsClK k c → IsCl true k.klauses c := fun c hc => by
    have : IsCl k.antecedents k.klauses c := hc
    rw [hant] at this; exact this
  have ofT : ∀ c, IsCl true k.klauses c → IsClK k c := fun c hc => by
    show IsCl k.antecedents k.klauses c
    rw [hant]; exact hc
  have hnc : ∀ c, IsCl true k.klauses c → (k.klauses[c + 2]! &&& CORE_FLAG != 0) = false :=
    fun c hc => hsem.noCore (by rw [hs.1]; decide) c (ofT c hc)
  obtain ⟨A, C, eK, a1, a2, a3, a4, a5, hnd, hCcl, hflag, hstart, hsrc, hclosed, horig, hlrn⟩ :=
    KInv.computeClausalCore_spec h hs hnc hacc
  obtain ⟨hkT, hcl, hlb, hcli⟩ := keeps_flags hp a5 a3 a4
  have hk : Keeps k.antecedents k.klauses A := by rw [hant]; exact hkT
  have hclA : ∀ c, IsCl k.antecedents A c ↔ IsClK k c := fun c => by
    show IsCl k.antecedents A c ↔ IsCl k.antecedents k.klauses c
    rw [hant]; exact hcl c
  have hflagA : ∀ c, IsCl k.antecedents A c →
      ((A[c + 2]! &&& CORE_FLAG != 0) = true ↔ c ∈ C.map (·.toNat)) :=
    fun c hc => hflag c (toT c ((hclA c).mp hc))
  have hCclA : ∀ c ∈ C.map (·.toNat), IsCl k.antecedents A c :=
    fun c hc => (hclA c).mpr (ofT c (hCcl c hc))
  have hnl : NewL k.antecedents k.klauses A := fun c hc hn => absurd ((hclA c).mp hc) hn
  have hlen : (C.map (·.toNat)).length < 2 ^ 32 := by
    have := nodup_length_le hnd (n := MAX_REF) fun c hc => hks.arena.ref_lt c (ofT c (hCcl c hc))
    unfold MAX_REF at this; omega
  have hfc : k.failing ≠ INVALID → IsClK k k.failing.toNat := fun hne => by
    rcases hks.failing with e | ⟨_, _, e⟩
    · exact absurd e hne
    · exact e hf
  refine ⟨A, C, eK, a1, fun i hi => a2 i fun c hc => hi c (ofT c hc), by rw [hant]; exact a5, hk,
    hnl, hlb, fun c hc => hcli c (toT c hc), hnd,
    fun c => ⟨fun hc => ⟨hCclA c hc, (hflagA c (hCclA c hc)).mpr hc⟩,
      fun ⟨hc, hcore⟩ => (hflagA c hc).mp hcore⟩, ?_, ?_, ?_⟩
  · refine ⟨hsem.sound.step hk hnl fun c hc hn => absurd ((hclA c).mp hc) hn,
      hsem.antSound.step hw.ant hk fun c hc hn => absurd ((hclA c).mp hc) hn,
      hsem.antNE.step hw.ant hk fun c hc hn => absurd ((hclA c).mp hc) hn,
      fun v hv1 hv2 hv3 => (hsem.root v hv1 hv2 hv3).keeps hk rfl rfl rfl fun _ => Iff.rfl,
      fun hne M hm => hsem.inc hne M (hk.satAll hm), fun ha hne => ?_, fun c hc hs0 => ?_,
      fun c hc hl => ?_, fun hst => absurd rfl hst, fun _ hin M hm => ?_, fun _ => ?_⟩
    · have hc : IsClK k k.inconsistent.toNat := hks.inc.resolve_left hne
      show csize A _ = 0
      rw [hk.size _ hc]; exact hsem.incAnt ha hne
    · have hc' := (hclA c).mp hc
      exact hsem.empty c hc' (by rw [← hk.size c hc']; exact hs0)
    · exact hsem.origLt c ((hclA c).mp hc) (by rw [← hlb c]; exact hl)
    · exact hsem.fail (Or.inl hs.1) hin M fun hne => (hk.satC (hfc hne) M).mp (hm hne)
    · refine ⟨hant, fun hne => ?_, fun c hc hcore hl j hj => ?_, fun c hc hcore hne => ?_⟩
      · exact (hflag _ (toT _ (coreStart_isCl hks hf hne))).mpr (List.mem_map_of_mem (hstart hne))
      · have hc' := (hclA c).mp hc
        have hcC := (hflagA c hc).mp hcore
        have hl' : LBit k.klauses c = true := by rw [← hlb c]; exact hl
        have hj' : j < k.klauses[c]!.toNat := by rw [← hk.aux c hc']; exact hj
        rw [hk.ants c hc' hant hl' j hj']
        have hm := hclosed c hcC hl' j hj'
        exact (hflag _ (hCcl _ hm)).mpr hm
      · have hc' := (hclA c).mp hc
        have hcC := (hflagA c hc).mp hcore
        show csize A c ≠ 0
        rw [hk.size c hc']
        rcases hsrc c hcC with e | ⟨d, hd, hl, j, hj, e⟩
        · exact absurd e hne
        · have := hsem.antNE hant d (ofT d hd) hl j hj
          unfold antRef at this
          rw [e] at this
          exact this
  · rw [horig]
    unfold coreIds coreRefs
    rw [List.length_map]
    show _ = ((starts k.antecedents A 0).filter
      fun c => (fun c => !LBit A c) c && (A[c + 2]! &&& CORE_FLAG != 0)).length
    rw [count_core _ hnd hCclA hflagA]
    have e : (fun c => !LBit A c) = fun c => !(k.klauses[c + 2]! &&& LEARNED_FLAG != 0) := by
      funext c; rw [hlb c]; rfl
    rw [e]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen)
  · rw [hlrn]
    unfold coreLearned
    show _ = ((starts k.antecedents A 0).filter
      fun c => (fun c => LBit A c) c && (A[c + 2]! &&& CORE_FLAG != 0)).length
    rw [count_core _ hnd hCclA hflagA]
    have e : (fun c => LBit A c) = fun c => (k.klauses[c + 2]! &&& LEARNED_FLAG != 0) := by
      funext c; rw [hlb c]; rfl
    rw [e]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by omega))

/-- Computing the core keeps the semantic invariant (in status 21, with the core property), the
  original clauses, and counts the original and the learned core clauses. -/
theorem computeClausalCore_sem {k : Kitten} (h : KInv k) (hsem : KSemU k)
    (hs : k.status = 20 ∧ k.antecedents = true)
    (hacc : Acc (WhileR coreCont coreBody) ({ k with resolved := k.resolved.push k.coreStart }, 0, 0)) :
    KSemU (k.computeClausalCore hacc).2.2 ∧ OrigEq k (k.computeClausalCore hacc).2.2 ∧
      (k.computeClausalCore hacc).2.2.status = 21 ∧
      (k.computeClausalCore hacc).1.toNat = (coreIds (k.computeClausalCore hacc).2.2).length ∧
      (k.computeClausalCore hacc).2.1.toNat =
        (coreLearned (k.computeClausalCore hacc).2.2).length := by
  obtain ⟨A, C, eK, -, -, -, hk, hnl, -, -, -, -, hsem', h1, h2⟩ := ccc_all h hsem hs hacc
  rw [eK]
  exact ⟨hsem', OrigEq.of_keeps rfl hk hnl, rfl, h1, h2⟩

/-- Computing the core changes only the arena, the core stack and the status. -/
theorem computeClausalCore_frame {k : Kitten} (h : KInv k) (hsem : KSemU k)
    (hs : k.status = 20 ∧ k.antecedents = true)
    (hacc : Acc (WhileR coreCont coreBody) ({ k with resolved := k.resolved.push k.coreStart }, 0, 0)) :
    let r := (k.computeClausalCore hacc).2.2
    (∃ (A : Array UInt32) (C : List UInt32),
      r = { k with klauses := A, core := k.core ++ C.toArray, status := 21 }) ∧
    r.assumptions = k.assumptions ∧ r.failed = k.failed ∧ r.failing = k.failing ∧
    r.inconsistent = k.inconsistent ∧ r.values = k.values ∧ r.levels = k.levels ∧
    r.reasons = k.reasons ∧ r.trail = k.trail ∧ r.units = k.units ∧
    r.endOriginalRef = k.endOriginalRef ∧ r.antecedents = k.antecedents ∧ r.lits = k.lits ∧
    r.exports = k.exports ∧ r.imports = k.imports ∧ r.outOfResources = k.outOfResources ∧
    r.propagated = k.propagated ∧ r.level = k.level := by
  intro r
  obtain ⟨A, C, eK, -⟩ := ccc_all h hsem hs hacc
  have e : r = { k with klauses := A, core := k.core ++ C.toArray, status := 21 } := eK
  rw [e]
  exact ⟨⟨A, C, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

/-- Computing the core changes the arena in the core bits of flag words only: the same size,
  words outside the flag words, learned bits and clause starts, so the clauses are kept with
  the same literals. -/
theorem computeClausalCore_arena {k : Kitten} (h : KInv k) (hsem : KSemU k)
    (hs : k.status = 20 ∧ k.antecedents = true)
    (hacc : Acc (WhileR coreCont coreBody) ({ k with resolved := k.resolved.push k.coreStart }, 0, 0)) :
    let r := (k.computeClausalCore hacc).2.2
    r.klauses.size = k.klauses.size ∧
    (∀ i, (∀ c, IsClK k c → i ≠ c + 2) → r.klauses[i]! = k.klauses[i]!) ∧
    (∀ c, LBit r.klauses c = LBit k.klauses c) ∧
    starts r.antecedents r.klauses 0 = starts k.antecedents k.klauses 0 ∧
    Keeps k.antecedents k.klauses r.klauses ∧
    (∀ c, IsClK k c → ∀ i, i < csize k.klauses c → clit r.klauses c i = clit k.klauses c i) := by
  intro r
  obtain ⟨A, C, eK, a1, a2, a3, hk, -, hlb, hcli, -⟩ := ccc_all h hsem hs hacc
  have e : r = { k with klauses := A, core := k.core ++ C.toArray, status := 21 } := eK
  rw [e]
  exact ⟨a1, a2, hlb, a3, hk, hcli⟩

/-- After computing the core, the core stack lists every core clause exactly once (after the
  entries it had before). -/
theorem computeClausalCore_coreList {k : Kitten} (h : KInv k) (hsem : KSemU k)
    (hs : k.status = 20 ∧ k.antecedents = true)
    (hacc : Acc (WhileR coreCont coreBody) ({ k with resolved := k.resolved.push k.coreStart }, 0, 0)) :
    let r := (k.computeClausalCore hacc).2.2
    ∃ C : List UInt32, r.core = k.core ++ C.toArray ∧ (C.map (·.toNat)).Nodup ∧
      ∀ c, c ∈ C.map (·.toNat) ↔ IsClK r c ∧ r.isCore c = true := by
  intro r
  obtain ⟨A, C, eK, -, -, -, -, -, -, -, hnd, hmem, -⟩ := ccc_all h hsem hs hacc
  have e : r = { k with klauses := A, core := k.core ++ C.toArray, status := 21 } := eK
  rw [e]
  exact ⟨C, rfl, hnd, hmem⟩

/-! ### Shrinking to the core -/

/-- The identifier and the literals of clause `c`. -/
def cdata (k : Kitten) (c : Nat) : UInt32 × List Nat :=
  (k.klauses[c]!, (List.range (csize k.klauses c)).map (clit k.klauses c))

/-- The original core clauses are before the end of the original clauses. -/
private theorem coreRefs_eq {k : Kitten} (hsem : KSemU k) :
    coreRefs k = (starts k.antecedents k.klauses 0).filter (fun d =>
      decide (d < k.endOriginalRef) && !(k.klauses[d + 2]! &&& LEARNED_FLAG != 0) &&
        (k.klauses[d + 2]! &&& CORE_FLAG != 0)) := by
  unfold coreRefs
  apply List.filter_congr
  intro d hd
  cases hl : LBit k.klauses d
  · have := hsem.origLt d hd hl
    unfold LBit at hl
    simp [hl, this, isCore, kflags]
  · unfold LBit at hl
    simp [hl]

private theorem mem_coreRefs {k : Kitten} {c : Nat} :
    c ∈ coreRefs k ↔ IsClK k c ∧ LBit k.klauses c = false ∧ k.isCore c = true := by
  unfold coreRefs
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
  rfl

private theorem satC_congr {A B : Array UInt32} {c d : Nat} (hs : csize B d = csize A c)
    (hl : ∀ i, i < csize A c → clit B d i = clit A c i) (M : Nat → Bool) :
    SatC M B d ↔ SatC M A c := by
  unfold SatC
  rw [hs]
  constructor
  · rintro ⟨i, hi, hm⟩; exact ⟨i, hi, by rw [← hl i hi]; exact hm⟩
  · rintro ⟨i, hi, hm⟩; exact ⟨i, hi, by rw [hl i hi]; exact hm⟩

/-- In status 21 with an inconsistent clause, an empty original inconsistent clause is in the
  core and before the end of the original clauses (the extra hypothesis of
  `KInv.kittenShrinkToClausalCore`). -/
theorem shrinkToClausalCore_hkeep {k : Kitten} (h : KInv k) (hsem : KSemU k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0)) :
    k.isLearned k.inconsistent.toNat = false → k.ksize k.inconsistent.toNat = 0 →
      k.isCore k.inconsistent.toNat = true ∧ k.inconsistent.toNat < k.endOriginalRef := by
  intro hl _
  have hcs : k.coreStart = k.inconsistent := by
    unfold coreStart; rw [ite_eq_right (by simpa using hs.2.1)]
  have hc : IsClK k k.inconsistent.toNat := h.1.inc.resolve_left hs.2.1
  refine ⟨?_, hsem.origLt _ hc (by rw [← isLearned_eq]; exact hl)⟩
  have := (hsem.core hs.1).start (by rw [hcs]; exact hs.2.1)
  rw [hcs] at this
  exact this

/-- Shrinking to the clausal core keeps the invariant (the extra hypothesis of
  `KInv.kittenShrinkToClausalCore` follows from the semantic invariant). -/
theorem KInv.kittenShrinkToClausalCore' {k : Kitten} (h : KInv k) (hsem : KSemU k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0)) :
    KInv (k.kittenShrinkToClausalCore hs) :=
  h.kittenShrinkToClausalCore hs (shrinkToClausalCore_hkeep h hsem hs)

/-- Shrinking to the clausal core keeps exactly the original core clauses, in arena order with
  their identifiers and literals; its clauses are neither learned nor in the core, and the
  antecedent mode, the exported and imported variables and the assumptions do not change. -/
theorem kittenShrinkToClausalCore_keeps {k : Kitten} (h : KInv k) (hsem : KSemU k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0)) :
    let r := k.kittenShrinkToClausalCore hs
    (starts r.antecedents r.klauses 0).map (cdata r) = (coreRefs k).map (cdata k) ∧
    (∀ c, IsClK r c → LBit r.klauses c = false ∧ r.isCore c = false) ∧
    r.antecedents = k.antecedents ∧ r.exports = k.exports ∧ r.imports = k.imports ∧
    r.assumptions = k.assumptions := by
  intro r
  obtain ⟨a1, a2, a3, a4, -, -, -, -, M, b1, b2, b3, -⟩ :=
    KInv.kittenShrinkToClausalCore_spec h hs (shrinkToClausalCore_hkeep h hsem hs)
  refine ⟨?_, fun c hc => ?_, a1, a2, a3, a4⟩
  · show (starts r.antecedents r.klauses 0).map (cdata r) = _
    rw [b1, coreRefs_eq hsem, ← b2, List.map_map, List.map_map]
    apply List.map_congr_left
    intro p hp
    obtain ⟨_, e0, e1, e2, -, -⟩ := b3 p (List.mem_reverse.mp hp)
    show cdata r p.2 = cdata k p.1
    unfold cdata
    rw [e0, e1]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact e2 i (List.mem_range.mp hi)
  · have hc' : c ∈ M.reverse.map Prod.snd := by
      have : c ∈ starts r.antecedents r.klauses 0 := hc
      rw [b1] at this; exact this
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨_, _, _, _, l1, l2⟩ := b3 p (List.mem_reverse.mp hp)
    exact ⟨l1, l2⟩

/-- The models of the original clauses after shrinking are the models of the original core
  clauses. -/
theorem kittenShrinkToClausalCore_satOrig {k : Kitten} (h : KInv k) (hsem : KSemU k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0))
    (M : Nat → Bool) :
    SatOrig M (k.kittenShrinkToClausalCore hs).antecedents (k.kittenShrinkToClausalCore hs).klauses ↔
      ∀ c, IsClK k c → LBit k.klauses c = false → k.isCore c = true → SatC M k.klauses c := by
  obtain ⟨-, -, -, -, -, -, -, -, L, b1, b2, b3, -⟩ :=
    KInv.kittenShrinkToClausalCore_spec h hs (shrinkToClausalCore_hkeep h hsem hs)
  generalize k.kittenShrinkToClausalCore hs = r at b1 b3 ⊢
  have hcr : coreRefs k = L.reverse.map Prod.fst := by rw [coreRefs_eq hsem, b2]
  have hclr : ∀ d, IsCl r.antecedents r.klauses d ↔ ∃ p ∈ L, p.2 = d := fun d => by
    unfold IsCl; rw [b1]; simp
  constructor
  · intro hm c hc hl hcore
    have : c ∈ L.reverse.map Prod.fst := by rw [← hcr]; exact mem_coreRefs.mpr ⟨hc, hl, hcore⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
    have hp' := List.mem_reverse.mp hp
    obtain ⟨_, _, e1, e2, l1, _⟩ := b3 p hp'
    exact (satC_congr e1 e2 M).mp (hm _ ((hclr _).mpr ⟨p, hp', rfl⟩) l1)
  · intro hm d hd _
    obtain ⟨p, hp, rfl⟩ := (hclr d).mp hd
    obtain ⟨_, _, e1, e2, _, _⟩ := b3 p hp
    have : p.1 ∈ coreRefs k := by
      rw [hcr]; exact List.mem_map_of_mem (List.mem_reverse.mpr hp)
    obtain ⟨hc, hl, hcore⟩ := mem_coreRefs.mp this
    exact (satC_congr e1 e2 M).mpr (hm p.1 hc hl hcore)

/-- The original clauses after shrinking to the clausal core are unsatisfiable. -/
theorem shrink_unsat {k : Kitten} (h : KInv k) (hsem : KSemU k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0)) :
    ∀ M, ¬ SatOrig M (k.kittenShrinkToClausalCore hs).antecedents
      (k.kittenShrinkToClausalCore hs).klauses := fun M hm =>
  (coreUnsat h hsem hs.1 M ((kittenShrinkToClausalCore_satOrig h hsem hs M).mp hm)).1 hs.2.1

/-- Shrinking to the clausal core keeps the semantic invariant. -/
theorem kittenShrinkToClausalCore_sem {k : Kitten} (h : KInv k) (hsem : KSemU k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0)) :
    KSem (k.kittenShrinkToClausalCore hs) := by
  intro _
  have hinv := KInv.kittenShrinkToClausalCore' h hsem hs
  obtain ⟨-, -, -, -, a5, -, a7, a8, L, b1, b2, b3, b4, b5⟩ :=
    KInv.kittenShrinkToClausalCore_spec h hs (shrinkToClausalCore_hkeep h hsem hs)
  generalize k.kittenShrinkToClausalCore hs = r at hinv a5 a7 a8 b1 b3 b4 b5 ⊢
  have hcr : coreRefs k = L.reverse.map Prod.fst := by rw [coreRefs_eq hsem, b2]
  have hclr : ∀ d, IsCl r.antecedents r.klauses d ↔ ∃ p ∈ L, p.2 = d := fun d => by
    unfold IsCl; rw [b1]; simp
  have hlr : ∀ d, IsClK r d → LBit r.klauses d = false ∧ r.isCore d = false := fun d hd => by
    obtain ⟨p, hp, rfl⟩ := (hclr d).mp hd
    obtain ⟨_, _, _, _, l1, l2⟩ := b3 p hp
    exact ⟨l1, l2⟩
  have hcs : k.coreStart = k.inconsistent := by
    unfold coreStart; rw [ite_eq_right (by simpa using hs.2.1)]
  have hincE : r.inconsistent ≠ INVALID → ∃ p ∈ L, r.inconsistent.toNat = p.2 ∧
      csize r.klauses p.2 = 0 := fun hne => by
    rcases b4 with e | ⟨p, hp, e, hz⟩
    · exact absurd e hne
    · exact ⟨p, hp, e, by rw [(b3 p hp).2.2.1]; exact hz⟩
  refine ⟨fun M hm c hc => hm c hc (hlr c hc).1,
    fun _ c hc hl => absurd hl (by rw [(hlr c hc).1]; decide),
    fun _ c hc hl => absurd hl (by rw [(hlr c hc).1]; decide),
    fun v _ hv2 _ => absurd (a8 _) hv2, fun hne M hm => ?_, fun _ hne => ?_, fun c hc hs0 => ?_,
    fun c hc _ => ?_, fun _ c hc => (hlr c hc).2, fun hst => ?_, fun hst => ?_⟩
  · obtain ⟨p, hp, _, hz⟩ := hincE hne
    exact not_satC_empty hz (hm _ ((hclr _).mpr ⟨p, hp, rfl⟩))
  · obtain ⟨p, hp, e, hz⟩ := hincE hne
    rw [e]; exact hz
  · obtain ⟨p, hp, rfl⟩ := (hclr c).mp hc
    obtain ⟨_, _, e1, _, _, _⟩ := b3 p hp
    rw [e1] at hs0
    have : p.1 ∈ coreRefs k := by
      rw [hcr]; exact List.mem_map_of_mem (List.mem_reverse.mpr hp)
    obtain ⟨hc1, hl, hcore⟩ := mem_coreRefs.mp this
    have hp1 : p.1 = k.inconsistent.toNat := by
      by_cases e : p.1 = k.coreStart.toNat
      · rw [e, hcs]
      · exact absurd hs0 ((hsem.core hs.1).ne p.1 hc1 hcore e)
    refine b5 (by rw [isLearned_eq, ← hp1]; exact hl) ?_
    show k.klauses[k.inconsistent.toNat + 1]! = 0
    rw [← hp1]
    exact UInt32.toNat_inj.mp hs0
  · rw [a7]
    exact (IsCl.bounds hinv.1.arena.parse hc).1
  · rw [a5] at hst; rcases hst with e | e <;> exact absurd e (by decide)
  · rw [a5] at hst; exact absurd hst (by decide)

end Kitten
end LeanKissat
