import LeanKissat.Proofs.CongSem

/-!
# Congruence closure: the closure invariant

`CI Φ n c` is the invariant of the closure `c` for the literals below `n`:

* the representatives keep values under the models of `Φ` (`ReprSem`);
* every slot of the gate table names a gate of the store (`TableOK`);
* every gate of the store that is not garbage holds under the models of `Φ` and has literals
  below `n` (`GOK`).

The operations of the gate store, of the gate table and of the representatives keep it.
-/

namespace LeanKissat
namespace Closure
open Solver

/-- Every gate slot of the table names a gate of the store. -/
def TableOK (c : Closure) : Prop := ∀ p : Nat, p < c.table.size → 2 ≤ c.table[p]! → c.table[p]! - 2 < c.gates.size

/-- A gate holds under the models of `Φ` and has literals below `n`. -/
def GOK (Φ : (Nat → Bool) → Prop) (n : Nat) (g : Gate) : Prop :=
  (∀ β, Φ β → GateSem β g) ∧ g.lhs.toNat < n ∧ ∀ x ∈ g.rhs.toList, x.toNat < n

/-- Every live gate of the store is `GOK`. -/
def GatesOK (Φ : (Nat → Bool) → Prop) (n : Nat) (gs : Array Gate) : Prop :=
  ∀ id : Nat, id < gs.size → (gs[id]!).garbage = false → GOK Φ n gs[id]!

/-- The closure invariant. -/
structure CI (Φ : (Nat → Bool) → Prop) (n : Nat) (c : Closure) : Prop where
  rsize : c.repr.size = n
  repr : ReprSem Φ c.repr n
  tab : TableOK c
  gates : GatesOK Φ n c.gates

/-! ### Gate stores -/

/-- The gate store `gs'` keeps the semantic fields of the gates of `gs`. -/
structure GKeep (gs gs' : Array Gate) : Prop where
  size : gs'.size = gs.size
  lhs : ∀ id : Nat, (gs'[id]!).lhs = (gs[id]!).lhs
  tag : ∀ id : Nat, (gs'[id]!).tag = (gs[id]!).tag
  rhs : ∀ id : Nat, (gs'[id]!).rhs = (gs[id]!).rhs
  garbage : ∀ id : Nat, (gs'[id]!).garbage = (gs[id]!).garbage

theorem GKeep.refl (gs : Array Gate) : GKeep gs gs := ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem GKeep.trans {a b c : Array Gate} (h1 : GKeep a b) (h2 : GKeep b c) : GKeep a c :=
  ⟨h2.size.trans h1.size, fun id => (h2.lhs id).trans (h1.lhs id), fun id => (h2.tag id).trans (h1.tag id),
    fun id => (h2.rhs id).trans (h1.rhs id), fun id => (h2.garbage id).trans (h1.garbage id)⟩

theorem GKeep.gsem {gs gs' : Array Gate} (h : GKeep gs gs') {β : Nat → Bool} {id : Nat}
    (hg : GateSem β gs[id]!) : GateSem β gs'[id]! := by
  unfold GateSem at *; rw [h.lhs, h.tag, h.rhs]; exact hg

theorem GKeep.gok {gs gs' : Array Gate} (h : GKeep gs gs') {Φ : (Nat → Bool) → Prop} {n id : Nat}
    (hg : GOK Φ n gs[id]!) : GOK Φ n gs'[id]! :=
  ⟨fun β hβ => h.gsem (hg.1 β hβ), by rw [h.lhs]; exact hg.2.1, by rw [h.rhs]; exact hg.2.2⟩

theorem GKeep.gatesOK {gs gs' : Array Gate} (h : GKeep gs gs') {Φ : (Nat → Bool) → Prop} {n : Nat}
    (hg : GatesOK Φ n gs) : GatesOK Φ n gs' := by
  intro id hid hgb
  rw [h.size] at hid; rw [h.garbage] at hgb
  exact h.gok (hg id hid hgb)

/-- Setting a gate to a gate with the same semantic fields. -/
theorem GKeep.set (gs : Array Gate) (id : Nat) (g : Gate) (h1 : g.lhs = (gs[id]!).lhs) (h2 : g.tag = (gs[id]!).tag)
    (h3 : g.rhs = (gs[id]!).rhs) (h4 : g.garbage = (gs[id]!).garbage) : GKeep gs (gs.set! id g) := by
  refine ⟨by simp, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;> rw [getElem!_set!_ite] <;> split
  all_goals first
    | (rename_i e; rw [← e.1]; assumption)
    | rfl

/-- Setting a gate. -/
theorem GatesOK.set {Φ : (Nat → Bool) → Prop} {n : Nat} {gs : Array Gate} (h : GatesOK Φ n gs) (id : Nat) (g : Gate)
    (hg : g.garbage = false → GOK Φ n g) : GatesOK Φ n (gs.set! id g) := by
  intro j hj hgb
  rw [Array.size_set!] at hj
  rw [getElem!_set!_ite] at hgb ⊢
  split
  · rename_i e; rw [ite_eq_left e] at hgb; exact hg hgb
  · rename_i e; rw [ite_eq_right e] at hgb; exact h j hj hgb

theorem GatesOK.push {Φ : (Nat → Bool) → Prop} {n : Nat} {gs : Array Gate} (h : GatesOK Φ n gs) (g : Gate)
    (hg : g.garbage = false → GOK Φ n g) : GatesOK Φ n (gs.push g) := by
  intro j hj hgb
  rw [Array.size_push] at hj
  rw [getElem!_push_ite] at hgb ⊢
  split
  · rename_i e; rw [ite_eq_left e] at hgb; exact h j e hgb
  · rename_i e
    rw [ite_eq_right e] at hgb
    have : j = gs.size := by omega
    rw [ite_eq_left this] at hgb ⊢
    exact hg hgb

/-! ### The invariant under closure operations -/

theorem CI.of_keep {Φ : (Nat → Bool) → Prop} {n : Nat} {c c' : Closure} (h : CI Φ n c) (hr : c'.repr = c.repr)
    (ht : c'.table = c.table) (hk : GKeep c.gates c'.gates) : CI Φ n c' :=
  ⟨by rw [hr]; exact h.rsize, by rw [hr]; exact h.repr,
    fun p hp h2 => by rw [ht] at hp h2 ⊢; rw [hk.size]; exact h.tab p hp h2, hk.gatesOK h.gates⟩

theorem CI.of_eq {Φ : (Nat → Bool) → Prop} {n : Nat} {c c' : Closure} (h : CI Φ n c) (hr : c'.repr = c.repr)
    (ht : c'.table = c.table) (hg : c'.gates = c.gates) : CI Φ n c' :=
  h.of_keep hr ht (by rw [hg]; exact GKeep.refl _)

theorem putGate_gates (c : Closure) (id : Nat) (g : Gate) (h : g.indexed = (c.gates[id]!).indexed) :
    (c.putGate id g h).gates = c.gates.set! id g := rfl

theorem CI.putGate {Φ : (Nat → Bool) → Prop} {n : Nat} {c : Closure} (hc : CI Φ n c) (id : Nat) (g : Gate)
    (h : g.indexed = (c.gates[id]!).indexed) (hg : g.garbage = false → GOK Φ n g) :
    CI Φ n (c.putGate id g h) :=
  ⟨hc.rsize, hc.repr, fun p hp h2 => by
      show c.table[p]! - 2 < (c.gates.set! id g).size
      rw [Array.size_set!]; exact hc.tab p hp h2,
    hc.gates.set id g hg⟩

theorem markGateGarbage_gates (c : Closure) (id : Nat) :
    (c.markGateGarbage id).gates = c.gates.set! id { c.gates[id]! with garbage := true } := rfl

theorem CI.markGateGarbage {Φ : (Nat → Bool) → Prop} {n : Nat} {c : Closure} (hc : CI Φ n c) (id : Nat) :
    CI Φ n (c.markGateGarbage id) := by
  exact hc.putGate id { c.gates[id]! with garbage := true } rfl (fun e => absurd e (by simp))

theorem CI.connectOccurrence {Φ : (Nat → Bool) → Prop} {n : Nat} {c : Closure} (hc : CI Φ n c) (lit : Lit)
    (id : Nat) : CI Φ n (c.connectOccurrence lit id) := hc.of_eq rfl rfl rfl

theorem CI.scheduleLiteral {Φ : (Nat → Bool) → Prop} {n : Nat} {c : Closure} (hc : CI Φ n c) (lit : Lit) :
    CI Φ n (c.scheduleLiteral lit) := by
  unfold Closure.scheduleLiteral; dsimp only; split
  · exact hc
  · exact hc.of_eq rfl rfl rfl

theorem CI.dequeue {Φ : (Nat → Bool) → Prop} {n : Nat} {c : Closure} (hc : CI Φ n c) : CI Φ n c.dequeue.2 :=
  hc.of_eq rfl rfl rfl

theorem dequeue_gates (c : Closure) : c.dequeue.2.gates = c.gates := rfl
theorem dequeue_repr (c : Closure) : c.dequeue.2.repr = c.repr := rfl

theorem CI.setRepr {Φ : (Nat → Bool) → Prop} {n : Nat} {c : Closure} (hc : CI Φ n c) {l v : Lit}
    (h : v.toNat ≤ l.toNat) (hv : SameVal Φ l v) : CI Φ n (c.setRepr l.toNat v h) :=
  ⟨by rw [setRepr_repr, Array.size_set!]; exact hc.rsize, by rw [setRepr_repr]; exact hc.repr.set hv, hc.tab,
    hc.gates⟩

/-! ### The gate table -/

theorem TableOK.set {c : Closure} (h : TableOK c) {t : Array Nat} {gs : Array Gate} (hs : c.gates.size ≤ gs.size)
    (pos e : Nat) (he : 2 ≤ e → e - 2 < gs.size) (ht : t = c.table.set! pos e) :
    ∀ p : Nat, p < t.size → 2 ≤ t[p]! → t[p]! - 2 < gs.size := by
  intro p hp h2
  subst ht
  rw [Array.size_set!] at hp
  rw [getElem!_set!_ite] at h2 ⊢
  split
  · rename_i e'; rw [ite_eq_left e'] at h2; exact he h2
  · rename_i e'; rw [ite_eq_right e'] at h2; have := h p hp h2; omega

theorem resizeLoop_tab (gates : Array Gate) (old : Array Nat) (p : Nat) (nt : Array Nat) (flushed : Nat)
    (h : (nt.toList.countP (· != 0)) ≤ p ∧ old.size < nt.size) (N : Nat)
    (hn : ∀ q : Nat, q < nt.size → 2 ≤ nt[q]! → nt[q]! - 2 < N)
    (ho : ∀ q : Nat, q < old.size → 2 ≤ old[q]! → old[q]! - 2 < N) :
    ∀ q : Nat, q < (resizeLoop gates old p nt flushed h).1.size → 2 ≤ (resizeLoop gates old p nt flushed h).1[q]! →
      (resizeLoop gates old p nt flushed h).1[q]! - 2 < N := by
  rw [resizeLoop]
  split
  · rename_i hp
    dsimp only
    split
    · exact resizeLoop_tab gates old (p + 1) nt flushed _ N hn ho
    split
    · exact resizeLoop_tab gates old (p + 1) nt (flushed + 1) _ N hn ho
    · rename_i h0 h1
      refine resizeLoop_tab gates old (p + 1) _ flushed _ N ?_ ho
      intro q hq h2
      rw [Array.size_set!] at hq
      rw [getElem!_set!_ite] at h2 ⊢
      split
      · exact ho p hp (by unfold REMOVED_SLOT at h1; omega)
      · rename_i e; rw [ite_eq_right e] at h2; exact hn q hq h2
  · exact hn
termination_by old.size - p

theorem resize_tab (c : Closure) (h : TableOK c) : TableOK c.resize := by
  intro p hp h2
  exact resizeLoop_tab c.gates c.table 0 _ 0 _ c.gates.size (fun q hq h2 => by
      rw [getElem!_pos _ q hq, Array.getElem_replicate] at h2; omega) h p hp h2

theorem indexGate_fields (c : Closure) (s : Solver) (id : Nat) :
    (c.indexGate s id).1.repr = c.repr ∧ GKeep c.gates (c.indexGate s id).1.gates ∧
    (id < c.gates.size → TableOK c → TableOK (c.indexGate s id).1) := by
  have hr : (if c.isFull then c.resize else c).repr = c.repr := by split <;> rfl
  have hg : (if c.isFull then c.resize else c).gates = c.gates := by split <;> rfl
  have ht : TableOK c → TableOK (if c.isFull then c.resize else c) := by
    intro h; split
    · exact resize_tab c h
    · exact h
  unfold indexGate
  dsimp only
  split
  · rename_i pos hp
    refine ⟨hr, ?_, fun hid htc => ?_⟩
    · show GKeep c.gates ((if c.isFull then c.resize else c).gates.set! id
        { (if c.isFull then c.resize else c).gates[id]! with indexed := true })
      rw [hg]; exact GKeep.set _ _ _ rfl rfl rfl rfl
    · intro p hp' h2
      have e : ((if c.isFull then c.resize else c).gates.set! id
          { (if c.isFull then c.resize else c).gates[id]! with indexed := true }).size = c.gates.size := by
        rw [Array.size_set!, hg]
      refine Nat.lt_of_lt_of_eq ?_ e.symm
      exact TableOK.set (ht htc) (gs := c.gates) (by rw [hg]; exact Nat.le_refl _) pos (id + 2) (fun _ => by omega) rfl p hp' h2
  · exact ⟨hr, by rw [hg]; exact GKeep.refl _, fun _ => ht⟩

end Closure
end LeanKissat

namespace LeanKissat
namespace Closure
open Solver

/-! ### Removing gates from the table -/

theorem TableOK.removed {c : Closure} (h : TableOK c) {gs : Array Gate} (hs : c.gates.size ≤ gs.size) (pos : Nat) :
    ∀ p : Nat, p < (c.table.set! pos REMOVED_SLOT).size → 2 ≤ (c.table.set! pos REMOVED_SLOT)[p]! →
      (c.table.set! pos REMOVED_SLOT)[p]! - 2 < gs.size :=
  TableOK.set h hs pos REMOVED_SLOT (fun e => by unfold REMOVED_SLOT at e; omega) rfl

theorem removeGate_fields (c : Closure) (id : Nat) :
    (c.removeGate id).repr = c.repr ∧ GKeep c.gates (c.removeGate id).gates ∧
    (TableOK c → TableOK (c.removeGate id)) ∧ (c.removeGate id).occurrences = c.occurrences := by
  unfold removeGate
  dsimp only
  split
  · refine ⟨rfl, GKeep.set _ _ _ rfl rfl rfl rfl, fun h => ?_, rfl⟩
    intro p hp h2
    show _ < (c.gates.set! id _).size
    rw [Array.size_set!]
    exact TableOK.removed h (Nat.le_refl _) _ p hp h2
  · exact ⟨rfl, GKeep.refl _, fun h => h, rfl⟩

theorem lazyRemove_fields (c : Closure) (pos id : Nat) (h : c.table[pos]! = id + 2) :
    (c.lazyRemove pos id h).repr = c.repr ∧ GKeep c.gates (c.lazyRemove pos id h).gates ∧
    (TableOK c → TableOK (c.lazyRemove pos id h)) ∧ (c.lazyRemove pos id h).occurrences = c.occurrences := by
  refine ⟨rfl, GKeep.set _ _ _ rfl rfl rfl rfl, fun ht => ?_, rfl⟩
  intro p hp h2
  show _ < (c.gates.set! id _).size
  rw [Array.size_set!]
  exact TableOK.removed ht (Nat.le_refl _) _ p hp h2

/-- The facts of a lookup result: the closure keeps its semantic fields, and a found gate is a
  live gate with the tag and the literals looked for. -/
def FindOK (tag : Nat) (lits : Array Lit) (except : Option Nat) (c : Closure) (r : Option Nat × Closure) : Prop :=
  r.2.repr = c.repr ∧ GKeep c.gates r.2.gates ∧ TableOK r.2 ∧ r.2.occurrences = c.occurrences ∧
  ∀ id, r.1 = some id → id < r.2.gates.size ∧ (r.2.gates[id]!).garbage = false ∧ (r.2.gates[id]!).tag = tag ∧
    (r.2.gates[id]!).rhs = lits ∧ except ≠ some id

theorem FindOK.trans {tag : Nat} {lits : Array Lit} {except : Option Nat} {c c' : Closure} {r : Option Nat × Closure}
    (h1 : c'.repr = c.repr) (h2 : GKeep c.gates c'.gates) (h3 : c'.occurrences = c.occurrences)
    (h : FindOK tag lits except c' r) : FindOK tag lits except c r :=
  ⟨h.1.trans h1, h2.trans h.2.1, h.2.2.1, h.2.2.2.1.trans h3, h.2.2.2.2⟩

theorem findLoop_spec (tag : Nat) (hash : UInt32) (lits : Array Lit) (except : Option Nat) (start : Nat)
    (c : Closure) (k : Nat) (ht : TableOK c) :
    FindOK tag lits except c (findLoop tag hash lits except start c k) := by
  rw [findLoop]
  split
  · rename_i hk
    dsimp only
    split
    · exact ⟨rfl, GKeep.refl _, ht, rfl, fun _ e => by cases e⟩
    split
    · split
      · exact findLoop_spec tag hash lits except start c (k + 1) ht
      · exact ⟨rfl, GKeep.refl _, ht, rfl, fun _ e => by cases e⟩
    rename_i he0 he1
    split
    · obtain ⟨l1, l2, l3, l4⟩ := lazyRemove_fields c ((start + k) % c.table.size) (c.table[(start + k) % c.table.size]! - 2)
        (by unfold REMOVED_SLOT at he1; omega)
      split
      · exact FindOK.trans l1 l2 l4 (findLoop_spec tag hash lits except start _ (k + 1) (l3 ht))
      · exact ⟨l1, l2, l3 ht, l4, fun _ e => by cases e⟩
    rename_i hgb
    split
    · rename_i hm
      refine ⟨rfl, GKeep.refl _, ht, rfl, fun id e => ?_⟩
      cases e
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, matchLits, beq_iff_eq] at hm
      have hpos : (start + k) % c.table.size < c.table.size := Nat.mod_lt _ (by omega)
      have h2 : 2 ≤ c.table[(start + k) % c.table.size]! := by unfold REMOVED_SLOT at he1; omega
      exact ⟨ht _ hpos h2, by simpa using hgb, hm.2.1.1, hm.2.2, hm.1⟩
    · split
      · exact findLoop_spec tag hash lits except start c (k + 1) ht
      · exact ⟨rfl, GKeep.refl _, ht, rfl, fun _ e => by cases e⟩
  · exact ⟨rfl, GKeep.refl _, ht, rfl, fun _ e => by cases e⟩
termination_by c.table.size - k
decreasing_by
  all_goals first
    | omega
    | (simp only [lazyRemove_size] at *; omega)

/-- `find_gate` only increments a statistic of the solver. -/
theorem findGate_spec (c : Closure) (s : Solver) (tag : Nat) (hash : UInt32) (lits : Array Lit)
    (except : Option Nat) (ht : TableOK c) :
    FindOK tag lits except c ((c.findGate s tag hash lits except).1, (c.findGate s tag hash lits except).2.1) ∧
    ((c.findGate s tag hash lits except).2.2 = s ∨ (c.findGate s tag hash lits except).2.2 = INC! s congruent_matched) := by
  unfold findGate
  split
  · exact ⟨⟨rfl, GKeep.refl _, ht, rfl, fun _ e => by cases e⟩, Or.inl rfl⟩
  · dsimp only
    have h := findLoop_spec tag hash lits except (reduceHash hash c.table.size) c 0 ht
    generalize findLoop tag hash lits except (reduceHash hash c.table.size) c 0 = r at h ⊢
    obtain ⟨o, c'⟩ := r
    cases o with
    | some g => exact ⟨h, Or.inr rfl⟩
    | none => exact ⟨h, Or.inl rfl⟩

/-! ### Indexing and creating gates -/

theorem indexGate_occ (c : Closure) (s : Solver) (id : Nat) :
    (c.indexGate s id).1.occurrences = c.occurrences ∧
    ((c.indexGate s id).2 = s ∨ (c.indexGate s id).2 = { s with outOfResources := true }) := by
  have ho : (if c.isFull then c.resize else c).occurrences = c.occurrences := by split <;> rfl
  unfold indexGate
  dsimp only
  split
  · exact ⟨ho, Or.inl rfl⟩
  · exact ⟨ho, Or.inr rfl⟩

theorem connectFold_fields (rhs : List Lit) (id : Nat) (c : Closure) :
    (rhs.foldl (fun c lit => c.connectOccurrence lit id) c).repr = c.repr ∧
    (rhs.foldl (fun c lit => c.connectOccurrence lit id) c).gates = c.gates ∧
    (rhs.foldl (fun c lit => c.connectOccurrence lit id) c).table = c.table ∧
    (rhs.foldl (fun c lit => c.connectOccurrence lit id) c).entries = c.entries := by
  induction rhs generalizing c with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons x xs ih => exact ih (c.connectOccurrence x id)

theorem newGate_aux {Φ : (Nat → Bool) → Prop} {n : Nat} {c c1 : Closure} (hc : CI Φ n c) (g : Gate)
    (hg : GOK Φ n g) (e1 : c1.gates = c.gates.push g) (e2 : c1.repr = c.repr) (e3 : c1.table = c.table)
    (rhs : Array Lit) (s : Solver) :
    CI Φ n ((rhs.foldl (fun d lit => d.connectOccurrence lit c.gates.size) c1).indexGate s c.gates.size).1 ∧
    GKeep (c.gates.push g) ((rhs.foldl (fun d lit => d.connectOccurrence lit c.gates.size) c1).indexGate s c.gates.size).1.gates ∧
    (((rhs.foldl (fun d lit => d.connectOccurrence lit c.gates.size) c1).indexGate s c.gates.size).2 = s ∨
      ((rhs.foldl (fun d lit => d.connectOccurrence lit c.gates.size) c1).indexGate s c.gates.size).2 =
        { s with outOfResources := true }) := by
  have hc1 : CI Φ n c1 := by
    refine ⟨by rw [e2]; exact hc.rsize, by rw [e2]; exact hc.repr, fun p hp h2 => ?_, ?_⟩
    · rw [e3] at hp h2 ⊢; rw [e1, Array.size_push]; have := hc.tab p hp h2; omega
    · rw [e1]; exact hc.gates.push _ (fun _ => hg)
  obtain ⟨f1, f2, f3, -⟩ := connectFold_fields rhs.toList c.gates.size c1
  rw [← Array.foldl_toList]
  generalize rhs.toList.foldl (fun d lit => d.connectOccurrence lit c.gates.size) c1 = c2 at f1 f2 f3
  have hc2 : CI Φ n c2 := hc1.of_eq f1 f3 f2
  obtain ⟨i1, i2, i3⟩ := indexGate_fields c2 s c.gates.size
  have hlt : c.gates.size < c2.gates.size := by rw [f2, e1, Array.size_push]; omega
  refine ⟨⟨by rw [i1]; exact hc2.rsize, by rw [i1]; exact hc2.repr, i3 hlt hc2.tab, i2.gatesOK hc2.gates⟩,
    ?_, (indexGate_occ c2 s _).2⟩
  rw [← e1, ← f2]; exact i2

theorem inc_gates_disj {a s : Solver} (h : a = s ∨ a = { s with outOfResources := true }) :
    INC! a congruent_gates = INC! s congruent_gates ∨
      INC! a congruent_gates = INC! { s with outOfResources := true } congruent_gates := by
  rcases h with e | e <;> rw [e]
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `new_gate` adds a gate with the given fields at the end of the store. -/
theorem newGate_spec {Φ : (Nat → Bool) → Prop} {n : Nat} {c : Closure} (hc : CI Φ n c) (s : Solver) (tag : Nat)
    (hash : UInt32) (lhs : Lit) (rhs : Array Lit)
    (hg : GOK Φ n { lhs, hash, tag, garbage := false, indexed := false, rhs }) :
    (c.newGate s tag hash lhs rhs).1 = c.gates.size ∧ CI Φ n (c.newGate s tag hash lhs rhs).2.1 ∧
    GKeep (c.gates.push { lhs, hash, tag, garbage := false, indexed := false, rhs })
      (c.newGate s tag hash lhs rhs).2.1.gates ∧
    ((c.newGate s tag hash lhs rhs).2.2 = INC! s congruent_gates ∨
      (c.newGate s tag hash lhs rhs).2.2 = INC! { s with outOfResources := true } congruent_gates) := by
  unfold newGate
  dsimp only
  refine ⟨rfl, (newGate_aux hc _ hg ?e1 ?e2 ?e3 rhs s).1, (newGate_aux hc _ hg ?e1 ?e2 ?e3 rhs s).2.1,
    inc_gates_disj (newGate_aux hc _ hg ?e1 ?e2 ?e3 rhs s).2.2⟩
  all_goals rfl

/-! ### Updating gates -/

theorem CI.setGateLits {Φ : (Nat → Bool) → Prop} {n : Nat} {c : Closure} (hc : CI Φ n c) (id : Nat) (lhs : Lit)
    (tag : Nat) (rhs : Array Lit) (hg : (c.gates[id]!).garbage = false → GOK Φ n { c.gates[id]! with lhs, tag, rhs }) :
    CI Φ n (c.setGateLits id lhs tag rhs) :=
  hc.putGate id { c.gates[id]! with lhs, tag, rhs } rfl hg

theorem CI.setGateRhs {Φ : (Nat → Bool) → Prop} {n : Nat} {c : Closure} (hc : CI Φ n c) (id : Nat)
    (rhs : Array Lit) (hg : (c.gates[id]!).garbage = false → GOK Φ n { c.gates[id]! with rhs }) :
    CI Φ n (c.setGateRhs id rhs) :=
  hc.putGate id { c.gates[id]! with rhs } rfl hg

theorem setGateHash_keep (c : Closure) (id : Nat) (hash : UInt32) : GKeep c.gates (c.setGateHash id hash).gates :=
  GKeep.set _ _ _ rfl rfl rfl rfl

theorem CI.setGateHash {Φ : (Nat → Bool) → Prop} {n : Nat} {c : Closure} (hc : CI Φ n c) (id : Nat) (hash : UInt32) :
    CI Φ n (c.setGateHash id hash) :=
  hc.of_keep rfl rfl (setGateHash_keep c id hash)

theorem gates_put_self (c : Closure) (id : Nat) (g : Gate) (h : g.indexed = (c.gates[id]!).indexed)
    (hid : id < c.gates.size) : (c.putGate id g h).gates[id]! = g := by
  rw [putGate_gates]; exact Array.getElem!_set!_self _ _ _ hid

theorem gates_put_ne (c : Closure) (id j : Nat) (g : Gate) (h : g.indexed = (c.gates[id]!).indexed)
    (hj : id ≠ j) : (c.putGate id g h).gates[j]! = c.gates[j]! := by
  rw [putGate_gates]; exact Array.getElem!_set!_ne _ _ _ _ hj

theorem putGate_size (c : Closure) (id : Nat) (g : Gate) (h : g.indexed = (c.gates[id]!).indexed) :
    (c.putGate id g h).gates.size = c.gates.size := by
  rw [putGate_gates, Array.size_set!]

theorem putIndex_fields (c : Closure) (s : Solver) (id : Nat) (g : Gate) (h : g.indexed = (c.gates[id]!).indexed)
    (e1 : g.lhs = (c.gates[id]!).lhs) (e2 : g.tag = (c.gates[id]!).tag) (e3 : g.rhs = (c.gates[id]!).rhs)
    (e4 : g.garbage = (c.gates[id]!).garbage) :
    ((c.putGate id g h).indexGate s id).1.repr = c.repr ∧ GKeep c.gates ((c.putGate id g h).indexGate s id).1.gates ∧
    (id < c.gates.size → TableOK c → TableOK ((c.putGate id g h).indexGate s id).1) ∧
    ((c.putGate id g h).indexGate s id).1.occurrences = c.occurrences ∧
    (((c.putGate id g h).indexGate s id).2 = s ∨ ((c.putGate id g h).indexGate s id).2 = { s with outOfResources := true }) := by
  obtain ⟨i1, i2, i3⟩ := indexGate_fields (c.putGate id g h) s id
  obtain ⟨o1, o2⟩ := indexGate_occ (c.putGate id g h) s id
  have k : GKeep c.gates (c.putGate id g h).gates := GKeep.set _ _ _ e1 e2 e3 e4
  refine ⟨i1, k.trans i2, fun hid ht => i3 (by rw [k.size]; exact hid) ?_, o1, o2⟩
  intro p hp h2
  show _ < (c.gates.set! id g).size
  rw [Array.size_set!]; exact ht p hp h2

/-- `remove_gate`, a new hash and `index_gate` keep the semantic fields of the gates. -/
theorem reindexGate_fields (c : Closure) (s : Solver) (id : Nat) (hash : UInt32) :
    (c.reindexGate s id hash).1.repr = c.repr ∧ GKeep c.gates (c.reindexGate s id hash).1.gates ∧
    (id < c.gates.size → TableOK c → TableOK (c.reindexGate s id hash).1) ∧
    (c.reindexGate s id hash).1.occurrences = c.occurrences ∧
    ((c.reindexGate s id hash).2 = s ∨ (c.reindexGate s id hash).2 = { s with outOfResources := true }) := by
  unfold reindexGate
  dsimp only
  obtain ⟨r1, r2, r3, r4⟩ := removeGate_fields c id
  obtain ⟨p1, p2, p3, p4, p5⟩ := putIndex_fields (c.removeGate id) s id { (c.removeGate id).gates[id]! with hash } rfl
    rfl rfl rfl rfl
  exact ⟨p1.trans r1, r2.trans p2, fun hid ht => p3 (by rw [r2.size]; exact hid) (r3 ht), p4.trans r4, p5⟩

theorem CI.reindexGate {Φ : (Nat → Bool) → Prop} {n : Nat} {c : Closure} (hc : CI Φ n c) (s : Solver) (id : Nat)
    (hash : UInt32) (hid : id < c.gates.size) : CI Φ n (c.reindexGate s id hash).1 := by
  obtain ⟨r1, r2, r3, -, -⟩ := reindexGate_fields c s id hash
  exact ⟨by rw [r1]; exact hc.rsize, by rw [r1]; exact hc.repr, r3 hid hc.tab, r2.gatesOK hc.gates⟩

theorem CI.finishGate {Φ : (Nat → Bool) → Prop} {n : Nat} {c : Closure} (hc : CI Φ n c) (s : Solver) (id : Nat)
    (garbage : Bool) : CI Φ n (c.finishGate s id garbage) := by
  unfold Closure.finishGate; split
  · exact hc.markGateGarbage id
  · exact hc

end Closure
end LeanKissat
