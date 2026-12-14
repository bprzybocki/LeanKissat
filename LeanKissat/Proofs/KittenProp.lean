import LeanKissat.Proofs.KittenAssignInv

/-!
# Kitten proofs: propagation keeps the structural invariant

During `propagate_literal` the watches of the false literal `not_lit` are detached; the
invariant is stated for the virtual watch lists (`vwl`) in which the list of `not_lit` consists
of the kept watches `ws[0, q)` and the unprocessed watches `ws[p, size)`.
-/

namespace LeanKissat
namespace Kitten

/-! ### Lists of watches -/

section Lists
variable {α : Type} [Inhabited α]

theorem toList_set_take (ws : Array α) {q : Nat} (x : α) (hq : q < ws.size) :
    (ws.set! q x).toList.take q = ws.toList.take q := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_take, Array.getElem_toList]
    simp only [List.length_take, Array.length_toList, Array.size_set!] at h1
    rw [← getElem!_pos (ws.set! q x) i (by simp; omega), ← getElem!_pos ws i (by omega),
      gs_ne ws x (by omega)]

theorem toList_set_take_succ (ws : Array α) {q : Nat} (x : α) (hq : q < ws.size) :
    (ws.set! q x).toList.take (q + 1) = ws.toList.take q ++ [x] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_take, Array.length_toList, Array.size_set!] at h1
    simp only [List.getElem_take, Array.getElem_toList]
    rw [← getElem!_pos (ws.set! q x) i (by simp; omega)]
    by_cases hi : i < q
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take, Array.getElem_toList,
        ← getElem!_pos ws i (by omega), gs_ne ws x (by omega)]
    · have : i = q := by omega
      subst this
      rw [List.getElem_append_right (by simp; omega), gs_self ws i x hq]
      simp

theorem toList_set_drop (ws : Array α) {q p : Nat} (x : α) (hqp : q < p) :
    (ws.set! q x).toList.drop p = ws.toList.drop p := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_drop, Array.getElem_toList]
    simp only [List.length_drop, Array.length_toList, Array.size_set!] at h1
    rw [← getElem!_pos (ws.set! q x) (p + i) (by simp; omega), ← getElem!_pos ws (p + i) (by omega),
      gs_ne ws x (by omega)]

omit [Inhabited α] in
theorem toList_drop_cons (ws : Array α) {p : Nat} (hp : p < ws.size) :
    ws.toList.drop p = ws[p] :: ws.toList.drop (p + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

/-- The virtual watch list after keeping the watch at `p` (written to `q`). -/
theorem vlist_keep (ws : Array α) {p q : Nat} (hq : q ≤ p) (hp : p < ws.size) :
    (ws.set! q ws[p]).toList.take (q + 1) ++ (ws.set! q ws[p]).toList.drop (p + 1) =
      ws.toList.take q ++ ws.toList.drop p := by
  rw [toList_set_take_succ ws _ (by omega), toList_set_drop ws _ (by omega),
    toList_drop_cons ws hp]
  simp

/-- The virtual watch list after replacing the watch at `p` by `x`. -/
theorem vlist_replace (ws : Array α) {p q : Nat} (x y : α) (hq : q ≤ p) (hp : p < ws.size) :
    ((ws.set! q y).set! q x).toList.take (q + 1) ++ ((ws.set! q y).set! q x).toList.drop (p + 1) =
      ws.toList.take q ++ x :: ws.toList.drop (p + 1) := by
  rw [toList_set_take_succ _ _ (by simp; omega), toList_set_drop _ _ (by omega),
    toList_set_take _ _ (by omega), toList_set_drop _ _ (by omega)]
  simp

/-- The virtual watch list after dropping the watch at `p`. -/
theorem vlist_drop (ws : Array α) {p q : Nat} (y : α) (hq : q ≤ p) (hp : p < ws.size) :
    (ws.set! q y).toList.take q ++ (ws.set! q y).toList.drop (p + 1) =
      ws.toList.take q ++ ws.toList.drop (p + 1) := by
  rw [toList_set_take _ _ (by omega), toList_set_drop _ _ (by omega)]

omit [Inhabited α] in
theorem mem_vlist (ws : Array α) {p q : Nat} (hp : p < ws.size) :
    ws[p] ∈ ws.toList.take q ++ ws.toList.drop p := by
  rw [toList_drop_cons ws hp]; simp

end Lists

/-! ### The search for a replacement -/

theorem findReplacement_spec (k : Kitten) (c : Nat) (i n : Nat) (repl : UInt32) (v : Int8)
    (hv : v < 0) :
    let r := k.findReplacement c i n repl v
    (0 ≤ r.2.2 ∧ i ≤ r.1 ∧ r.1 < n ∧ r.2.1 = k.klit c r.1 ∧ r.2.2 = k.values[r.2.1.toNat]!) ∨
      (r.2.2 < 0 ∧ ∀ j, i ≤ j → j < n → k.values[(k.klit c j).toNat]! < 0) := by
  induction hn : n - i generalizing i repl v with
  | zero =>
    rw [findReplacement, ite_eq_right (by omega)]
    exact Or.inr ⟨hv, fun j h1 h2 => by omega⟩
  | succ m ih =>
    rw [findReplacement, ite_eq_left (by omega)]
    dsimp only
    split
    · rename_i hge
      exact Or.inl ⟨hge, Nat.le_refl _, by omega, rfl, rfl⟩
    · rename_i hlt
      have hlt' : k.values[(k.klit c i).toNat]! < 0 := Int8.not_le.mp hlt
      rcases ih (i + 1) (k.klit c i) k.values[(k.klit c i).toNat]! hlt' (by omega) with
        ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by omega, h3, h4, h5⟩
      · refine Or.inr ⟨h1, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = i
        · subst hj; exact hlt'
        · exact h2 j (by omega) hj2

/-! ### Moving a watch -/

/-- The arena after `moveWatch`. -/
def mvA (A : Array UInt32) (c : Nat) (other replacement notLit : UInt32) (r : Nat) : Array UInt32 :=
  ((A.set! (c + 3) other).set! (c + 4) replacement).set! (c + 3 + r) notLit

theorem moveWatch_klauses (k : Kitten) (c : Nat) (other replacement notLit : UInt32) (r : Nat) :
    (k.moveWatch c other replacement notLit r).klauses = mvA k.klauses c other replacement notLit r :=
  rfl

section Move
variable {ant : Bool} {A : Array UInt32} {c : Nat} {other replacement notLit : UInt32} {r : Nat}

theorem mvA_starts (hp : Parse ant A 0 (starts ant A 0)) (hc : IsCl ant A c) (hr : 2 ≤ r)
    (hrs : r < csize A c) :
    starts ant (mvA A c other replacement notLit r) 0 = starts ant A 0 ∧
      ∀ d, IsCl ant A d → csize (mvA A c other replacement notLit r) d = csize A d := by
  unfold mvA
  have e0 : c + 3 = c + 3 + 0 := rfl
  have e1 : c + 4 = c + 3 + 1 := rfl
  have s1 := starts_set_lit hp other hc (j := 0) (by omega)
  rw [← e0] at s1
  have hp1 : Parse ant (A.set! (c + 3) other) 0 (starts ant (A.set! (c + 3) other) 0) := by
    rw [s1]; exact (hp.frame (by simp) (fun d hd => by
      have := lit_ne_header hp hc hd (j := 0) (by omega)
      exact nextK_congr (gs_ne A other (by omega)) (gs_ne A other (by omega)) (gs_ne A other (by omega))))
  have hc1 : IsCl ant (A.set! (c + 3) other) c := by unfold IsCl; rw [s1]; exact hc
  have cs1 : ∀ d, IsCl ant A d → csize (A.set! (c + 3) other) d = csize A d := fun d hd => by
    have := csize_set_lit hp other hc hd (j := 0) (by omega); rwa [← e0] at this
  have s2 := starts_set_lit hp1 replacement hc1 (j := 1) (by rw [cs1 c hc]; omega)
  rw [← e1] at s2
  have hp2 : Parse ant ((A.set! (c + 3) other).set! (c + 4) replacement) 0
      (starts ant ((A.set! (c + 3) other).set! (c + 4) replacement) 0) := by
    rw [s2]; exact (hp1.frame (by simp) (fun d hd => by
      have := lit_ne_header hp1 hc1 hd (j := 1) (by rw [cs1 c hc]; omega)
      exact nextK_congr (gs_ne _ replacement (by omega)) (gs_ne _ replacement (by omega))
        (gs_ne _ replacement (by omega))))
  have hc2 : IsCl ant ((A.set! (c + 3) other).set! (c + 4) replacement) c := by
    unfold IsCl; rw [s2]; exact hc1
  have cs2 : ∀ d, IsCl ant A d →
      csize ((A.set! (c + 3) other).set! (c + 4) replacement) d = csize A d := fun d hd => by
    have hd1 : IsCl ant (A.set! (c + 3) other) d := by unfold IsCl; rw [s1]; exact hd
    have := csize_set_lit hp1 replacement hc1 hd1 (j := 1) (by rw [cs1 c hc]; omega)
    rw [← e1] at this; rw [this, cs1 d hd]
  have s3 := starts_set_lit hp2 notLit hc2 (j := r) (by rw [cs2 c hc]; omega)
  refine ⟨by rw [s3, s2, s1], fun d hd => ?_⟩
  have hd2 : IsCl ant ((A.set! (c + 3) other).set! (c + 4) replacement) d := by
    unfold IsCl; rw [s2, s1]; exact hd
  rw [csize_set_lit hp2 notLit hc2 hd2 (by rw [cs2 c hc]; omega), cs2 d hd]

theorem mvA_get_ne (_hp : Parse ant A 0 (starts ant A 0)) (_hc : IsCl ant A c) (_hr : 2 ≤ r)
    (_hrs : r < csize A c) {x : Nat} (hx0 : x ≠ c + 3) (hx1 : x ≠ c + 4) (hxr : x ≠ c + 3 + r) :
    (mvA A c other replacement notLit r)[x]! = A[x]! := by
  unfold mvA
  rw [gs_ne _ _ (Ne.symm hxr), gs_ne _ _ (Ne.symm hx1), gs_ne _ _ (Ne.symm hx0)]

theorem mvA_clit (hp : Parse ant A 0 (starts ant A 0)) (hc : IsCl ant A c) (hr : 2 ≤ r)
    (hrs : r < csize A c) {d i : Nat} (hd : IsCl ant A d) (hi : i < csize A d) :
    clit (mvA A c other replacement notLit r) d i =
      if d = c ∧ i = r then notLit.toNat else if d = c ∧ i = 1 then replacement.toNat
      else if d = c ∧ i = 0 then other.toNat else clit A d i := by
  have bc := IsCl.bounds hp hc
  unfold clit mvA
  by_cases hdc : d = c
  · subst hdc
    by_cases h1 : i = r
    · subst h1; rw [gs_self _ _ _ (by simp; omega)]; simp
    · rw [gs_ne _ _ (by omega)]
      by_cases h2 : i = 1
      · subst h2; rw [gs_self _ _ _ (by simp; omega)]; simp [h1]
      · rw [gs_ne _ _ (by omega)]
        by_cases h3 : i = 0
        · subst h3; rw [gs_self _ _ _ (by omega)]; simp [h1, h2]
        · rw [gs_ne _ _ (by omega)]; simp [h1, h2, h3]
  · have hne : ∀ j, j < csize A c → d + 3 + i ≠ c + 3 + j := fun j hj e =>
      hdc (lit_ne_lit hp hd hc hi hj e).1
    rw [gs_ne _ _ (Ne.symm (hne r hrs)), gs_ne _ _ (Ne.symm (hne 1 (by omega))),
      gs_ne _ _ (Ne.symm (hne 0 (by omega)))]
    simp [hdc]

/-- `moveWatch` permutes the literals of clause `c`: `σ` maps new positions to old ones and
  `τ` old positions to new ones. -/
theorem mvA_perm (hp : Parse ant A 0 (starts ant A 0)) (hc : IsCl ant A c) (hr : 2 ≤ r)
    (hrs : r < csize A c) (hrep : replacement.toNat = clit A c r)
    (hw : (notLit.toNat = clit A c 0 ∧ other.toNat = clit A c 1) ∨
      (notLit.toNat = clit A c 1 ∧ other.toNat = clit A c 0)) :
    ∃ σ τ : Nat → Nat, (∀ i, i < csize A c → σ i < csize A c ∧ τ i < csize A c ∧ τ (σ i) = i ∧
        σ (τ i) = i) ∧
      ∀ i, i < csize A c → clit (mvA A c other replacement notLit r) c i = clit A c (σ i) := by
  have hcl := fun i (hi : i < csize A c) => mvA_clit (other := other) (replacement := replacement)
    (notLit := notLit) hp hc hr hrs hc hi
  rcases hw with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · -- notLit at 0, other at 1: σ 0 = 1, σ 1 = r, σ r = 0
    refine ⟨fun i => if i = 0 then 1 else if i = 1 then r else if i = r then 0 else i,
      fun i => if i = 1 then 0 else if i = r then 1 else if i = 0 then r else i, ?_, ?_⟩
    · intro i hi
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> omega
    · intro i hi
      rw [hcl i hi]
      dsimp only
      simp only [true_and]
      repeat' split
      all_goals omega
  · -- notLit at 1, other at 0: σ 0 = 0, σ 1 = r, σ r = 1
    refine ⟨fun i => if i = 1 then r else if i = r then 1 else i,
      fun i => if i = 1 then r else if i = r then 1 else i, ?_, ?_⟩
    · intro i hi
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> omega
    · intro i hi
      rw [hcl i hi]
      dsimp only
      simp only [true_and]
      repeat' split
      all_goals first | omega | (subst_vars; first | exact h0 | exact h1)

end Move

/-! ### The structural invariant under a watch move -/

/-- The watch lists with the list of `nl` replaced by `V`. -/
def vwl (k : Kitten) (nl : Nat) (V : List Katch) (l : Nat) : List Katch :=
  if l = nl then V else wlOf k l

theorem moveWatch_watchKlause_eq (k : Kitten) (c : Nat) (other replacement notLit : UInt32) (r : Nat)
    (ref : UInt32) :
    (k.moveWatch c other replacement notLit r).watchKlause replacement ref =
      { k with klauses := mvA k.klauses c other replacement notLit r,
               watches := k.watches.modify replacement.toNat
                 (·.push (katchOf (mvA k.klauses c other replacement notLit r) replacement ref.toNat ref)) } := by
  unfold watchKlause; rw [watchKlauseOf_eq]; rfl

theorem wlOf_modify (k : Kitten) (W : Array (Array Katch)) (i : Nat) (x : Katch) (hi : i < k.watches.size)
    (hW : W = k.watches.modify i (·.push x)) (l : Nat) :
    (W[l]!).toList = if l = i then wlOf k l ++ [x] else wlOf k l := by
  subst hW
  rw [gmodify]
  unfold wlOf
  by_cases e : l = i
  · subst e; simp [hi]
  · simp [Ne.symm e, e]

theorem nodup_map_mid {α β : Type} (f : α → β) {V1 V2 : List α} {w : α}
    (h : ((V1 ++ w :: V2).map f).Nodup) : ((V1 ++ V2).map f).Nodup ∧ ∀ y ∈ V1 ++ V2, f y ≠ f w := by
  simp only [List.map_append, List.map_cons] at h
  rw [List.nodup_append] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [List.nodup_cons] at h2
  refine ⟨?_, ?_⟩
  · simp only [List.map_append]
    rw [List.nodup_append]
    exact ⟨h1, h2.2, fun a ha b hb => h3 a ha b (List.mem_cons_of_mem _ hb)⟩
  · intro y hy e
    rcases List.mem_append.mp hy with hy | hy
    · exact h3 (f y) (List.mem_map_of_mem hy) (f w) (List.mem_cons_self ..) e
    · exact h2.1 (e ▸ List.mem_map_of_mem hy)

theorem KSb.move {k : Kitten} {nl : UInt32} {V1 V2 : List Katch} {w : Katch}
    (h : KSb k (vwl k nl.toNat (V1 ++ w :: V2))) {r : Nat} {other replacement : UInt32}
    (hc : IsClK k w.ref.toNat) (h3 : 3 ≤ csize k.klauses w.ref.toNat) (hr : 2 ≤ r)
    (hrs : r < csize k.klauses w.ref.toNat)
    (hrep : replacement.toNat = clit k.klauses w.ref.toNat r)
    (hw : (nl.toNat = clit k.klauses w.ref.toNat 0 ∧ other.toNat = clit k.klauses w.ref.toNat 1) ∨
      (nl.toNat = clit k.klauses w.ref.toNat 1 ∧ other.toNat = clit k.klauses w.ref.toNat 0)) :
    let k' := (k.moveWatch w.ref.toNat other replacement nl r).watchKlause replacement w.ref
    KSb k' (vwl k' nl.toNat (V1 ++ V2)) ∧ wlOf k' nl.toNat = wlOf k nl.toNat := by
  intro k'
  have hp := h.arena.parse
  have hk' := moveWatch_watchKlause_eq k w.ref.toNat other replacement nl r w.ref
  simp only [k']
  rw [hk']
  clear hk'
  generalize hc0 : w.ref.toNat = c at *
  generalize hA' : mvA k.klauses c other replacement nl r = A'
  obtain ⟨hst, hcs⟩ := mvA_starts (other := other) (replacement := replacement) (notLit := nl) hp hc hr hrs
  rw [hA'] at hst hcs
  have hcl : ∀ d, IsCl k.antecedents A' d ↔ IsClK k d := fun d => by
    unfold IsCl; rw [hst]; exact Iff.rfl
  have hclit : ∀ {d i : Nat}, IsClK k d → i < csize k.klauses d → clit A' d i =
      (if d = c ∧ i = r then nl.toNat else if d = c ∧ i = 1 then replacement.toNat
        else if d = c ∧ i = 0 then other.toNat else clit k.klauses d i) := by
    intro d i hd hi; rw [← hA']; exact mvA_clit hp hc hr hrs hd hi
  obtain ⟨σ, τ, hστ, hσ⟩ := mvA_perm (other := other) (replacement := replacement) (notLit := nl)
    hp hc hr hrs hrep hw
  rw [hA'] at hσ
  -- literal facts of clause c
  have hd01 : clit k.klauses c 0 ≠ clit k.klauses c 1 := fun e =>
    h.arena.distinct c hc 0 1 (by omega) (by omega) (by omega) (by rw [e])
  have hrne : ∀ j, j < 2 → clit k.klauses c r ≠ clit k.klauses c j := fun j hj e =>
    h.arena.distinct c hc r j hrs (by omega) (by omega) (by rw [e])
  have hrepnl : replacement.toNat ≠ nl.toNat := by
    rw [hrep]; rcases hw with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact hrne 0 (by omega)
    · exact hrne 1 (by omega)
  have hrepo : replacement.toNat ≠ other.toNat := by
    rw [hrep]; rcases hw with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact hrne 1 (by omega)
    · exact hrne 0 (by omega)
  have honl : other.toNat ≠ nl.toNat := by
    rcases hw with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact Ne.symm hd01
    · exact hd01
  have hc0' : clit A' c 0 = other.toNat := by
    rw [hclit hc (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hc1' : clit A' c 1 = replacement.toNat := by
    rw [hclit hc (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hinc : ∀ x, InCl A' c x ↔ InCl k.klauses c x := by
    intro x; constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hcs c hc] at hi
      exact ⟨σ i, (hστ i hi).1, (hσ i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨τ i, by rw [hcs c hc]; exact (hστ i hi).2.1, ?_⟩
      rw [hσ (τ i) (hστ i hi).2.1, (hστ i hi).2.2.2]
  have hext : ∀ d, IsClK k d → d ≠ c → ∀ i, i < csize k.klauses d → clit A' d i = clit k.klauses d i :=
    fun d hd hdc i hi => by rw [hclit hd hi]; simp [hdc]
  -- watch transfer for other clauses
  have hok_ne : ∀ l (x : Katch), WatchOK k.antecedents k.klauses l x → x.ref.toNat ≠ c →
      WatchOK k.antecedents A' l x := by
    intro l x hx hne
    refine ⟨(hcl _).mpr hx.cl, by rw [hcs _ hx.cl]; exact hx.two, ?_, ?_, hx.blit_ne,
      by rw [hcs _ hx.cl]; exact hx.binary⟩
    · rw [hext _ hx.cl hne 0 (by have := hx.two; omega), hext _ hx.cl hne 1 (by have := hx.two; omega)]
      exact hx.pos
    · obtain ⟨i, hi, e⟩ := hx.blit
      exact ⟨i, by rw [hcs _ hx.cl]; exact hi, by rw [hext _ hx.cl hne i hi]; exact e⟩
  -- watches of c with a literal other than nl are watches of other
  have hok_c : ∀ l (x : Katch), WatchOK k.antecedents k.klauses l x → x.ref.toNat = c →
      l ≠ nl.toNat → l = other.toNat ∧ WatchOK k.antecedents A' l x := by
    intro l x hx he hl
    have hlo : l = other.toNat := by
      have := hx.pos; rw [he] at this
      rcases hw with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases this with e | e <;> rw [e] at hl ⊢ <;>
        omega
    refine ⟨hlo, ?_⟩
    have hb := hx.blit
    have h2 := hx.two
    have hbin := hx.binary
    rw [he] at hb h2 hbin
    refine ⟨by rw [he]; exact (hcl _).mpr hc, by rw [he, hcs c hc]; exact h2, ?_,
      by rw [he]; exact (hinc _).mpr hb, hx.blit_ne, by rw [he, hcs c hc]; exact hbin⟩
    rw [he, hc0', hlo]; exact Or.inl rfl
  -- the new watch
  have hnew : WatchOK k.antecedents A' replacement.toNat (katchOf A' replacement c w.ref) := by
    have hb : (katchOf A' replacement c w.ref).blit.toNat = other.toNat := by
      unfold katchOf; dsimp only
      rw [UInt32.toNat_xor, UInt32.toNat_xor]
      have e0 : A'[c + 3]!.toNat = other.toNat := hc0'
      have e1 : A'[c + 3 + 1]!.toNat = replacement.toNat := hc1'
      rw [e0, e1, nxor_cancel_right]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold katchOf; dsimp only; rw [hc0]; exact (hcl _).mpr hc
    · unfold katchOf; dsimp only; rw [hc0, hcs c hc]; omega
    · unfold katchOf; dsimp only; rw [hc0, hc1']; exact Or.inr rfl
    · rw [hb]; refine ⟨0, ?_, ?_⟩
      · unfold katchOf; dsimp only; rw [hc0, hcs c hc]; omega
      · unfold katchOf; dsimp only; rw [hc0, hc0']
    · rw [hb]; exact Ne.symm hrepo
    · unfold katchOf; dsimp only; rw [hc0, hcs c hc]
      have hc2 : csize A' c = csize k.klauses c := hcs c hc
      constructor
      · intro e
        have e2 : A'[c + 1]! = 2 := by simpa using e
        have : csize A' c = 2 := by unfold csize; rw [e2]; rfl
        omega
      · intro e; omega
  -- the new watch lists
  have hrl : replacement.toNat < k.watches.size := by
    have := h.arena.lit_lt c hc r hrs; have := h.lits_le; have := h.watches_size; omega
  generalize hW' : k.watches.modify replacement.toNat (·.push (katchOf A' replacement c w.ref)) = W'
  have hW := fun l => wlOf_modify k W' replacement.toNat (katchOf A' replacement c w.ref) hrl hW'.symm l
  have hW's : W'.size = k.watches.size := by rw [← hW']; simp
  have hwl' : ∀ l, vwl { k with klauses := A', watches := W' } nl.toNat (V1 ++ V2) l =
      if l = nl.toNat then V1 ++ V2 else if l = replacement.toNat then
        wlOf k l ++ [katchOf A' replacement c w.ref] else wlOf k l := by
    intro l; unfold vwl; split
    · rfl
    · exact hW l
  have hvold : ∀ l, l ≠ nl.toNat → vwl k nl.toNat (V1 ++ w :: V2) l = wlOf k l := by
    intro l hl; unfold vwl; rw [ite_eq_right hl]
  have hvnl : vwl k nl.toNat (V1 ++ w :: V2) nl.toNat = V1 ++ w :: V2 := by
    unfold vwl; rw [ite_eq_left rfl]
  have hnd := nodup_map_mid (fun x : Katch => x.ref) (hvnl ▸ h.watch.nodup nl.toNat)
  have href_ne : ∀ x ∈ V1 ++ V2, x.ref.toNat ≠ c := by
    intro x hx e
    apply hnd.2 x hx
    exact UInt32.toNat_inj.mp (by rw [e, hc0])
  have hinV : ∀ x ∈ V1 ++ V2, x ∈ V1 ++ w :: V2 := by
    intro x hx; rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  have hrepc : ∀ x ∈ wlOf k replacement.toNat, x.ref.toNat ≠ c := by
    intro x hx e
    have hx' := h.watch.ok replacement.toNat x (by rw [hvold _ hrepnl]; exact hx)
    exact hrepo (hok_c _ x hx' e hrepnl).1
  have hp' : Parse k.antecedents A' 0 (starts k.antecedents A' 0) := by
    rw [hst]
    refine hp.frame (by rw [← hA']; simp [mvA]) (fun d hd => ?_)
    have := lit_ne_header hp hc hd (j := 0) (by omega)
    have := lit_ne_header hp hc hd (j := 1) (by omega)
    have := lit_ne_header hp hc hd (j := r) hrs
    rw [← hA']
    exact nextK_congr (mvA_get_ne hp hc hr hrs (by omega) (by omega) (by omega))
      (mvA_get_ne hp hc hr hrs (by omega) (by omega) (by omega))
      (mvA_get_ne hp hc hr hrs (by omega) (by omega) (by omega))
  have hhead : ∀ d, IsClK k d → A'[d + 2]! = k.klauses[d + 2]! := by
    intro d hd
    have := lit_ne_header hp hc hd (j := 0) (by omega)
    have := lit_ne_header hp hc hd (j := 1) (by omega)
    have := lit_ne_header hp hc hd (j := r) hrs
    rw [← hA']; exact mvA_get_ne hp hc hr hrs (by omega) (by omega) (by omega)
  have hsize : A'.size = k.klauses.size := by rw [← hA']; simp [mvA]
  refine ⟨?_, ?_⟩
  · refine { h with
      watches_size := hW's.trans h.watches_size
      arena := ?_
      watch := ?_
      units := ?_
      learned := ?_
      endOrig := ?_
      inc := ?_
      failing := ?_ }
    · show ArenaP k.antecedents A' k.lits
      refine ⟨hp', fun d hd => h.arena.ref_lt d ((hcl d).mp hd), ?_, ?_⟩
      · intro d hd i hi
        have hd' := (hcl d).mp hd
        rw [hcs d hd'] at hi
        by_cases hdc : d = c
        · subst hdc; rw [hσ i hi]; exact h.arena.lit_lt d hd' _ (hστ i hi).1
        · rw [hext d hd' hdc i hi]; exact h.arena.lit_lt d hd' i hi
      · intro d hd i j hi hj hij
        have hd' := (hcl d).mp hd
        rw [hcs d hd'] at hi hj
        by_cases hdc : d = c
        · subst hdc; rw [hσ i hi, hσ j hj]
          refine h.arena.distinct d hd' _ _ (hστ i hi).1 (hστ j hj).1 (fun e => hij ?_)
          rw [← (hστ i hi).2.2.1, ← (hστ j hj).2.2.1, e]
        · rw [hext d hd' hdc i hi, hext d hd' hdc j hj]
          exact h.arena.distinct d hd' i j hi hj hij
    · show WatchP k.antecedents A' _
      refine ⟨?_, ?_, ?_⟩
      · intro l x hx
        rw [hwl'] at hx
        split at hx
        · rename_i hl; subst hl
          have hx' := h.watch.ok nl.toNat x (by rw [hvnl]; exact hinV x hx)
          exact hok_ne _ x hx' (href_ne x hx)
        · rename_i hl
          split at hx
          · rename_i hlr; subst hlr
            rcases List.mem_append.mp hx with hx | hx
            · exact hok_ne _ x (h.watch.ok _ x (by rw [hvold _ hl]; exact hx)) (hrepc x hx)
            · simp at hx; subst hx; exact hnew
          · rename_i hlr
            have hx' := h.watch.ok l x (by rw [hvold _ hl]; exact hx)
            by_cases e : x.ref.toNat = c
            · exact (hok_c l x hx' e hl).2
            · exact hok_ne l x hx' e
      · intro l
        rw [hwl']
        split
        · exact hnd.1
        · rename_i hl
          split
          · rename_i hlr; subst hlr
            have h1 := h.watch.nodup replacement.toNat
            rw [hvold _ hl] at h1
            simp only [List.map_append, List.map_cons, List.map_nil]
            rw [List.nodup_append]
            refine ⟨h1, by simp, ?_⟩
            intro a ha b hb e
            simp at hb; subst hb
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
            apply hrepc x hx
            unfold katchOf at e; dsimp only at e
            rw [e, hc0]
          · have h1 := h.watch.nodup l; rwa [hvold _ hl] at h1
      · intro d hd h2
        have hd' := (hcl d).mp hd
        rw [hcs d hd'] at h2
        have hmono : ∀ l, ∀ x ∈ vwl k nl.toNat (V1 ++ w :: V2) l, x.ref.toNat ≠ c →
            x ∈ vwl { k with klauses := A', watches := W' } nl.toNat (V1 ++ V2) l := by
          intro l x hx hxc
          rw [hwl']
          split
          · rename_i hl; subst hl; rw [hvnl] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact List.mem_append_left _ hx
            · rcases List.mem_cons.mp hx with hx | hx
              · subst hx; exact absurd hc0 hxc
              · exact List.mem_append_right _ hx
          · rename_i hl
            rw [hvold _ hl] at hx
            split
            · exact List.mem_append_left _ hx
            · exact hx
        by_cases hdc : d = c
        · subst hdc
          rw [hc0', hc1']
          obtain ⟨⟨x0, m0, r0⟩, ⟨x1, m1, r1⟩⟩ := h.watch.complete d hd' (by omega)
          refine ⟨?_, ⟨katchOf A' replacement d w.ref, ?_, by unfold katchOf; exact hc0⟩⟩
          · have hother : ∃ x ∈ vwl k nl.toNat (V1 ++ w :: V2) other.toNat, x.ref.toNat = d := by
              rcases hw with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
              · exact ⟨x1, m1, r1⟩
              · exact ⟨x0, m0, r0⟩
            obtain ⟨x, hx, hxr⟩ := hother
            refine ⟨x, ?_, hxr⟩
            rw [hwl', ite_eq_right honl, ite_eq_right (Ne.symm hrepo)]
            rw [hvold _ honl] at hx; exact hx
          · rw [hwl', ite_eq_right hrepnl, ite_eq_left rfl]; simp
        · obtain ⟨⟨x0, m0, r0⟩, ⟨x1, m1, r1⟩⟩ := h.watch.complete d hd' h2
          rw [hext d hd' hdc 0 (by omega), hext d hd' hdc 1 (by omega)]
          exact ⟨⟨x0, hmono _ x0 m0 (by rw [r0]; exact hdc), r0⟩,
            ⟨x1, hmono _ x1 m1 (by rw [r1]; exact hdc), r1⟩⟩
    · show UnitsP k.antecedents A' k.units.toList
      refine ⟨fun u hu => ?_, fun d hd h1 => ?_⟩
      · obtain ⟨m1, m2⟩ := h.units.mem u hu
        exact ⟨(hcl _).mpr m1, (hcs _ m1).trans m2⟩
      · have hd' := (hcl d).mp hd
        exact h.units.complete d hd' ((hcs d hd').symm.trans h1)
    · intro hl d hd
      have hd' := (hcl d).mp hd
      show (A'[d + 2]! &&& LEARNED_FLAG != 0) = false
      rw [hhead d hd']; exact h.learned hl d hd'
    · show IsCl k.antecedents A' k.endOriginalRef ∨ k.endOriginalRef = A'.size
      rw [hsize]
      rcases h.endOrig with e | e
      · exact Or.inl ((hcl _).mpr e)
      · exact Or.inr e
    · show k.inconsistent = INVALID ∨ IsCl k.antecedents A' k.inconsistent.toNat
      rcases h.inc with e | e
      · exact Or.inl e
      · exact Or.inr ((hcl _).mpr e)
    · show k.failing = INVALID ∨ (_ ∧ _ ∧ (_ → IsCl k.antecedents A' k.failing.toNat))
      rcases h.failing with e | ⟨e1, e2, e3⟩
      · exact Or.inl e
      · exact Or.inr ⟨e1, e2, fun hf => (hcl _).mpr (e3 hf)⟩
  · show (W'[nl.toNat]!).toList = wlOf k nl.toNat
    rw [hW nl.toNat, ite_eq_right (Ne.symm hrepnl)]

/-! ### The watch loop of `propagate_literal` -/

theorem WatchP.replace {ant : Bool} {A : Array UInt32} {wl wl' : Nat → List Katch} (h : WatchP ant A wl)
    {nl : Nat} {V1 V2 : List Katch} {w w' : Katch} (hl : ∀ l, l ≠ nl → wl' l = wl l)
    (hV : wl nl = V1 ++ w :: V2) (hV' : wl' nl = V1 ++ w' :: V2) (hr : w'.ref = w.ref)
    (hok : WatchOK ant A nl w') : WatchP ant A wl' := by
  refine ⟨?_, ?_, ?_⟩
  · intro l x hx
    by_cases e : l = nl
    · subst e; rw [hV'] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.ok l x (by rw [hV]; exact List.mem_append_left _ hx)
      · rcases List.mem_cons.mp hx with hx | hx
        · subst hx; exact hok
        · exact h.ok l x (by rw [hV]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    · rw [hl l e] at hx; exact h.ok l x hx
  · intro l
    by_cases e : l = nl
    · subst e; have := h.nodup l; rw [hV] at this; rw [hV']
      simpa [hr] using this
    · rw [hl l e]; exact h.nodup l
  · have hmem : ∀ l, ∀ x ∈ wl l, ∃ y ∈ wl' l, y.ref = x.ref := by
      intro l x hx
      by_cases e : l = nl
      · subst e; rw [hV] at hx; rw [hV']
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨x, List.mem_append_left _ hx, rfl⟩
        · rcases List.mem_cons.mp hx with hx | hx
          · subst hx; exact ⟨w', List.mem_append_right _ (List.mem_cons_self ..), hr⟩
          · exact ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx), rfl⟩
      · rw [hl l e]; exact ⟨x, hx, rfl⟩
    intro c hc h2
    obtain ⟨⟨x0, m0, r0⟩, ⟨x1, m1, r1⟩⟩ := h.complete c hc h2
    obtain ⟨y0, n0, e0⟩ := hmem _ x0 m0
    obtain ⟨y1, n1, e1⟩ := hmem _ x1 m1
    exact ⟨⟨y0, n0, by rw [e0, r0]⟩, ⟨y1, n1, by rw [e1, r1]⟩⟩

/-- The invariant of the watch loop of `propagate_literal`. -/
structure PS (k : Kitten) (nl : UInt32) (ws : Array Katch) (p q : Nat) : Prop where
  ks : KSb k (vwl k nl.toNat (ws.toList.take q ++ ws.toList.drop p))
  qp : q ≤ p
  ps : p ≤ ws.size
  empty : wlOf k nl.toNat = []
  res : k.resolved = #[]
  kl : k.klause = #[]
  st : k.status = 0

/-! ### The number of unassigned variables -/

theorem countU_frame (V V' : Array Int8) (n : Nat) (h : ∀ v, v < n → V'[2 * v]! = V[2 * v]!) :
    countU V' n = countU V n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [countU]; rw [ih (fun v hv => h v (by omega)), h m (by omega)]

theorem countU_assign (V : Array Int8) (x n : Nat) (hs : V.size % 2 = 0) (hx : x < V.size)
    (hxn : x / 2 < n) (h0 : V[x]! = 0) (h1 : V[x ^^^ 1]! = 0) :
    countU ((V.set! x 1).set! (x ^^^ 1) (-1)) n + 1 = countU V n := by
  have ha1 : x ^^^ 1 < V.size := xor_one_lt hs hx
  have hd := xor_one_div x
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [countU]
    rw [assign_vals_get V (2 * m) hx ha1]
    by_cases hm : x / 2 = m
    · have e1 := countU_frame V ((V.set! x 1).set! (x ^^^ 1) (-1)) m (fun v hv => by
        rw [assign_vals_get V (2 * v) hx ha1]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      rw [e1]
      rcases same_var (x := 2 * m) (y := x) (by omega) with e | e
      · simp only [e, ↓reduceIte, h0]; simp
      · have hne : 2 * m ≠ x := by rw [e]; exact xor_one_ne x
        simp only [e, h1, xor_one_ne, ↓reduceIte]; simp
    · have n1 : 2 * m ≠ x := by omega
      have n2 : 2 * m ≠ x ^^^ 1 := by omega
      simp only [n1, n2, ↓reduceIte]
      have := ih (by omega)
      omega

/-- What the watch loop keeps, except the propagated position. -/
structure QFrame (k k' : Kitten) : Prop where
  level : k'.level = k.level
  status : k'.status = k.status
  lits : k'.lits = k.lits
  antecedents : k'.antecedents = k.antecedents
  assumptions : k'.assumptions = k.assumptions
  marks : k'.marks = k.marks
  analyzed : k'.analyzed = k.analyzed
  qfirst : k'.qfirst = k.qfirst
  qlast : k'.qlast = k.qlast
  lnext : k'.lnext = k.lnext
  lprev : k'.lprev = k.lprev
  lstamp : k'.lstamp = k.lstamp
  qstamp : k'.qstamp = k.qstamp
  qsearch : k'.qsearch = k.qsearch
  klauses_le : k.klauses.size ≤ k'.klauses.size
  trail_le : k.trail.size ≤ k'.trail.size
  measure : 2 * k'.trail.size + zeros k'.values = 2 * k.trail.size + zeros k.values
  mono : ∀ x : Nat, k.values[x]! ≠ 0 → k'.values[x]! = k.values[x]!
  counter : k.unassigned.toNat = countU k.values (k.lits / 2) →
    k'.unassigned.toNat = countU k'.values (k'.lits / 2)
  trail_pre : ∀ i, i < k.trail.size → k'.trail[i]! = k.trail[i]!
  levels_mono : ∀ w : Nat, k.values[2 * w]! ≠ 0 → k'.levels[w]! = k.levels[w]!
  flag : k.outOfResources = true → k'.outOfResources = true
  flag0 : k.level ≠ 0 → k'.outOfResources = k.outOfResources
  flagA : k.outOfResources = false → k'.outOfResources = true → MAX_REF ≤ k'.klauses.size
  failing : k'.failing = k.failing
  inconsistent : k'.inconsistent = k.inconsistent

/-- What the watch loop keeps. -/
structure PFrame (k k' : Kitten) : Prop extends QFrame k k' where
  propagated : k'.propagated = k.propagated

theorem QFrame.refl (k : Kitten) : QFrame k k :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
    Nat.le_refl _, rfl, fun _ _ => rfl, id, fun _ _ => rfl, fun _ _ => rfl, fun h => h, fun _ => rfl, fun h1 h2 => absurd h2 (by rw [h1]; decide), rfl, rfl⟩

theorem QFrame.trans {a b c : Kitten} (h1 : QFrame a b) (h2 : QFrame b c) : QFrame a c :=
  ⟨h2.level.trans h1.level, h2.status.trans h1.status,
    h2.lits.trans h1.lits, h2.antecedents.trans h1.antecedents,
    h2.assumptions.trans h1.assumptions, h2.marks.trans h1.marks, h2.analyzed.trans h1.analyzed,
    h2.qfirst.trans h1.qfirst, h2.qlast.trans h1.qlast, h2.lnext.trans h1.lnext,
    h2.lprev.trans h1.lprev, h2.lstamp.trans h1.lstamp, h2.qstamp.trans h1.qstamp,
    h2.qsearch.trans h1.qsearch, Nat.le_trans h1.klauses_le h2.klauses_le,
    Nat.le_trans h1.trail_le h2.trail_le, h2.measure.trans h1.measure,
    fun x hx => by rw [h2.mono x (by rw [h1.mono x hx]; exact hx), h1.mono x hx],
    fun h => h2.counter (h1.counter h),
    fun i hi => by rw [h2.trail_pre i (by have := h1.trail_le; omega), h1.trail_pre i hi],
    fun w hw => by rw [h2.levels_mono w (by rw [h1.mono _ hw]; exact hw), h1.levels_mono w hw],
    fun h => h2.flag (h1.flag h),
    fun h => (h2.flag0 (by rw [h1.level]; exact h)).trans (h1.flag0 h),
    fun hf ht => by
      cases hb : b.outOfResources
      · exact h2.flagA hb ht
      · have := h1.flagA hf hb; have := h2.klauses_le; omega,
    h2.failing.trans h1.failing, h2.inconsistent.trans h1.inconsistent⟩

theorem PFrame.refl (k : Kitten) : PFrame k k := ⟨QFrame.refl k, rfl⟩

theorem PFrame.setW (k : Kitten) (W : Array (Array Katch)) : PFrame k { k with watches := W } :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
    Nat.le_refl _, rfl, fun _ _ => rfl, id, fun _ _ => rfl, fun _ _ => rfl, fun h => h, fun _ => rfl, fun h1 h2 => absurd h2 (by rw [h1]; decide), rfl, rfl⟩, rfl⟩

theorem PFrame.setWK (k : Kitten) (W : Array (Array Katch)) (e : Embedding) :
    PFrame k { k with watches := W, kissat := e } :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
    Nat.le_refl _, rfl, fun _ _ => rfl, id, fun _ _ => rfl, fun _ _ => rfl, fun h => h, fun _ => rfl, fun h1 h2 => absurd h2 (by rw [h1]; decide), rfl, rfl⟩, rfl⟩

theorem PFrame.trans {a b c : Kitten} (h1 : PFrame a b) (h2 : PFrame b c) : PFrame a c :=
  ⟨h1.toQFrame.trans h2.toQFrame, h2.propagated.trans h1.propagated⟩

/-- `assign` sets the exhaustion flag only when the arena is full. -/
theorem assign_flagA (k : Kitten) (x r : UInt32) (hres : k.resolved = #[]) (hkl : k.klause = #[])
    (hf : k.outOfResources = false) (ht : (k.assign x r).outOfResources = true) :
    MAX_REF ≤ (k.assign x r).klauses.size := by
  by_cases h0 : k.level = 0
  · rw [assign_eq0 k x r h0] at ht ⊢
    dsimp only at ht ⊢
    rcases rootReason_cases (assign0 k x) x r hres hkl with ⟨_, e⟩ | ⟨_, _, R, E, e, _⟩ | ⟨_, h2, e⟩
    · rw [e] at ht; dsimp only at ht; rw [show (assign0 k x).outOfResources = k.outOfResources from rfl, hf] at ht
      exact absurd ht (by decide)
    · rw [e] at ht; dsimp only at ht; rw [show (assign0 k x).outOfResources = k.outOfResources from rfl, hf] at ht
      exact absurd ht (by decide)
    · rw [e]; exact h2
  · obtain ⟨A, U, L, E, F, rr, e, _, h5⟩ := assign_shape k x r hres hkl
    rw [e] at ht; dsimp only at ht; rw [(h5 h0).2.2.2.2.1, hf] at ht
    exact absurd ht (by decide)

/-- `assign` of an unassigned literal: what the watch loop keeps. -/
theorem PFrame.assign {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) {x reason : UInt32}
    (hres : k.resolved = #[]) (hkl : k.klause = #[]) (hx : x.toNat < k.lits)
    (hv : k.values[x.toNat]! = 0) : PFrame k (k.assign x reason) := by
  obtain ⟨A, U, L, E, F, rr, e, _, _⟩ := assign_shape k x reason hres hkl
  have hs := h.values_size
  have hle := h.lits_le
  have hx' : x.toNat < k.values.size := by omega
  have hx1 : x.toNat ^^^ 1 < k.values.size := xor_one_lt (by rw [hs]; exact h.size_even) hx'
  have hv1 : k.values[x.toNat ^^^ 1]! = 0 := by rw [h.vals.neg, hv]; rfl
  have ev : (k.assign x reason).values =
      (k.values.set! x.toNat 1).set! (x.toNat ^^^ 1) (-1) := by rw [e, toNat_xor_one]
  refine ⟨⟨by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e],
    by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], ?_,
    by rw [e]; simp, assign_measure h hres hkl hx hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [e],
    by rw [e]⟩, by rw [e]⟩
  · rcases assign_grow k x reason with ⟨e1, _⟩ | ⟨_, e1⟩ <;> omega
  · intro y hy
    rw [ev, assign_vals_get _ y hx' hx1]
    rw [ite_eq_right (fun e => hy (by rw [e, hv])), ite_eq_right (fun e => hy (by rw [e, hv1]))]
  · intro hc
    have hl : (k.assign x reason).lits = k.lits := by rw [e]
    have hu : (k.assign x reason).unassigned = k.unassigned - 1 := by rw [e]
    rw [ev, hl, hu]
    have hc2 := countU_assign k.values x.toNat (k.lits / 2) (by rw [hs]; exact h.size_even) hx'
      (by have := h.lits_eq; omega) hv hv1
    have : 1 ≤ k.unassigned.toNat := by omega
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simpa using this)]
    simp only [UInt32.reduceToNat]
    omega
  · intro i hi; rw [e]; exact gpush_lt _ _ hi
  · intro w hw
    have hne : w ≠ x.toNat / 2 := fun e' => by
      subst e'
      rcases same_var (x := 2 * (x.toNat / 2)) (y := x.toNat) (by omega) with e'' | e''
      · rw [e''] at hw; exact hw hv
      · rw [e''] at hw; exact hw hv1
    rw [e]
    show (k.levels.set! (x / 2).toNat k.level)[w]! = k.levels[w]!
    rw [toNat_div_two, gs_ne _ _ (Ne.symm hne)]
  · exact assign_flag_mono k x reason hres hkl
  · intro h0
    obtain ⟨A', U', L', E', F', rr', e', _, h5⟩ := assign_shape k x reason hres hkl
    rw [e']; exact (h5 h0).2.2.2.2.1
  · exact assign_flagA k x reason hres hkl

theorem PS.watch {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat} (h : PS k nl ws p q)
    (hp : p < ws.size) : WatchOK k.antecedents k.klauses nl.toNat ws[p] :=
  h.ks.watch.ok nl.toNat ws[p] (by unfold vwl; rw [ite_eq_left rfl]; exact mem_vlist ws hp)

theorem PS.keep {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat} (h : PS k nl ws p q)
    (hp : p < ws.size) : PS k nl (ws.set! q ws[p]) (p + 1) (q + 1) := by
  refine ⟨?_, by have := h.qp; omega, by simp; omega, h.empty, h.res, h.kl, h.st⟩
  rw [vlist_keep ws h.qp hp]; exact h.ks

theorem PS.assign {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat} (h : PS k nl ws p q)
    (hp : p < ws.size) {x : UInt32} (hx : x.toNat < k.lits) (hv : k.values[x.toNat]! = 0)
    (href : IsClK k ws[p].ref.toNat) :
    PS (k.assign x ws[p].ref) nl (ws.set! q ws[p]) (p + 1) (q + 1) ∧
      PFrame k (k.assign x ws[p].ref) := by
  have hcs := h.ks.csize_le href
  obtain ⟨h1, h2, h3⟩ := h.ks.assign h.res h.kl hx hv h.st (fun _ => Or.inl href)
  obtain ⟨A, U, L, E, F, rr, e, _, _⟩ := assign_shape k x ws[p].ref h.res h.kl
  have hw : wlOf (k.assign x ws[p].ref) = wlOf k := by rw [e]; rfl
  have hvw : vwl (k.assign x ws[p].ref) = vwl k := by unfold vwl; rw [hw]
  refine ⟨⟨?_, by have := h.qp; omega, by simp; omega, by rw [hw]; exact h.empty, h2, h3,
    by rw [e]; exact h.st⟩, PFrame.assign h.ks h.res h.kl hx hv⟩
  rw [vlist_keep ws h.qp hp, hvw]; exact h1

theorem PS.blit {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat} (h : PS k nl ws p q)
    (hp : p < ws.size) {other : UInt32}
    (hok : WatchOK k.antecedents k.klauses nl.toNat { ws[p] with blit := other }) :
    PS k nl ((ws.set! q ws[p]).set! (q + 1 - 1) { ws[p] with blit := other }) (p + 1) (q + 1) := by
  rw [show q + 1 - 1 = q by omega]
  refine ⟨?_, by have := h.qp; omega, by simp; omega, h.empty, h.res, h.kl, h.st⟩
  rw [vlist_replace ws _ _ h.qp hp]
  refine { h.ks with watch := ?_ }
  refine h.ks.watch.replace (nl := nl.toNat) (V1 := ws.toList.take q) (V2 := ws.toList.drop (p + 1))
    (w := ws[p]) (w' := { ws[p] with blit := other })
    (fun l hl => by unfold vwl; rw [ite_eq_right hl, ite_eq_right hl]) ?_ ?_ rfl hok
  · unfold vwl; rw [ite_eq_left rfl, toList_drop_cons ws hp]
  · unfold vwl; rw [ite_eq_left rfl]

theorem int8_eq_zero {a : Int8} (h1 : ¬ a > 0) (h2 : ¬ a < 0) : a = 0 := by
  rw [gt_iff_lt, Int8.lt_iff_toInt_lt] at h1
  rw [Int8.lt_iff_toInt_lt] at h2
  apply Int8.toInt_inj.mp
  simp at h1 h2 ⊢
  omega

/-- The other watched literal of the clause of a non-binary watch of `nl`. -/
def otherLit (k : Kitten) (nl : UInt32) (w : Katch) : UInt32 :=
  k.klit w.ref.toNat 0 ^^^ k.klit w.ref.toNat 1 ^^^ nl

/-- The conflict found at the watch `w` of `nl`: the other literals of the clause are false. -/
def PConf (k : Kitten) (nl : UInt32) (w : Katch) : Prop :=
  ¬ k.values[w.blit.toNat]! > 0 ∧
  ((w.binary = true ∧ k.values[w.blit.toNat]! < 0) ∨
   (w.binary = false ∧ k.values[(otherLit k nl w).toNat]! < 0 ∧
     ∀ j, 2 ≤ j → j < (k.ksize w.ref.toNat).toNat → k.values[(k.klit w.ref.toNat j).toNat]! < 0))

/-- Induction over the watch loop: a property of the loop states that every step keeps holds
  at the end, either after all watches (no conflict) or at the conflict. -/
theorem propLoop_induct (nl : UInt32) (Inv : Kitten → Array Katch → Nat → Nat → Prop)
    (hle : ∀ k ws p q, Inv k ws p q → p ≤ ws.size)
    (keep : ∀ k ws p q (hp : p < ws.size), Inv k ws p q → Inv k (ws.set! q ws[p]) (p + 1) (q + 1))
    (bin : ∀ k ws p q (hp : p < ws.size), Inv k ws p q → ws[p].binary = true →
      k.values[ws[p].blit.toNat]! = 0 →
      Inv (k.assign ws[p].blit ws[p].ref) (ws.set! q ws[p]) (p + 1) (q + 1))
    (blit : ∀ k ws p q (hp : p < ws.size), Inv k ws p q → ws[p].binary = false →
      k.values[(otherLit k nl ws[p]).toNat]! > 0 →
      Inv k ((ws.set! q ws[p]).set! (q + 1 - 1) { ws[p] with blit := otherLit k nl ws[p] })
        (p + 1) (q + 1))
    (move : ∀ k ws p q (hp : p < ws.size), Inv k ws p q → ws[p].binary = false →
      ¬ k.values[(otherLit k nl ws[p]).toNat]! > 0 → ∀ r repl v,
      k.findReplacement ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat INVALID (-1) =
        (r, repl, v) → v ≥ 0 →
      Inv ((k.moveWatch ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r).watchKlause repl ws[p].ref)
        (ws.set! q ws[p]) (p + 1) (q + 1 - 1))
    (unit : ∀ k ws p q (hp : p < ws.size), Inv k ws p q → ws[p].binary = false →
      k.values[(otherLit k nl ws[p]).toNat]! = 0 →
      (∀ j, 2 ≤ j → j < (k.ksize ws[p].ref.toNat).toNat →
        k.values[(k.klit ws[p].ref.toNat j).toNat]! < 0) →
      Inv (k.assign (otherLit k nl ws[p]) ws[p].ref) (ws.set! q ws[p]) (p + 1) (q + 1))
    (k : Kitten) (ws : Array Katch) (p q : Nat) (ticks : UInt64) (h : Inv k ws p q) :
    (propLoop k nl ws p q ticks).conflict = INVALID ∧
      Inv (propLoop k nl ws p q ticks).k (propLoop k nl ws p q ticks).ws
        (propLoop k nl ws p q ticks).p (propLoop k nl ws p q ticks).q ∧
      (propLoop k nl ws p q ticks).p = (propLoop k nl ws p q ticks).ws.size ∨
    ∃ (ws' : Array Katch) (p' q' : Nat) (hp : p' < ws'.size),
      Inv (propLoop k nl ws p q ticks).k ws' p' q' ∧ PConf (propLoop k nl ws p q ticks).k nl ws'[p'] ∧
      (propLoop k nl ws p q ticks).ws = ws'.set! q' ws'[p'] ∧
      (propLoop k nl ws p q ticks).p = p' + 1 ∧ (propLoop k nl ws p q ticks).q = q' + 1 ∧
      (propLoop k nl ws p q ticks).conflict = ws'[p'].ref := by
  induction hn : ws.size - p generalizing k ws p q ticks with
  | zero =>
    have hp : ¬ p < ws.size := by omega
    have := hle k ws p q h
    left
    rw [propLoop, dite_eq_right hp]
    exact ⟨rfl, h, by dsimp only; omega⟩
  | succ n ih =>
    have hp : p < ws.size := by omega
    have hs : ∀ (ws' : Array Katch) x, (ws'.set! q x).size = ws'.size := fun _ _ => by simp
    rw [propLoop, dite_eq_left hp]
    dsimp only
    split
    · exact ih _ _ _ _ _ (keep k ws p q hp h) (by rw [hs]; omega)
    · rename_i hb
      split
      · rename_i hbin
        split
        · rename_i hneg
          right
          exact ⟨ws, p, q, hp, h, ⟨hb, Or.inl ⟨hbin, hneg⟩⟩, rfl, rfl, rfl, rfl⟩
        · rename_i hneg
          exact ih _ _ _ _ _ (bin k ws p q hp h hbin (int8_eq_zero hb hneg)) (by rw [hs]; omega)
      · rename_i hbin
        have hbin' : ws[p].binary = false := by simpa using hbin
        split
        · rename_i ho
          exact ih _ _ _ _ _ (blit k ws p q hp h hbin' ho) (by simp only [Array.size_set!]; omega)
        · rename_i ho
          have hspec := findReplacement_spec k ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat
            INVALID (-1) (by decide)
          generalize hf : k.findReplacement ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat
            INVALID (-1) = fr at hspec
          obtain ⟨r, repl, v⟩ := fr
          dsimp only at hspec ⊢
          split
          · rename_i hv
            exact ih _ _ _ _ _ (move k ws p q hp h hbin' ho r repl v hf hv) (by rw [hs]; omega)
          · rename_i hv
            have hall : ∀ j, 2 ≤ j → j < (k.ksize ws[p].ref.toNat).toNat →
                k.values[(k.klit ws[p].ref.toNat j).toNat]! < 0 := by
              rcases hspec with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1 hv
              · exact h2
            split
            · rename_i hneg
              right
              exact ⟨ws, p, q, hp, h, ⟨hb, Or.inr ⟨hbin', hneg, hall⟩⟩, rfl, rfl, rfl, rfl⟩
            · rename_i hneg
              exact ih _ _ _ _ _ (unit k ws p q hp h hbin' (int8_eq_zero ho hneg) hall) (by rw [hs]; omega)

/-! ### The watch loop keeps the structural invariant -/

theorem otherLit_spec {k : Kitten} {nl : UInt32} {w : Katch}
    (h : WatchOK k.antecedents k.klauses nl.toNat w) :
    (nl.toNat = clit k.klauses w.ref.toNat 0 ∧ (otherLit k nl w).toNat = clit k.klauses w.ref.toNat 1) ∨
      (nl.toNat = clit k.klauses w.ref.toNat 1 ∧
        (otherLit k nl w).toNat = clit k.klauses w.ref.toNat 0) := by
  have e : (otherLit k nl w).toNat =
      clit k.klauses w.ref.toNat 0 ^^^ clit k.klauses w.ref.toNat 1 ^^^ nl.toNat := by
    unfold otherLit clit; simp only [UInt32.toNat_xor, Kitten.klit, Nat.add_zero]
  rcases h.pos with h0 | h1
  · left; refine ⟨h0, ?_⟩; rw [e, h0, nxor_cancel_left]
  · right; refine ⟨h1, ?_⟩; rw [e, h1, nxor_cancel_right]

theorem WatchOK.lit_lt {k : Kitten} {wl : Nat → List Katch} (hk : KSb k wl) {l : Nat} {w : Katch}
    (h : WatchOK k.antecedents k.klauses l w) {j : Nat} (hj : j < csize k.klauses w.ref.toNat) :
    clit k.klauses w.ref.toNat j < k.lits :=
  hk.arena.lit_lt _ h.cl j hj

theorem WatchOK.ne01 {k : Kitten} {wl : Nat → List Katch} (hk : KSb k wl) {l : Nat} {w : Katch}
    (h : WatchOK k.antecedents k.klauses l w) :
    clit k.klauses w.ref.toNat 0 ≠ clit k.klauses w.ref.toNat 1 := fun e =>
  hk.arena.distinct _ h.cl 0 1 (by have := h.two; omega) (by have := h.two; omega) (by decide)
    (by rw [e])

theorem PS.watch' {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat} (h : PS k nl ws p q)
    (hp : p < ws.size) : WatchOK k.antecedents k.klauses nl.toNat ws[p] := h.watch hp

theorem PS.bin {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat} (h : PS k nl ws p q)
    (hp : p < ws.size) (hv : k.values[ws[p].blit.toNat]! = 0) :
    PS (k.assign ws[p].blit ws[p].ref) nl (ws.set! q ws[p]) (p + 1) (q + 1) ∧
      PFrame k (k.assign ws[p].blit ws[p].ref) := by
  have hw := h.watch hp
  obtain ⟨j, hj, e⟩ := hw.blit
  exact h.assign hp (by rw [← e]; exact hw.lit_lt h.ks hj) hv hw.cl

theorem PS.unit {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat} (h : PS k nl ws p q)
    (hp : p < ws.size) (hv : k.values[(otherLit k nl ws[p]).toNat]! = 0) :
    PS (k.assign (otherLit k nl ws[p]) ws[p].ref) nl (ws.set! q ws[p]) (p + 1) (q + 1) ∧
      PFrame k (k.assign (otherLit k nl ws[p]) ws[p].ref) := by
  have hw := h.watch hp
  have hl : (otherLit k nl ws[p]).toNat < k.lits := by
    rcases otherLit_spec hw with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;>
      exact hw.lit_lt h.ks (by have := hw.two; omega)
  exact h.assign hp hl hv hw.cl

theorem PS.blitOther {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat} (h : PS k nl ws p q)
    (hp : p < ws.size) :
    PS k nl ((ws.set! q ws[p]).set! (q + 1 - 1) { ws[p] with blit := otherLit k nl ws[p] })
      (p + 1) (q + 1) := by
  have hw := h.watch hp
  have h2 := hw.two
  have hne := hw.ne01 h.ks
  refine h.blit hp ⟨hw.cl, hw.two, hw.pos, ?_, ?_, hw.binary⟩
  · rcases otherLit_spec hw with ⟨_, e⟩ | ⟨_, e⟩
    · exact ⟨1, show 1 < csize k.klauses ws[p].ref.toNat by omega, e.symm⟩
    · exact ⟨0, show 0 < csize k.klauses ws[p].ref.toNat by omega, e.symm⟩
  · show (otherLit k nl ws[p]).toNat ≠ nl.toNat
    rcases otherLit_spec hw with ⟨e1, e⟩ | ⟨e1, e⟩ <;> rw [e, e1]
    · exact Ne.symm hne
    · exact hne

theorem PS.move {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat} (h : PS k nl ws p q)
    (hp : p < ws.size) (hbin : ws[p].binary = false) {r : Nat} {repl : UInt32} {v : Int8}
    (hf : k.findReplacement ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat INVALID (-1) =
      (r, repl, v)) (hv : v ≥ 0) :
    let k' := (k.moveWatch ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r).watchKlause repl ws[p].ref
    PS k' nl (ws.set! q ws[p]) (p + 1) (q + 1 - 1) ∧ PFrame k k' := by
  intro k'
  have hw := h.watch hp
  have hspec := findReplacement_spec k ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat
    INVALID (-1) (by decide)
  rw [hf] at hspec
  obtain ⟨_, hr2, hrs, hrep, _⟩ : 0 ≤ v ∧ 2 ≤ r ∧ r < (k.ksize ws[p].ref.toNat).toNat ∧
      repl = k.klit ws[p].ref.toNat r ∧ v = k.values[repl.toNat]! := by
    rcases hspec with h1 | ⟨h1, _⟩
    · exact h1
    · exact absurd h1 (Int8.not_lt.mpr hv)
  have h3 : 3 ≤ csize k.klauses ws[p].ref.toNat := by
    have := hw.two
    have : csize k.klauses ws[p].ref.toNat ≠ 2 := fun e => by
      have := hw.binary.mpr e; rw [hbin] at this; exact absurd this (by decide)
    omega
  have hks : KSb k (vwl k nl.toNat (ws.toList.take q ++ ws[p] :: ws.toList.drop (p + 1))) := by
    rw [← toList_drop_cons ws hp]; exact h.ks
  obtain ⟨hk', hwl⟩ := hks.move (other := otherLit k nl ws[p]) (replacement := repl) hw.cl h3 hr2 hrs
    (by rw [hrep]; rfl) (otherLit_spec hw)
  have e' : k' = { k with
      klauses := mvA k.klauses ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r
      watches := k'.watches } := by
    simp only [k']; rw [moveWatch_watchKlause_eq]
  refine ⟨⟨?_, by have := h.qp; omega, by simp; omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [show q + 1 - 1 = q by omega, vlist_drop ws _ h.qp hp]; exact hk'
  · rw [hwl]; exact h.empty
  · rw [e']; exact h.res
  · rw [e']; exact h.kl
  · rw [e']; exact h.st
  · rw [e']
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by unfold mvA; simp, Nat.le_refl _, rfl, fun _ _ => rfl, id, fun _ _ => rfl, fun _ _ => rfl, fun h => h, fun _ => rfl, fun h1 h2 => absurd h2 (by rw [h1]; decide), rfl, rfl⟩, rfl⟩

/-- The watch loop keeps the structural invariant; a conflict is a clause of the arena. -/
theorem propLoop_ps (k : Kitten) (nl : UInt32) (ws : Array Katch) (p q : Nat) (ticks : UInt64)
    (h : PS k nl ws p q) :
    PS (k.propLoop nl ws p q ticks).k nl (k.propLoop nl ws p q ticks).ws
        (k.propLoop nl ws p q ticks).p (k.propLoop nl ws p q ticks).q ∧
      PFrame k (k.propLoop nl ws p q ticks).k ∧
      ((k.propLoop nl ws p q ticks).conflict = INVALID ∨
        IsClK (k.propLoop nl ws p q ticks).k (k.propLoop nl ws p q ticks).conflict.toNat) := by
  have := propLoop_induct nl (fun k' ws' p' q' => PS k' nl ws' p' q' ∧ PFrame k k')
    (fun _ _ _ _ h => h.1.ps)
    (fun _ _ _ _ hp h => ⟨h.1.keep hp, h.2⟩)
    (fun _ _ _ _ hp h _ hv => ⟨(h.1.bin hp hv).1, h.2.trans (h.1.bin hp hv).2⟩)
    (fun _ _ _ _ hp h _ _ => ⟨h.1.blitOther hp, h.2⟩)
    (fun _ _ _ _ hp h hb _ _ _ _ hf hv => ⟨(h.1.move hp hb hf hv).1, h.2.trans (h.1.move hp hb hf hv).2⟩)
    (fun _ _ _ _ hp h _ hv _ => ⟨(h.1.unit hp hv).1, h.2.trans (h.1.unit hp hv).2⟩)
    k ws p q ticks ⟨h, PFrame.refl k⟩
  rcases this with ⟨hc, ⟨h1, h2⟩, _⟩ | ⟨ws', p', q', hp, ⟨h1, h2⟩, _, e1, e2, e3, e4⟩
  · exact ⟨h1, h2, Or.inl hc⟩
  · refine ⟨?_, h2, Or.inr ?_⟩
    · rw [e1, e2, e3]; exact h1.keep hp
    · rw [e4]; exact (h1.watch hp).cl

theorem copyTail_spec (ws : Array Katch) (p q : Nat) (hq : q ≤ p) (hp : p ≤ ws.size) :
    (copyTail ws p q).size = ws.size ∧
      (copyTail ws p q).toList.take (q + (ws.size - p)) = ws.toList.take q ++ ws.toList.drop p := by
  induction hn : ws.size - p generalizing ws p q with
  | zero =>
    rw [copyTail, ite_eq_right (by omega)]
    refine ⟨rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp
  | succ n ih =>
    have hp' : p < ws.size := by omega
    rw [copyTail, ite_eq_left hp', getElem!_pos ws p hp']
    obtain ⟨e1, e2⟩ := ih (ws.set! q ws[p]) (p + 1) (q + 1) (by omega) (by simp; omega)
      (by simp; omega)
    simp only [Array.size_set!] at e1 e2
    refine ⟨e1, ?_⟩
    rw [show q + (n + 1) = q + 1 + n by omega, e2, vlist_keep ws hq hp']

theorem KSb.setWatches {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl)
    (W : Array (Array Katch)) (hW : W.size = k.watches.size) : KSb { k with watches := W } wl :=
  { h with watches_size := hW.trans h.watches_size }

theorem KSb.setKissat {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) (e : Embedding) :
    KSb { k with kissat := e } wl := { h with }

theorem wlOf_set (k : Kitten) (nl : Nat) (W : Array Katch) (hn : nl < k.watches.size) :
    wlOf { k with watches := k.watches.set! nl W } = vwl k nl W.toList := by
  funext l
  unfold wlOf vwl
  rw [gs]
  by_cases e : l = nl
  · subst e; simp [hn]
  · simp [Ne.symm e, e]
    rfl

/-- The watch loop starts with the watches of `nl` detached. -/
theorem PS.init {k : Kitten} (h : KS k) (hs : k.status = 0) {nl : UInt32}
    (hnw : nl.toNat < k.watches.size) :
    PS { k with watches := k.watches.set! nl.toNat #[] } nl k.watches[nl.toNat]! 0 0 := by
  refine ⟨?_, Nat.le_refl _, Nat.zero_le _, ?_, h.resolved, h.klause, hs⟩
  · have e : vwl { k with watches := k.watches.set! nl.toNat #[] } nl.toNat
        ((k.watches[nl.toNat]!).toList.take 0 ++ (k.watches[nl.toNat]!).toList.drop 0) =
        wlOf k := by
      funext l
      unfold vwl
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      by_cases e : l = nl.toNat
      · subst e; rw [ite_eq_left rfl]; rfl
      · rw [ite_eq_right e]; unfold wlOf; dsimp only; rw [gs_ne _ _ (Ne.symm e)]
    rw [e]
    exact h.toKSb.setWatches _ (by simp)
  · unfold wlOf; dsimp only; rw [gs_self _ _ _ hnw]

/-- `propagate_literal` keeps the structural invariant; a conflict is a clause of the arena. -/
theorem KS.propagateLiteral {k : Kitten} (h : KS k) (hs : k.status = 0) {lit : UInt32}
    (hl : lit.toNat < k.lits) :
    KS (k.propagateLiteral lit).2 ∧ PFrame k (k.propagateLiteral lit).2 ∧
      ((k.propagateLiteral lit).1 = INVALID ∨
        IsClK (k.propagateLiteral lit).2 (k.propagateLiteral lit).1.toNat) := by
  have hnl : (lit ^^^ 1).toNat < k.size := by
    rw [toNat_xor_one]; have := h.lits_le; exact xor_one_lt h.size_even (by omega)
  have hnw : (lit ^^^ 1).toNat < k.watches.size := by rw [h.watches_size]; exact hnl
  unfold Kitten.propagateLiteral
  dsimp only
  generalize hws : k.watches[(lit ^^^ 1).toNat]! = ws
  generalize hk0 : ({ k with watches := k.watches.set! (lit ^^^ 1).toNat #[] } : Kitten) = k0
  have hps : PS k0 (lit ^^^ 1) ws 0 0 := by rw [← hk0, ← hws]; exact PS.init h hs hnw
  have hf0 : PFrame k k0 := by
    rw [← hk0]; exact PFrame.setW k _
  generalize ht : UInt64.ofNat ((8 * ws.size) >>> 7) + 1 = ticks
  obtain ⟨h1, h2, h3⟩ := propLoop_ps k0 (lit ^^^ 1) ws 0 0 ticks hps
  generalize hr : k0.propLoop (lit ^^^ 1) ws 0 0 ticks = r at h1 h2 h3
  obtain ⟨_, e2⟩ := copyTail_spec r.ws r.p r.q h1.qp h1.ps
  have hW : (r.k.watches.set! (lit ^^^ 1).toNat ((copyTail r.ws r.p r.q).shrink
      (r.q + (r.ws.size - r.p)))).size = r.k.watches.size := by simp
  have hnw' : (lit ^^^ 1).toNat < r.k.watches.size := by
    rw [h1.ks.watches_size]; have := h2.lits; have := h1.ks.lits_le; have := h.lits_le
    have : k0.lits = k.lits := by rw [← hk0]
    rw [toNat_xor_one]; exact xor_one_lt h1.ks.size_even (by omega)
  have hwl := wlOf_set r.k (lit ^^^ 1).toNat ((copyTail r.ws r.p r.q).shrink (r.q + (r.ws.size - r.p))) hnw'
  have ht' : ((copyTail r.ws r.p r.q).shrink (r.q + (r.ws.size - r.p))).toList =
      r.ws.toList.take r.q ++ r.ws.toList.drop r.p := by simp only [Array.toList_shrink]; exact e2
  rw [ht'] at hwl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · generalize hW' : (copyTail r.ws r.p r.q).shrink (r.q + (r.ws.size - r.p)) = W at hW hwl
    have hk : KSb { r.k with watches := r.k.watches.set! (lit ^^^ 1).toNat W }
        (wlOf { r.k with watches := r.k.watches.set! (lit ^^^ 1).toNat W }) := by
      rw [hwl]; exact h1.ks.setWatches _ hW
    exact { hk with }
  · intro v; have := h.marks v; rw [← hf0.marks, ← h2.marks] at this; exact this
  · have := h.analyzed; rw [← hf0.analyzed, ← h2.analyzed] at this; exact this
  · exact h1.res
  · exact h1.kl
  · exact (hf0.trans h2).trans (PFrame.setWK r.k _ _)
  · rcases h3 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr h3

end Kitten
end LeanKissat
