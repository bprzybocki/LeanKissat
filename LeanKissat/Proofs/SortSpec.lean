import LeanKissat.Proofs.Shrink

/-!
# `sort_deduced_clause`

The bucket sort of the deduced clause by decreasing level. With the `used` counters of the listed
levels equal to the number of deduced literals on each level, every position of the sorted copy is
written exactly once: it is the first literal followed by the literals of each level (in the
order of the deduced clause), the levels in decreasing order, and the counters are restored.
-/

namespace LeanKissat
namespace Solver

/-! ### The level loops over explicit lists -/

/-- `sortStarts` over its list of levels in processing order. -/
def startsL : List UInt32 → U32Vec → UInt32 → U32Vec
  | [], st, _ => st
  | w :: L, st, pos => startsL L (st.set! w.toNat pos) (pos + st.get! w.toNat)

/-- `sortRestore` over its list of levels in processing order. -/
def restoreL : List UInt32 → U32Vec → UInt32 → U32Vec
  | [], st, _ => st
  | w :: L, st, pos => restoreL L (st.set! w.toNat (st.get! w.toNat - pos)) (st.get! w.toNat)

theorem take_succ_reverse (A : Array UInt32) (p : Nat) (hp : p < A.size) :
    (A.toList.take (p + 1)).reverse = A[p]! :: (A.toList.take p).reverse := by
  rw [← List.take_append_getElem (by simpa using hp), List.reverse_append, getElem!_pos A p hp]
  simp

theorem sortStarts_eq (A : Array UInt32) : ∀ p, p ≤ A.size → ∀ st pos,
    sortStarts A p st pos = startsL (A.toList.take p).reverse st pos
  | 0, _, _, _ => rfl
  | p + 1, hp, st, pos => by
    rw [sortStarts, take_succ_reverse A p (by omega), startsL]
    exact sortStarts_eq A p (by omega) _ _

theorem sortRestore_eq (A : Array UInt32) : ∀ p, p ≤ A.size → ∀ st pos,
    sortRestore A p st pos = restoreL (A.toList.take p).reverse st pos
  | 0, _, _, _ => rfl
  | p + 1, hp, st, pos => by
    rw [sortRestore, take_succ_reverse A p (by omega), restoreL]
    exact sortRestore_eq A p (by omega) _ _

/-! ### Blocks of levels -/

/-- The offset of the block of level `v` in the list of levels `L`, block sizes `f`. -/
def offs (f : Nat → Nat) : List UInt32 → Nat → Nat
  | [], _ => 0
  | w :: L, v => if w.toNat = v then 0 else f w.toNat + offs f L v

@[simp] theorem offs_self (f : Nat → Nat) (w : UInt32) (L : List UInt32) : offs f (w :: L) w.toNat = 0 := by
  simp [offs]

theorem offs_ne (f : Nat → Nat) (w : UInt32) (L : List UInt32) (v : Nat) (h : w.toNat ≠ v) :
    offs f (w :: L) v = f w.toNat + offs f L v := by
  simp [offs, h]

/-- The total size of the blocks of `L`. -/
def tot (f : Nat → Nat) : List UInt32 → Nat
  | [] => 0
  | w :: L => f w.toNat + tot f L

theorem offs_le (f : Nat → Nat) : ∀ (L : List UInt32) (w : UInt32), w ∈ L →
    offs f L w.toNat + f w.toNat ≤ tot f L
  | [], _, h => absurd h (by simp)
  | u :: L, w, h => by
    simp only [offs, tot]
    split
    · rename_i e; rw [← e]; omega
    · rcases List.mem_cons.mp h with rfl | h
      · rename_i e; exact absurd rfl e
      · have := offs_le f L w h; omega

theorem offs_disj (f : Nat → Nat) : ∀ (L : List UInt32), (L.map UInt32.toNat).Nodup →
    ∀ w ∈ L, ∀ w' ∈ L, w.toNat ≠ w'.toNat → ∀ k r, k < f w.toNat → r < f w'.toNat →
    offs f L w.toNat + k ≠ offs f L w'.toNat + r
  | [], _, _, h, _, _, _, _, _, _, _ => absurd h (by simp)
  | u :: L, hnd, w, hw, w', hw', hne, k, r, hk, hr => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases e : u.toNat = w.toNat
    · rw [← e, offs_self, offs_ne f u L _ (fun e' => hne (e.symm.trans e'))]
      rw [← e] at hk; omega
    · rw [offs_ne f u L _ e]
      by_cases e' : u.toNat = w'.toNat
      · rw [← e', offs_self]; rw [← e'] at hr; omega
      · rw [offs_ne f u L _ e']
        have h1 : w ∈ L := by rcases List.mem_cons.mp hw with rfl | h; exact absurd rfl e; exact h
        have h2 : w' ∈ L := by rcases List.mem_cons.mp hw' with rfl | h; exact absurd rfl e'; exact h
        have := offs_disj f L hnd.2 w h1 w' h2 hne k r hk hr
        omega

theorem flatMap_length (F : UInt32 → List Lit) (f : Nat → Nat) : ∀ (L : List UInt32),
    (∀ w ∈ L, (F w).length = f w.toNat) → (L.flatMap F).length = tot f L
  | [], _ => rfl
  | u :: L, h => by
    rw [List.flatMap_cons, List.length_append, h u (by simp), tot,
      flatMap_length F f L (fun w hw => h w (by simp [hw]))]

theorem flatMap_block (F : UInt32 → List Lit) (f : Nat → Nat) : ∀ (L : List UInt32),
    (L.map UInt32.toNat).Nodup → (∀ w ∈ L, (F w).length = f w.toNat) → ∀ q, q < tot f L →
    ∃ w ∈ L, offs f L w.toNat ≤ q ∧ q < offs f L w.toNat + f w.toNat ∧
      (L.flatMap F)[q]? = (F w)[q - offs f L w.toNat]?
  | [], _, _, q, hq => absurd hq (by simp [tot])
  | u :: L, hnd, hF, q, hq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hu := hF u (by simp)
    rw [List.flatMap_cons]
    by_cases hq1 : q < f u.toNat
    · refine ⟨u, by simp, ?_, ?_, ?_⟩ <;> rw [offs_self]
      · omega
      · omega
      · rw [List.getElem?_append_left (by omega), Nat.sub_zero]
    · simp only [tot] at hq
      obtain ⟨w, hw, h1, h2, h3⟩ := flatMap_block F f L hnd.2 (fun w hw => hF w (by simp [hw]))
        (q - f u.toNat) (by omega)
      have hne : u.toNat ≠ w.toNat := fun e => hnd.1 (e ▸ List.mem_map_of_mem hw)
      refine ⟨w, by simp [hw], ?_, ?_, ?_⟩ <;> rw [offs_ne f u L _ hne]
      · omega
      · omega
      · rw [List.getElem?_append_right (by omega), hu, h3]
        congr 1; omega

/-- Indicator sums over a list of distinct levels. -/
theorem tot_ind_zero (x : Nat) : ∀ (L : List UInt32), x ∉ L.map UInt32.toNat →
    tot (fun v => if (x == v) = true then 1 else 0) L = 0
  | [], _ => rfl
  | u :: L, h => by
    have hu : u.toNat ≠ x := fun e => h (by simp [← e])
    simp only [tot]
    rw [tot_ind_zero x L (fun h' => h (by simp [h']))]
    simp [Ne.symm hu]

theorem tot_ind_one (x : Nat) : ∀ (L : List UInt32), (L.map UInt32.toNat).Nodup → x ∈ L.map UInt32.toNat →
    tot (fun v => if (x == v) = true then 1 else 0) L = 1
  | [], _, h => absurd h (by simp)
  | u :: L, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [tot]
    by_cases e : u.toNat = x
    · subst e; rw [tot_ind_zero _ L hnd.1]; simp
    · have : x ∈ L.map UInt32.toNat := by
        rcases List.mem_cons.mp (by simpa using h : x ∈ u.toNat :: L.map UInt32.toNat) with h | h
        · exact absurd h.symm e
        · exact h
      rw [tot_ind_one x L hnd.2 this]; simp [Ne.symm e]

theorem tot_add (f g : Nat → Nat) : ∀ (L : List UInt32), tot (fun v => f v + g v) L = tot f L + tot g L
  | [] => rfl
  | u :: L => by simp only [tot]; rw [tot_add f g L]; omega

theorem tot_zero : ∀ (L : List UInt32), tot (fun _ => 0) L = 0
  | [] => rfl
  | u :: L => by simp only [tot]; rw [tot_zero L]

/-- The blocks of the levels of `T` cover `T`. -/
theorem tot_countP (lv : Lit → Nat) (L : List UInt32) (hnd : (L.map UInt32.toNat).Nodup) :
    ∀ (T : List Lit), (∀ y ∈ T, lv y ∈ L.map UInt32.toNat) →
    tot (fun v => T.countP (fun y => lv y == v)) L = T.length
  | [], _ => by simp only [List.countP_nil, List.length_nil]; exact tot_zero L
  | y :: T, h => by
    simp only [List.countP_cons, List.length_cons]
    rw [tot_add, tot_countP lv L hnd T (fun z hz => h z (by simp [hz])),
      tot_ind_one _ L hnd (h y (by simp))]

/-! ### The loops of `sort_deduced_clause` -/

theorem startsL_spec (f : Nat → Nat) : ∀ (L : List UInt32) (st : U32Vec) (pos : UInt32),
    (L.map UInt32.toNat).Nodup → (∀ w ∈ L, w.toNat < st.size) →
    (∀ w ∈ L, (st.get! w.toNat).toNat = f w.toNat) → pos.toNat + tot f L < 2 ^ 32 →
    (startsL L st pos).size = st.size ∧
    (∀ w ∈ L, ((startsL L st pos).get! w.toNat).toNat = pos.toNat + offs f L w.toNat) ∧
    (∀ v, v ∉ L.map UInt32.toNat → (startsL L st pos).get! v = st.get! v)
  | [], _, _, _, _, _, _ => ⟨rfl, fun _ h => absurd h (by simp), fun _ _ => rfl⟩
  | w :: L, st, pos, hnd, hsz, hf, hb => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hwL : w.toNat ∉ L.map UInt32.toNat := hnd.1
    have hw := hsz w (by simp)
    have hfw := hf w (by simp)
    simp only [tot] at hb
    have hpos : (pos + st.get! w.toNat).toNat = pos.toNat + f w.toNat := by
      rw [UInt32.toNat_add, hfw]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨i1, i2, i3⟩ := startsL_spec f L (st.set! w.toNat pos) (pos + st.get! w.toNat) hnd.2
      (fun w' hw' => by rw [U32Vec.size_set!]; exact hsz w' (by simp [hw']))
      (fun w' hw' => by
        have hne : w.toNat ≠ w'.toNat := fun e => hwL (e ▸ List.mem_map_of_mem hw')
        rw [U32Vec.get!_set!_ne _ _ _ _ hne]; exact hf w' (by simp [hw']))
      (by rw [hpos]; omega)
    refine ⟨by rw [startsL, i1, U32Vec.size_set!], fun w' hw' => ?_, fun v hv => ?_⟩
    · rw [startsL]
      by_cases e : w.toNat = w'.toNat
      · rw [← e, i3 _ hwL, U32Vec.get!_set!, ite_eq_left ⟨rfl, hw⟩]; simp [offs]
      · have hw'' : w' ∈ L := by
          rcases List.mem_cons.mp hw' with rfl | h
          · exact absurd rfl e
          · exact h
        rw [i2 w' hw'', hpos, offs, ite_eq_right e]; omega
    · rw [startsL, i3 v (fun h => hv (by simp [h])), U32Vec.get!_set!_ne]
      intro e; exact hv (by simp [e])

theorem restoreL_spec (f : Nat → Nat) : ∀ (L : List UInt32) (st : U32Vec) (pos : UInt32),
    (L.map UInt32.toNat).Nodup → (∀ w ∈ L, w.toNat < st.size) →
    (∀ w ∈ L, (st.get! w.toNat).toNat = pos.toNat + offs f L w.toNat + f w.toNat) →
    pos.toNat + tot f L < 2 ^ 32 →
    (restoreL L st pos).size = st.size ∧
    (∀ w ∈ L, ((restoreL L st pos).get! w.toNat).toNat = f w.toNat) ∧
    (∀ v, v ∉ L.map UInt32.toNat → (restoreL L st pos).get! v = st.get! v)
  | [], _, _, _, _, _, _ => ⟨rfl, fun _ h => absurd h (by simp), fun _ _ => rfl⟩
  | w :: L, st, pos, hnd, hsz, hf, hb => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hwL : w.toNat ∉ L.map UInt32.toNat := hnd.1
    have hw := hsz w (by simp)
    have hfw := hf w (by simp)
    rw [offs_self, Nat.add_zero] at hfw
    simp only [tot] at hb
    have hle : pos ≤ st.get! w.toNat := by rw [UInt32.le_iff_toNat_le, hfw]; omega
    have hsub : (st.get! w.toNat - pos).toNat = f w.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ hle, hfw]; omega
    obtain ⟨i1, i2, i3⟩ := restoreL_spec f L (st.set! w.toNat (st.get! w.toNat - pos)) (st.get! w.toNat) hnd.2
      (fun w' hw' => by rw [U32Vec.size_set!]; exact hsz w' (by simp [hw']))
      (fun w' hw' => by
        have hne : w.toNat ≠ w'.toNat := fun e => hwL (e ▸ List.mem_map_of_mem hw')
        rw [U32Vec.get!_set!_ne _ _ _ _ hne, hf w' (by simp [hw']), hfw, offs_ne f w L _ hne]; omega)
      (by rw [hfw]; omega)
    refine ⟨by rw [restoreL, i1, U32Vec.size_set!], fun w' hw' => ?_, fun v hv => ?_⟩
    · rw [restoreL]
      by_cases e : w.toNat = w'.toNat
      · rw [← e, i3 _ hwL, U32Vec.get!_set!, ite_eq_left ⟨rfl, hw⟩]; exact hsub
      · have hw'' : w' ∈ L := by
          rcases List.mem_cons.mp hw' with rfl | h
          · exact absurd rfl e
          · exact h
        exact i2 w' hw''
    · rw [restoreL, i3 v (fun h => hv (by simp [h])), U32Vec.get!_set!_ne]
      intro e; exact hv (by simp [e])

theorem getElem?_view (a : U32Vec) (q : Nat) (hq : q < a.size) : a.view[q]? = some (a.get! q) := by
  rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hq)]
  rfl

/-- The literal distribution loop: after `clause[1..i)`, the block of every level holds its
  literals among them, and the counter of the level points past them. -/
theorem sortWrite_blocks (s : Solver) (D : List UInt32) (hnd : (D.map UInt32.toNat).Nodup)
    (hcin : ∀ y ∈ s.clause.view.drop 1, (s.level' y).toNat ∈ D.map UInt32.toNat)
    (htot : 1 + tot (fun v => (s.clause.view.drop 1).countP (fun y => (s.level' y).toNat == v)) D = s.clause.size)
    (hbd : s.clause.size < 2 ^ 32) :
    ∀ (starts shadow : U32Vec) (i : Nat), 1 ≤ i → i ≤ s.clause.size →
    (∀ w ∈ D, w.toNat < starts.size) → shadow.size = s.clause.size →
    (∀ w ∈ D, (starts.get! w.toNat).toNat = 1 +
      offs (fun v => (s.clause.view.drop 1).countP (fun y => (s.level' y).toNat == v)) D w.toNat +
      ((s.clause.view.drop 1).take (i - 1)).countP (fun y => (s.level' y).toNat == w.toNat)) →
    (∀ w ∈ D, ∀ r, r < ((s.clause.view.drop 1).take (i - 1)).countP (fun y => (s.level' y).toNat == w.toNat) →
      some (shadow.get! (1 + offs (fun v => (s.clause.view.drop 1).countP (fun y => (s.level' y).toNat == v)) D w.toNat + r)) =
        (((s.clause.view.drop 1).take (i - 1)).filter (fun y => (s.level' y).toNat == w.toNat))[r]?) →
    (s.sortWrite starts shadow i s.clause.size).2.size = s.clause.size ∧
    (s.sortWrite starts shadow i s.clause.size).2.get! 0 = shadow.get! 0 ∧
    (∀ w ∈ D, ((s.sortWrite starts shadow i s.clause.size).1.get! w.toNat).toNat = 1 +
      offs (fun v => (s.clause.view.drop 1).countP (fun y => (s.level' y).toNat == v)) D w.toNat +
      (s.clause.view.drop 1).countP (fun y => (s.level' y).toNat == w.toNat)) ∧
    (∀ w ∈ D, ∀ r, r < (s.clause.view.drop 1).countP (fun y => (s.level' y).toNat == w.toNat) →
      some ((s.sortWrite starts shadow i s.clause.size).2.get!
        (1 + offs (fun v => (s.clause.view.drop 1).countP (fun y => (s.level' y).toNat == v)) D w.toNat + r)) =
        ((s.clause.view.drop 1).filter (fun y => (s.level' y).toNat == w.toNat))[r]?) := by
  generalize hT : s.clause.view.drop 1 = T at hcin htot ⊢
  generalize hf : (fun v => T.countP (fun y => (s.level' y).toNat == v)) = f at htot ⊢
  have hTl : T.length = s.clause.size - 1 := by rw [← hT]; simp
  intro starts shadow i
  fun_induction sortWrite s starts shadow i s.clause.size with
  | case1 starts shadow i hi lit level p ih =>
    intro hi1 _ hsz hsh hst hbl
    -- the literal `lit = T[i - 1]`
    have hTi : T[i - 1]? = some lit := by
      rw [← hT, List.getElem?_drop, show 1 + (i - 1) = i by omega, getElem?_view _ _ hi]
    have hlitT : lit ∈ T := List.mem_of_getElem? hTi
    have hpre : T.take (i + 1 - 1) = T.take (i - 1) ++ [lit] := by
      rw [show i + 1 - 1 = (i - 1) + 1 by omega, List.take_add_one, hTi]; rfl
    obtain ⟨wD, hwD, ewD⟩ := List.mem_map.mp (hcin lit hlitT)
    have hlev : level.toNat = wD.toNat := ewD.symm
    -- counts so far
    have hcp : (T.take (i - 1)).countP (fun y => (s.level' y).toNat == wD.toNat) + 1 ≤ f wD.toNat := by
      have h1 := (List.take_sublist (i + 1 - 1) T).countP_le (p := fun y => (s.level' y).toNat == wD.toNat)
      have h2 : ((s.level' lit).toNat == wD.toNat) = true := beq_iff_eq.mpr hlev
      rw [hpre, List.countP_append, List.countP_singleton, h2] at h1
      rw [← hf]; exact h1
    have hle := offs_le f D wD hwD
    have hp : p.toNat = 1 + offs f D wD.toNat + (T.take (i - 1)).countP (fun y => (s.level' y).toNat == wD.toNat) := by
      show (starts.get! level.toNat).toNat = _; rw [hlev]; exact hst wD hwD
    have hp1 : (p + 1).toNat = p.toNat + 1 := by
      rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    have hpn : p.toNat < s.clause.size := by omega
    have hS : ∀ w ∈ D, ((starts.set! level.toNat (p + 1)).get! w.toNat).toNat = 1 + offs f D w.toNat +
        (T.take (i + 1 - 1)).countP (fun y => (s.level' y).toNat == w.toNat) := by
      intro w hw
      rw [hpre, List.countP_append]
      by_cases e : wD.toNat = w.toNat
      · rw [← e, ← hlev, U32Vec.get!_set!, ite_eq_left ⟨rfl, by rw [hlev]; exact hsz wD hwD⟩, hp1, hp, hlev,
          List.countP_singleton, ite_eq_left (beq_iff_eq.mpr hlev : ((s.level' lit).toNat == wD.toNat) = true)]
        omega
      · rw [U32Vec.get!_set!_ne _ _ _ _ (by rw [hlev]; exact e), hst w hw]
        have : (s.level' lit).toNat ≠ w.toNat := by rw [show s.level' lit = level from rfl, hlev]; exact e
        simp [this]
    have hB : ∀ w ∈ D, ∀ r, r < (T.take (i + 1 - 1)).countP (fun y => (s.level' y).toNat == w.toNat) →
        some ((shadow.set! p.toNat lit).get! (1 + offs f D w.toNat + r)) =
          ((T.take (i + 1 - 1)).filter (fun y => (s.level' y).toNat == w.toNat))[r]? := by
      intro w hw r hr
      rw [hpre, List.filter_append]
      rw [hpre, List.countP_append] at hr
      by_cases e : wD.toNat = w.toNat
      · have hlw : ((s.level' lit).toNat == w.toNat) = true := by
          rw [show s.level' lit = level from rfl, hlev, e]; simp
        simp only [List.filter_cons, List.filter_nil, hlw, ite_true, List.countP_singleton] at hr ⊢
        rw [← e] at hr ⊢
        have hlen : ((T.take (i - 1)).filter (fun y => (s.level' y).toNat == wD.toNat)).length =
            (T.take (i - 1)).countP (fun y => (s.level' y).toNat == wD.toNat) := List.countP_eq_length_filter.symm
        by_cases er : r = (T.take (i - 1)).countP (fun y => (s.level' y).toNat == wD.toNat)
        · rw [U32Vec.get!_set!, ite_eq_left ⟨by omega, by omega⟩, List.getElem?_append_right (by omega)]
          rw [er, hlen, Nat.sub_self]; rfl
        · rw [U32Vec.get!_set!_ne _ _ _ _ (by omega), List.getElem?_append_left (by omega)]
          exact hbl wD hwD r (by omega)
      · have hlw : ((s.level' lit).toNat == w.toNat) = false := by
          rw [show s.level' lit = level from rfl, hlev]; simp [e]
        simp only [List.filter_cons, List.filter_nil, hlw, Bool.false_eq_true, ite_false, List.countP_singleton,
          Nat.add_zero, List.append_nil] at hr ⊢
        have hfw : (T.take (i - 1)).countP (fun y => (s.level' y).toNat == w.toNat) ≤ f w.toNat := by
          rw [← hf]; exact (List.take_sublist _ T).countP_le
        have hd := offs_disj f D hnd wD hwD w hw e
          ((T.take (i - 1)).countP (fun y => (s.level' y).toNat == wD.toNat)) r (by omega) (by omega)
        rw [U32Vec.get!_set!_ne _ _ _ _ (by omega)]
        exact hbl w hw r hr
    obtain ⟨o1, o2, o3, o4⟩ := ih (by omega) (by omega) (fun w hw => by rw [U32Vec.size_set!]; exact hsz w hw)
      (by rw [U32Vec.size_set!]; exact hsh) hS hB
    exact ⟨o1, by rw [o2, U32Vec.get!_set!_ne _ _ _ _ (by omega)], o3, o4⟩
  | case2 starts shadow i hi =>
    intro hi1 hin hsz hsh hst hbl
    have hi' : i = s.clause.size := by omega
    have htk : T.take (i - 1) = T := List.take_of_length_le (by omega)
    rw [htk] at hst hbl
    refine ⟨hsh, rfl, fun w hw => ?_, hbl⟩
    rw [hst w hw, ← hf]

theorem sortWrite_starts (s : Solver) (n : Nat) (v : Nat) :
    ∀ (starts shadow : U32Vec) (i : Nat),
    (s.sortWrite starts shadow i n).1.size = starts.size ∧
    ((∀ j, i ≤ j → j < n → (s.level' (s.clause.get! j)).toNat ≠ v) →
      (s.sortWrite starts shadow i n).1.get! v = starts.get! v) := by
  intro starts shadow i
  fun_induction sortWrite s starts shadow i n with
  | case1 starts shadow i hi lit level p ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [h1]; simp, fun h => ?_⟩
    rw [h2 (fun j hj1 hj2 => h j (by omega) hj2), U32Vec.get!_set!_ne _ _ _ _ (h i (Nat.le_refl _) hi)]
  | case2 => exact ⟨rfl, fun _ => rfl⟩

theorem get!_ge (a : U32Vec) (i : Nat) (h : a.size ≤ i) : a.get! i = 0 := by
  rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

/-- The sorted copy and the restored counters of `sort_deduced_clause`. -/
theorem sortShadow_spec (s : Solver) (fu : U32Vec) (h0 : 1 ≤ s.clause.size) (hbd : s.clause.size < 2 ^ 32)
    (hnd : s.levels.view.Nodup)
    (hcin : ∀ y ∈ s.clause.view.drop 1, (s.level' y).toNat ∈ s.levels.view.map UInt32.toNat)
    (hpos : ∀ v ∈ s.levels.view, fu.get! v.toNat ≠ 0)
    (hcnt : ∀ v ∈ s.levels.view, (fu.get! v.toNat).toNat =
      (s.clause.view.drop 1).countP (fun y => (s.level' y).toNat == v.toNat)) :
    (s.sortShadow fu).1.view = s.clause.get! 0 :: (s.levels.toArray.mergeSort.toList.reverse).flatMap
      (fun w => (s.clause.view.drop 1).filter (fun y => (s.level' y).toNat == w.toNat)) ∧
    (s.sortShadow fu).2.size = fu.size ∧ ∀ v, (s.sortShadow fu).2.get! v = fu.get! v := by
  have hAl : (s.levels.toArray.mergeSort).toList.Perm s.levels.view := by
    have e : s.levels.toArray.toList = s.levels.view := by simp [U32Vec.toArray, U32Vec.view]
    rw [← e]; exact Array.mergeSort_perm.toList
  generalize hA : s.levels.toArray.mergeSort = A at hAl
  have hDp : A.toList.reverse.Perm s.levels.view := (List.reverse_perm _).trans hAl
  have hnd' : (s.levels.view.map UInt32.toNat).Nodup :=
    List.Pairwise.map UInt32.toNat (fun a b hab e => hab (UInt32.toNat_inj.mp e)) hnd
  have hDnd : (A.toList.reverse.map UInt32.toNat).Nodup := ((hDp.map UInt32.toNat).nodup_iff).mpr hnd'
  have hDmap : ∀ v, v ∈ A.toList.reverse.map UInt32.toNat ↔ v ∈ s.levels.view.map UInt32.toNat :=
    fun v => (hDp.map UInt32.toNat).mem_iff
  have hDmem : ∀ w, w ∈ A.toList.reverse ↔ w ∈ s.levels.view := fun w => hDp.mem_iff
  have htk : ∀ (B : Array UInt32), B.toList.take B.size = B.toList := fun B => List.take_of_length_le (by simp)
  unfold sortShadow
  rw [hA]
  dsimp only
  rw [sortStarts_eq A A.size (Nat.le_refl _), sortRestore_eq A A.size (Nat.le_refl _), htk]
  generalize A.toList.reverse = D at hDp hDnd hDmap hDmem ⊢
  generalize hT : s.clause.view.drop 1 = T at hcin hcnt ⊢
  have hTl : T.length = s.clause.size - 1 := by rw [← hT]; simp
  have hcinD : ∀ y ∈ T, (s.level' y).toNat ∈ D.map UInt32.toNat := fun y hy => (hDmap _).mpr (hcin y hy)
  have htot : tot (fun v => T.countP (fun y => (s.level' y).toNat == v)) D = T.length :=
    tot_countP (fun y => (s.level' y).toNat) D hDnd T hcinD
  generalize hf : (fun v => T.countP (fun y => (s.level' y).toNat == v)) = f at htot
  have hfw : ∀ w ∈ D, (fu.get! w.toNat).toNat = f w.toNat := by
    intro w hw; rw [← hf, hcnt w ((hDmem w).mp hw)]
  have hszD : ∀ w ∈ D, w.toNat < fu.size := by
    intro w hw
    exact Classical.byContradiction fun h => hpos w ((hDmem w).mp hw) (get!_ge _ _ (by omega))
  obtain ⟨s1, s2, s3⟩ := startsL_spec f D fu 1 hDnd hszD hfw (by simp; omega)
  generalize startsL D fu 1 = st1 at s1 s2 s3
  generalize hsh0 : (U32Vec.replicate s.clause.size INVALID_LIT).set! 0 (s.clause.get! 0) = sh0
  have hsz0 : sh0.size = s.clause.size := by rw [← hsh0]; simp [U32Vec.size_replicate]
  have hsh00 : sh0.get! 0 = s.clause.get! 0 := by
    rw [← hsh0, U32Vec.get!_set!, ite_eq_left ⟨rfl, by rw [U32Vec.size_replicate]; omega⟩]
  have hW := sortWrite_blocks s D hDnd (by rw [hT]; exact hcinD) (by rw [hT, hf, htot]; omega) hbd st1 sh0 1
    (Nat.le_refl _) h0 (fun w hw => by rw [s1]; exact hszD w hw) hsz0
    (fun w hw => by rw [hT, hf, s2 w hw]; simp)
    (fun w hw r hr => by simp at hr)
  rw [hT, hf] at hW
  have hWs := fun v => sortWrite_starts s s.clause.size v st1 sh0 1
  generalize s.sortWrite st1 sh0 1 s.clause.size = R at hW hWs
  obtain ⟨st2, sh2⟩ := R
  obtain ⟨w1, w2, w3, w4⟩ := hW
  dsimp only at w1 w2 w3 w4 hWs ⊢
  have hsz2 : st2.size = fu.size := by rw [(hWs 0).1, s1]
  obtain ⟨r1, r2, r3⟩ := restoreL_spec f D st2 1 hDnd (fun w hw => by rw [hsz2]; exact hszD w hw)
    (fun w hw => by rw [w3 w hw, ← hf]; simp) (by simp; omega)
  have hF : ∀ w ∈ D, (T.filter (fun y => (s.level' y).toNat == w.toNat)).length = f w.toNat := by
    intro w _; rw [← hf]; exact List.countP_eq_length_filter.symm
  refine ⟨?_, by rw [r1, hsz2], fun v => ?_⟩
  · apply List.ext_getElem?
    intro q
    by_cases hq : q < s.clause.size
    · rw [getElem?_view _ _ (by rw [w1]; exact hq)]
      cases q with
      | zero => rw [w2, hsh00]; rfl
      | succ q =>
        rw [List.getElem?_cons_succ]
        obtain ⟨w, hw, h1, h2, h3⟩ := flatMap_block _ f D hDnd hF q (by omega)
        rw [h3]
        have hfw' : f w.toNat = T.countP (fun y => (s.level' y).toNat == w.toNat) := by rw [← hf]
        have := w4 w hw (q - offs f D w.toNat) (by omega)
        rw [show 1 + offs f D w.toNat + (q - offs f D w.toNat) = q + 1 by omega] at this
        exact this
    · rw [List.getElem?_eq_none (by simp [w1]; omega), List.getElem?_eq_none]
      rw [List.length_cons, flatMap_length _ f D hF]; omega
  · by_cases hv : v ∈ D.map UInt32.toNat
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      apply UInt32.toNat_inj.mp
      rw [r2 w hw, hfw w hw]
    · rw [r3 v hv, (hWs v).2 (fun j hj1 hj2 e => hv (by
        rw [← e]; exact hcinD _ (by rw [← hT]; exact get!_mem_drop _ 1 j hj1 hj2))), s3 v hv]

theorem mergeSort_rev_sorted (A : Array UInt32) :
    (A.mergeSort.toList.reverse).Pairwise (fun a b => b ≤ a) := by
  rw [Array.toList_mergeSort, List.pairwise_reverse]
  have := List.pairwise_mergeSort (le := fun a b : UInt32 => Decidable.decide (a ≤ b))
    (fun a b c h1 h2 => by simp at *; exact UInt32.le_trans h1 h2)
    (fun a b => by simp; exact UInt32.le_total a b) A.toList
  exact this.imp (fun h => by simpa using h)

theorem blocks_sorted (lv : Lit → Nat) (T : List Lit) :
    ∀ (D : List UInt32), D.Pairwise (fun a b => b ≤ a) →
    (D.flatMap (fun w => T.filter (fun y => lv y == w.toNat))).Pairwise (fun a b => lv b ≤ lv a) := by
  intro D hD
  rw [List.pairwise_flatMap]
  refine ⟨fun w _ => ?_, hD.imp (fun {a b} hab x hx y hy => ?_)⟩
  · apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    have := (List.mem_filter.mp hx).2; have := (List.mem_filter.mp hy).2
    simp at *; omega
  · have e1 := (List.mem_filter.mp hx).2; have e2 := (List.mem_filter.mp hy).2
    simp at e1 e2; rw [e1, e2]; exact UInt32.le_iff_toNat_le.mp hab

theorem blocks_nodup (lv : Lit → Nat) (T : List Lit) (hT : T.Nodup) :
    ∀ (D : List UInt32), D.Nodup →
    (D.flatMap (fun w => T.filter (fun y => lv y == w.toNat))).Nodup := by
  intro D hD
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨fun w _ => hT.filter _, hD.imp (fun {a b} hab x hx y hy e => ?_)⟩
  have e1 := (List.mem_filter.mp hx).2; have e2 := (List.mem_filter.mp hy).2
  simp at e1 e2; subst e; rw [e1] at e2; exact hab (UInt32.toNat_inj.mp e2)

theorem sortDeducedClause_spec (s : Solver) (h0 : 1 ≤ s.clause.size) (hbd : s.clause.size < 2 ^ 32)
    (hnd : s.levels.view.Nodup)
    (hcin : ∀ y ∈ s.clause.view.drop 1, s.lvl y ∈ s.levels.view.map UInt32.toNat)
    (hpos : ∀ v ∈ s.levels.view, s.frameUsed.get! v.toNat ≠ 0)
    (hcnt : ∀ v ∈ s.levels.view, (s.frameUsed.get! v.toNat).toNat =
      (s.clause.view.drop 1).countP (fun y => s.lvl y == v.toNat)) :
    ∃ sh st, s.sortDeducedClause = { s with clause := sh, frameUsed := st } ∧
      (∀ y ∈ sh.view, y ∈ s.clause.view) ∧ (∀ y ∈ s.clause.view, y ∈ sh.view) ∧
      st.size = s.frameUsed.size ∧ (∀ v, st.get! v = s.frameUsed.get! v) ∧
      sh.view[0]? = s.clause.view[0]? ∧ (sh.view.drop 1).Pairwise (fun a b => s.lvl b ≤ s.lvl a) ∧
      (s.clause.view.Nodup → sh.view.Nodup) := by
  obtain ⟨e1, e2, e3⟩ := sortShadow_spec { s with frameUsed := .empty } s.frameUsed h0 hbd hnd hcin hpos hcnt
  unfold sortDeducedClause
  dsimp only at e1 e2 e3 ⊢
  generalize sortShadow { s with frameUsed := .empty } s.frameUsed = R at e1 e2 e3 ⊢
  obtain ⟨sh, st⟩ := R
  dsimp only at e1 e2 e3 ⊢
  have hAl : (s.levels.toArray.mergeSort).toList.Perm s.levels.view := by
    have e : s.levels.toArray.toList = s.levels.view := by simp [U32Vec.toArray, U32Vec.view]
    rw [← e]; exact Array.mergeSort_perm.toList
  have hc0 : s.clause.view[0]? = some (s.clause.get! 0) := getElem?_view _ _ (by omega)
  have hnod : s.clause.view.Nodup → sh.view.Nodup := by
    intro hn
    cases hvw : s.clause.view with
    | nil => rw [hvw] at hc0; simp at hc0
    | cons a T =>
      rw [hvw] at hc0 hn; simp only [List.getElem?_cons_zero, Option.some.injEq] at hc0
      rw [List.nodup_cons] at hn
      have hT : s.clause.view.drop 1 = T := by rw [hvw]; rfl
      rw [e1, List.nodup_cons]
      refine ⟨fun hm => hn.1 ?_, ?_⟩
      · obtain ⟨w, _, hy⟩ := List.mem_flatMap.mp hm
        have := (List.mem_filter.mp hy).1; rw [hT] at this; rw [hc0]; exact this
      · rw [hT]; exact blocks_nodup _ _ hn.2 _ (((List.reverse_perm _).trans hAl).nodup_iff.mpr hnd)
  refine ⟨sh, st, rfl, fun y hy => ?_, fun y hy => ?_, e2, e3, by rw [e1, hc0]; rfl,
    by rw [e1]; exact blocks_sorted _ _ _ (mergeSort_rev_sorted _), hnod⟩
  · rw [e1] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact get!_mem_view _ _ (by omega)
    · obtain ⟨w, _, hy⟩ := List.mem_flatMap.mp hy
      exact List.mem_of_mem_drop (List.mem_filter.mp hy).1
  · rw [e1]
    obtain ⟨q, hq, rfl⟩ := mem_view_pos _ _ hy
    cases q with
    | zero => exact List.mem_cons_self
    | succ q =>
      have hyT := get!_mem_drop s.clause 1 (q + 1) (by omega) hq
      obtain ⟨w, hw, ew⟩ := List.mem_map.mp (hcin _ hyT)
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨w, ?_, List.mem_filter.mpr ⟨hyT, ?_⟩⟩)
      · have hAl : (s.levels.toArray.mergeSort).toList.Perm s.levels.view := by
          have e : s.levels.toArray.toList = s.levels.view := by simp [U32Vec.toArray, U32Vec.view]
          rw [← e]; exact Array.mergeSort_perm.toList
        exact ((List.reverse_perm _).trans hAl).mem_iff.mpr hw
      · show ((s.level' _).toNat == w.toNat) = true
        rw [show (s.level' (s.clause.get! (q + 1))).toNat = s.lvl (s.clause.get! (q + 1)) from rfl, ← ew]; simp

end Solver
end LeanKissat
