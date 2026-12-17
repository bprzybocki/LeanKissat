import LeanKissat.Proofs.Walk

/-!
# The saved binary clauses of dense mode are duplicate-free

`flush_large_watches` (dense.c) with saved irredundant binary clauses marks the other literals of
the binary watches of each literal and deletes the duplicated binary clauses, so the saved pairs
have no duplicates (`flushLargeWatchesIrredundant_nodup`).
-/

namespace LeanKissat
namespace Solver
namespace FlushNodup

/-- One round of the inner loop: the pairs `Q` pushed for `lit` so far start with `lit`, are
  duplicate-free and their second literals are marked, so a pushed pair (unmarked other literal)
  is new. -/
theorem run_nodup (lit : Lit) (lv : Value) (P0 : List (Lit × Lit)) :
    ∀ (R : List WEntry) (st : FLS) (Q : List (Lit × Lit)),
      st.1.size % 2 = 0 → pairsOf st.1 = P0 ++ Q →
      (∀ pr ∈ Q, pr.1 = lit ∧ st.2.1.get! pr.2.toNat ≠ 0) → Q.Nodup →
      (∀ b, WEntry.bin b ∈ R → b.toNat < st.2.1.size) →
      ∃ Q', pairsOf (flwRun lit lv st R).1 = P0 ++ Q' ∧ (∀ pr ∈ Q', pr.1 = lit) ∧ Q'.Nodup := by
  intro R
  induction R with
  | nil => intro st Q _ hQ hQ1 hQn _; exact ⟨Q, hQ, fun pr h => (hQ1 pr h).1, hQn⟩
  | cons e R ih =>
    intro st Q he hQ hQ1 hQn hb
    have hbR : ∀ b, WEntry.bin b ∈ R → b.toNat < st.2.1.size := fun b h => hb b (List.mem_cons_of_mem _ h)
    cases e with
    | large b r => exact ih st Q he hQ hQ1 hQn hbR
    | bin o =>
      rw [flwRun_bin]
      have ho : o.toNat < st.2.1.size := hb o (List.mem_cons_self ..)
      obtain ⟨irr, marks, s, marked⟩ := st
      dsimp only at he hQ hQ1 ho hbR ⊢
      unfold flwBin
      dsimp only
      split
      · split
        · exact ih _ Q he hQ hQ1 hQn hbR
        · rename_i hm
          have hm0 : marks.get! o.toNat = 0 := by simpa using hm
          have hkeep : ∀ pr ∈ Q, pr.1 = lit ∧ (marks.set! o.toNat 1).get! pr.2.toNat ≠ 0 := by
            intro pr hpr
            refine ⟨(hQ1 pr hpr).1, ?_⟩
            rw [ByteArray.get!_set!]
            split
            · decide
            · exact (hQ1 pr hpr).2
          have hbR' : ∀ b, WEntry.bin b ∈ R → b.toNat < (marks.set! o.toNat 1).size := by
            intro b h; rw [ByteArray.size_set!']; exact hbR b h
          split
          · rename_i hlt
            refine ih _ (Q ++ [(lit, o)]) ?_ ?_ ?_ ?_ hbR'
            · simp only [U32Vec.size_push]; omega
            · dsimp only; rw [pairsOf_push2 _ _ _ he, hQ, List.append_assoc]
            · intro pr hpr
              simp only [List.mem_append, List.mem_singleton] at hpr
              rcases hpr with hpr | hpr
              · exact hkeep pr hpr
              · subst hpr; refine ⟨rfl, ?_⟩; dsimp only; rw [ByteArray.get!_set!_self _ _ _ ho]; decide
            · refine List.nodup_append.mpr ⟨hQn, by simp, fun a ha b hb' => ?_⟩
              simp only [List.mem_singleton] at hb'
              subst hb'
              intro hab
              subst hab
              exact (hQ1 _ ha).2 hm0
          · exact ih _ Q he hQ hkeep hQn hbR'
      · exact ih _ Q he hQ hQ1 hQn hbR

/-- Invariant of the outer loop before literal `L`: `FLO` plus duplicate-free pairs whose first
  literals are below `L`. -/
def FLN (s : Solver) (L : Nat) (st : U32Vec × ByteArray × Array WVec × Solver) : Prop :=
  FLO s L st ∧ (pairsOf st.1).Nodup ∧ ∀ pr ∈ pairsOf st.1, pr.1.toNat < L

/-- One literal of the outer loop keeps the pairs duplicate-free. -/
theorem step_nodup {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (hmk : MarksClean s) (l : Nat)
    (hl : l < 2 * s.vars.toNat) (st : U32Vec × ByteArray × Array WVec × Solver) (h : FLN s l st) :
    (pairsOf (flwLoop (UInt32.ofNat l) (st.2.2.2.value (UInt32.ofNat l)) st.2.2.1[l]! 0 st.1 st.2.1 st.2.2.2
        #[]).1).Nodup ∧
      ∀ pr ∈ pairsOf (flwLoop (UInt32.ofNat l) (st.2.2.2.value (UInt32.ofNat l)) st.2.2.1[l]! 0 st.1 st.2.1
        st.2.2.2 #[]).1, pr.1.toNat < l + 1 := by
  obtain ⟨irr, marks, wss, s'⟩ := st
  obtain ⟨⟨_, f2, _, _, _, f6, f7, _, _⟩, hn, hb⟩ := h
  dsimp only at f2 f6 f7 hn hb ⊢
  have hvb := hs.ws.varsBound
  have hlit : (UInt32.ofNat l).toNat = l := by simp; omega
  generalize hlitd : UInt32.ofNat l = lit at hlit ⊢
  have hws : wss[l]! = s.watches[l]! := f6 l (Nat.le_refl _)
  have hR : parseWatches (wss[l]!).data.toList = s.entries lit := by
    rw [hws]; unfold entries watchesOf; rw [hlit]
  have hWok : WordsOK (wss[l]!).data.toList := by
    rw [hws]; have := hs.ws.words lit; unfold watchesOf at this; rw [hlit] at this; exact this
  have hloop := flw_loop lit (s'.value lit) (wss[l]!) (parseWatches (wss[l]!).data.toList)
    (irr, marks, s', #[]) 0 (by simp; exact (encode_parse _ hWok).symm) (parse_wf _)
  have hbnd : ∀ b, WEntry.bin b ∈ parseWatches (wss[l]!).data.toList → b.toNat < marks.size := by
    intro b hbin
    rw [hR] at hbin
    have hv := (hs.ws.bin lit b hbin).2.2.1
    unfold ValidLit at hv
    rw [IDX_toNat] at hv
    have := hmk.2
    omega
  obtain ⟨Q, hQ, hQ1, hQn⟩ := run_nodup lit (s'.value lit) (pairsOf irr) (parseWatches (wss[l]!).data.toList)
    (irr, marks, s', #[]) [] f7 (by simp) (fun pr hpr => by simp at hpr) List.nodup_nil hbnd
  rw [← hloop] at hQ
  rw [hQ]
  refine ⟨List.nodup_append.mpr ⟨hn, hQn, fun a ha b hb' hab => ?_⟩, fun pr hpr => ?_⟩
  · subst hab
    have h1 := hb a ha
    rw [hQ1 a hb', hlit] at h1
    omega
  · rcases List.mem_append.mp hpr with hpr | hpr
    · have := hb pr hpr; omega
    · rw [hQ1 pr hpr, hlit]; omega

end FlushNodup

theorem flushLargeWatchesIrredundant_nodup {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hmk : MarksClean s) : (pairsOf s.flushLargeWatchesIrredundant.1).Nodup := by
  unfold flushLargeWatchesIrredundant
  refine id_bind_inv (Q := FlushNodup.FLN s (2 * s.vars.toNat)) ?_ (fun st hst => hst.2.1)
  apply forIn_range_all (FlushNodup.FLN s) _ _ ?_ _ ?_
  · intro j st hj hst
    exact ⟨_, rfl, flo_step hs j hj st hst.1, FlushNodup.step_nodup hs hmk j hj st hst⟩
  · have hp0 : pairsOf U32Vec.empty = [] := rfl
    refine ⟨⟨rfl, rfl, hmk.1, rfl, fun j hj => absurd hj (by omega), fun _ _ => rfl, rfl, fun pr hpr => ?_,
      fun a b ha => absurd ha (by omega)⟩, ?_, fun pr hpr => ?_⟩
    · exact absurd hpr (by dsimp only; rw [hp0]; simp)
    · dsimp only; rw [hp0]; exact List.nodup_nil
    · exact absurd hpr (by dsimp only; rw [hp0]; simp)

end Solver
end LeanKissat
