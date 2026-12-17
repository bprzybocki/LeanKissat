import LeanKissat.Search.Learn
import LeanKissat.Proofs.Vec

/-
Learned clause minimization (`minimize.c`) and shrinking (`shrink.c`).
-/
namespace LeanKissat
namespace Solver

@[inline] def pushRemovable (s : Solver) (idx : UInt32) : Solver :=
  { (s.setABit idx ABits.removable true) with removable := s.removable.push idx }
@[inline] def pushPoisoned (s : Solver) (idx : UInt32) : Solver :=
  { (s.setABit idx ABits.poisoned true) with poisoned := s.poisoned.push idx }
@[inline] def pushShrinkable (s : Solver) (idx : UInt32) : Solver :=
  { (s.setABit idx ABits.shrinkable true) with shrinkable := s.shrinkable.push idx }
@[inline] def pushAnalyzed (s : Solver) (idx : UInt32) : Solver :=
  { (s.setABit idx ABits.analyzed true) with analyzed := s.analyzed.push idx }

/-- Port of `minimized_index` (minimize.c): `1` removable, `-1` not, `0` unknown. -/
def minimizedIndex (s : Solver) (minimizing : Bool) (idx : UInt32) (depth : Nat) : Int :=
  let level := s.levelIdx idx
  if level == 0 then 1
  else if s.abit idx ABits.removable && depth != 0 then 1
  else if s.reasonIdx idx == DECISION_REASON then -1
  else if s.abit idx ABits.poisoned then -1
  else if (minimizing || depth == 0) && s.frameUsedAt level ≤ 1 then -1
  else 0

/-- Mark `minimize[i..n)` as removable / poisoned. -/
def markMinimizeStack (s : Solver) (res : Bool) (i n : Nat) : Solver :=
  if _h : i < n then
    let idx := s.minimize.get! i
    let s := if res then s.pushRemovable idx else s.pushPoisoned idx
    s.markMinimizeStack res (i + 1) n
  else s
termination_by n - i

/-- Push the variables in `minimize[saved..]` as removable / poisoned and pop them. -/
def finishMinimizeStack (s : Solver) (saved : Nat) (res : Bool) : Solver :=
  let s := s.markMinimizeStack res saved s.minimize.size
  { s with minimize := s.minimize.shrink saved }

/-! ### The certificate of minimization

C follows the binary reason chain of `minimize_binary` without a bound
(`for (unsigned next = lit;;)`). It ends because the chain only continues from a false literal
above the root level with a binary reason, whose reason literal is false and was assigned
strictly earlier: the trail position (`assigned[idx].trail`) strictly decreases. The functions
below take this fact as an erased certificate (`MinCert`; `MinPre` with the literal false, which
C asserts in `minimize_literal`) and the chain recurses on the trail position. Minimization only
writes the `poisoned`/`removable` bits, its stacks and a counter, so the functions return the
fields the certificate reads unchanged (`MinFrame`). -/

/-- The fields minimization never writes: the assignment, levels, reasons, trail positions,
  binary flags and the arena. -/
structure AsgFrame (t s : Solver) : Prop where
  values : t.asg.values = s.asg.values
  aLevel : t.asg.aLevel = s.asg.aLevel
  aReason : t.asg.aReason = s.asg.aReason
  aTrail : t.asg.aTrail = s.asg.aTrail
  binary : ∀ i, t.isBinaryReason i = s.isBinaryReason i
  arena : t.arena = s.arena

/-- `AsgFrame` and the clause buffer. -/
structure MinFrame (t s : Solver) : Prop extends AsgFrame t s where
  clause : t.clause = s.clause

theorem AsgFrame.refl (s : Solver) : AsgFrame s s := ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

theorem AsgFrame.trans {a b c : Solver} (h1 : AsgFrame a b) (h2 : AsgFrame b c) : AsgFrame a c :=
  ⟨h1.values.trans h2.values, h1.aLevel.trans h2.aLevel, h1.aReason.trans h2.aReason,
   h1.aTrail.trans h2.aTrail, fun i => (h1.binary i).trans (h2.binary i), h1.arena.trans h2.arena⟩

theorem MinFrame.refl (s : Solver) : MinFrame s s := ⟨AsgFrame.refl s, rfl⟩

theorem MinFrame.trans {a b c : Solver} (h1 : MinFrame a b) (h2 : MinFrame b c) : MinFrame a c :=
  ⟨h1.toAsgFrame.trans h2.toAsgFrame, h1.clause.trans h2.clause⟩

theorem AsgFrame.valueEq {t s : Solver} (h : AsgFrame t s) : t.value = s.value :=
  funext fun l => by show t.asg.values.get! l.toNat = s.asg.values.get! l.toNat; rw [h.values]

/-- The certificate: for a false literal above the root level, a binary reason literal is false
  and earlier on the trail, and the other literals of a large reason clause are false. -/
def MinCert (s : Solver) : Prop :=
  ∀ lit, s.value lit = VAL_FALSE → s.levelIdx (IDX lit) ≠ 0 →
    (s.isBinaryReason (IDX lit) = true →
      s.value (s.reasonIdx (IDX lit)) = VAL_FALSE ∧
        (s.trailIdx (IDX (s.reasonIdx (IDX lit)))).toNat < (s.trailIdx (IDX lit)).toNat) ∧
    (s.isBinaryReason (IDX lit) = false → s.reasonIdx (IDX lit) ≠ DECISION_REASON →
      ∀ k, k < (s.arena.size (s.reasonIdx (IDX lit))).toNat →
        s.arena.lit (s.reasonIdx (IDX lit)) k ≠ NOT lit →
          s.value (s.arena.lit (s.reasonIdx (IDX lit)) k) = VAL_FALSE)

/-- The precondition of `minimize_literal`: the certificate, and the literal is false. -/
def MinPre (s : Solver) (lit : Lit) : Prop := MinCert s ∧ s.value lit = VAL_FALSE

theorem MinCert.frame {t s : Solver} (h : AsgFrame t s) (hc : MinCert s) : MinCert t := by
  have e2 : t.levelIdx = s.levelIdx := funext fun i => by unfold levelIdx; rw [h.aLevel]
  have e3 : t.reasonIdx = s.reasonIdx := funext fun i => by unfold reasonIdx; rw [h.aReason]
  have e4 : t.trailIdx = s.trailIdx := funext fun i => by unfold trailIdx; rw [h.aTrail]
  have e5 : t.isBinaryReason = s.isBinaryReason := funext h.binary
  unfold MinCert; rw [h.valueEq, e2, e3, e4, e5, h.arena]; exact hc

theorem MinCert.bin {s : Solver} (hc : MinCert s) {lit : Lit} (hf : s.value lit = VAL_FALSE)
    (hl : s.levelIdx (IDX lit) ≠ 0) (hb : s.isBinaryReason (IDX lit) = true) :
    s.value (s.reasonIdx (IDX lit)) = VAL_FALSE ∧
      (s.trailIdx (IDX (s.reasonIdx (IDX lit)))).toNat < (s.trailIdx (IDX lit)).toNat :=
  (hc lit hf hl).1 hb

theorem MinCert.large {s : Solver} (hc : MinCert s) {lit : Lit} (hf : s.value lit = VAL_FALSE)
    (hl : s.levelIdx (IDX lit) ≠ 0) (hb : s.isBinaryReason (IDX lit) = false)
    (hd : s.reasonIdx (IDX lit) ≠ DECISION_REASON) :
    ∀ k, k < (s.arena.size (s.reasonIdx (IDX lit))).toNat →
      s.arena.lit (s.reasonIdx (IDX lit)) k ≠ NOT lit →
        s.value (s.arena.lit (s.reasonIdx (IDX lit)) k) = VAL_FALSE :=
  (hc lit hf hl).2 hb hd

/-- `minimized_index` is `0` only above the root level and on non-decisions. -/
theorem minimizedIndex_zero_c {s : Solver} {m : Bool} {idx : UInt32} {d : Nat}
    (hz : ¬ (s.minimizedIndex m idx d != 0) = true) :
    s.levelIdx idx ≠ 0 ∧ s.reasonIdx idx ≠ DECISION_REASON := by
  unfold minimizedIndex at hz
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
  constructor
  · intro h0; simp [h0] at hz
  · intro hd
    by_cases h0 : s.levelIdx idx = 0
    · simp [h0] at hz
    by_cases hr : (s.abit idx ABits.removable && d != 0) = true
    · simp [h0, hr] at hz
    · simp [h0, hr, hd] at hz

private theorem u8_or_and_c (w b c : UInt8) (h : b &&& c = 0) : ((w ||| b) &&& c) = (w &&& c) := by
  bv_k
private theorem u8_andnot_and_c (w b c : UInt8) (h : b &&& c = 0) : ((w &&& ~~~b) &&& c) = (w &&& c) := by
  bv_k

/-- Setting a bit other than `binary` keeps the binary flags. -/
theorem setABit_binary (s : Solver) (idx i : UInt32) (b : UInt8) (on : Bool)
    (hb : b &&& ABits.binary = 0) : (s.setABit idx b on).isBinaryReason i = s.isBinaryReason i := by
  simp only [isBinaryReason, abit, abits, setABit]
  rw [ByteArray.get!_set!]
  by_cases e : idx.toNat = i.toNat ∧ idx.toNat < s.asg.aBits.size
  · rw [ite_eq_left_iff.mpr (fun h => absurd e h), ← e.1]
    cases on
    · simp only [Bool.false_eq_true, ite_false]; rw [u8_andnot_and_c _ _ _ hb]
    · simp only [ite_true]; rw [u8_or_and_c _ _ _ hb]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h e)]

theorem setABit_frame (s : Solver) (idx : UInt32) (b : UInt8) (on : Bool)
    (hb : b &&& ABits.binary = 0) : MinFrame (s.setABit idx b on) s :=
  ⟨⟨rfl, rfl, rfl, rfl, fun i => setABit_binary s idx i b on hb, rfl⟩, rfl⟩

theorem pushPoisoned_frame (s : Solver) (idx : UInt32) : MinFrame (s.pushPoisoned idx) s :=
  ⟨⟨rfl, rfl, rfl, rfl, fun i => setABit_binary s idx i ABits.poisoned true (by decide), rfl⟩, rfl⟩

theorem pushRemovable_frame (s : Solver) (idx : UInt32) : MinFrame (s.pushRemovable idx) s :=
  ⟨⟨rfl, rfl, rfl, rfl, fun i => setABit_binary s idx i ABits.removable true (by decide), rfl⟩, rfl⟩

theorem pushShrinkable_frame (s : Solver) (idx : UInt32) : MinFrame (s.pushShrinkable idx) s :=
  ⟨⟨rfl, rfl, rfl, rfl, fun i => setABit_binary s idx i ABits.shrinkable true (by decide), rfl⟩, rfl⟩

theorem MinFrame.setMinimize (s : Solver) (v : U32Vec) : MinFrame { s with minimize := v } s :=
  ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩

theorem MinFrame.ticks (s : Solver) (c : Bool) : MinFrame (if c then INC! s search_ticks else s) s := by
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩
  · exact MinFrame.refl s

theorem MinFrame.dite {c : Prop} [Decidable c] {s : Solver} {f : ¬ c → Solver}
    (h : ∀ hc, MinFrame (f hc) s) : MinFrame (if hc : c then s else f hc) s := by
  split
  · exact MinFrame.refl s
  · exact h _

theorem markMinimizeStack_frame (s : Solver) (res : Bool) (i n : Nat) :
    MinFrame (s.markMinimizeStack res i n) s := by
  fun_induction s.markMinimizeStack res i n with
  | case1 s i hi idx s' ih =>
    refine ih.trans ?_
    cases res
    · exact pushPoisoned_frame _ _
    · exact pushRemovable_frame _ _
  | case2 s i hi => exact MinFrame.refl s

theorem finishMinimizeStack_frame (s : Solver) (saved : Nat) (res : Bool) :
    MinFrame (s.finishMinimizeStack saved res) s := by
  unfold finishMinimizeStack
  exact (MinFrame.setMinimize _ _).trans (markMinimizeStack_frame s res saved s.minimize.size)

/-- The literals of a reason clause `ref` from position `i` that are not `notLit` are false. -/
def RefFalse (s : Solver) (ref : Ref) (notLit : Lit) (i n : Nat) : Prop :=
  ∀ k, i ≤ k → k < n → s.arena.lit ref k ≠ notLit → s.value (s.arena.lit ref k) = VAL_FALSE

theorem RefFalse.frame {t s : Solver} (h : AsgFrame t s) {ref : Ref} {notLit : Lit} {i n : Nat}
    (hl : RefFalse s ref notLit i n) : RefFalse t ref notLit i n := by
  unfold RefFalse; rw [h.valueEq, h.arena]; exact hl

mutual

/-- Port of `minimize_literal` (minimize.c). `maxDepth = minimizedepth`. -/
def minimizeLiteral (s : Solver) (minimizing : Bool) (maxDepth : Nat) (lit : Lit)
    (depth : Nat) (hc : MinCert s) (hf : s.value lit = VAL_FALSE) :
    {r : Bool × Solver // MinFrame r.2 s} :=
  if h : depth ≥ maxDepth then ⟨(false, s), MinFrame.refl s⟩ else
  let idx := IDX lit
  let tmp := s.minimizedIndex minimizing idx depth
  if hp : tmp > 0 then ⟨(true, s), MinFrame.refl s⟩
  else if hn : tmp < 0 then ⟨(false, s), MinFrame.refl s⟩
  else
    have hz : ¬ (s.minimizedIndex minimizing (IDX lit) depth != 0) = true := by
      have a : ¬ s.minimizedIndex minimizing (IDX lit) depth > 0 := hp
      have b : ¬ s.minimizedIndex minimizing (IDX lit) depth < 0 := hn
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]; omega
    match
      (if hb : s.isBinaryReason idx then
        minimizeBinary s minimizing maxDepth (s.reasonIdx idx) depth (by omega) hc
          (hc.bin hf (minimizedIndex_zero_c hz).1 hb).1
      else minimizeReference s minimizing maxDepth (s.reasonIdx idx) lit depth (by omega) hc
          (hc.large hf (minimizedIndex_zero_c hz).1 (by simpa using hb) (minimizedIndex_zero_c hz).2) :
        {r : Bool × Solver // MinFrame r.2 s}) with
    | ⟨(res, s'), hr⟩ =>
      if depth == 0 then ⟨(res, s'), hr⟩
      else if !res then ⟨(res, s'.pushPoisoned idx), (pushPoisoned_frame s' idx).trans hr⟩
      else if !s'.abit idx ABits.removable then
        ⟨(res, s'.pushRemovable idx), (pushRemovable_frame s' idx).trans hr⟩
      else ⟨(res, s'), hr⟩
termination_by (maxDepth + 2 - depth, 2, 0)

/-- Port of `minimize_reference` (minimize.c). -/
def minimizeReference (s : Solver) (minimizing : Bool) (maxDepth : Nat) (ref : Ref)
    (lit : Lit) (depth : Nat) (hd : depth ≤ maxDepth) (hc : MinCert s)
    (hl : ∀ k, k < (s.arena.size ref).toNat → s.arena.lit ref k ≠ NOT lit →
      s.value (s.arena.lit ref k) = VAL_FALSE) :
    {r : Bool × Solver // MinFrame r.2 s} :=
  let notLit := NOT lit
  let s1 := if s.options.minimizeticks != 0 then INC! s search_ticks else s
  have h1 : MinFrame s1 s := MinFrame.ticks s _
  match minimizeRefLoop s1 minimizing maxDepth ref notLit depth hd (s1.arena.size ref).toNat 0
      (hc.frame h1.toAsgFrame)
      ((show RefFalse s ref notLit 0 (s.arena.size ref).toNat from fun k _ hk => hl k hk).frame
        h1.toAsgFrame |> fun h => by rw [h1.arena]; exact h) with
  | ⟨r, hr⟩ => ⟨r, hr.trans h1⟩
termination_by (maxDepth + 2 - depth, 1, 0)

/-- The literal loop of `minimize_reference`. -/
def minimizeRefLoop (s : Solver) (minimizing : Bool) (maxDepth : Nat) (ref : Ref)
    (notLit : Lit) (depth : Nat) (hd : depth ≤ maxDepth) (n i : Nat) (hc : MinCert s)
    (hl : RefFalse s ref notLit i n) : {r : Bool × Solver // MinFrame r.2 s} :=
  if _hi : i < n then
    let other := s.arena.lit ref i
    if he : other == notLit then
      minimizeRefLoop s minimizing maxDepth ref notLit depth hd n (i + 1) hc
        (fun k hk => hl k (by omega))
    else
      match minimizeLiteral s minimizing maxDepth other (depth + 1) hc
          (hl i (Nat.le_refl _) _hi (by simpa using he)) with
      | ⟨(ok, s'), hr⟩ =>
        if !ok then ⟨(false, s'), hr⟩
        else
          match minimizeRefLoop s' minimizing maxDepth ref notLit depth hd n (i + 1)
              (hc.frame hr.toAsgFrame) (fun k hk => (hl.frame hr.toAsgFrame) k (by omega)) with
          | ⟨r, hr'⟩ => ⟨r, hr'.trans hr⟩
  else ⟨(true, s), MinFrame.refl s⟩
termination_by (maxDepth + 2 - depth, 0, n - i)

/-- Port of `minimize_binary` (minimize.c): follow the binary reason chain. -/
def minimizeBinary (s : Solver) (minimizing : Bool) (maxDepth : Nat) (lit : Lit)
    (depth : Nat) (hd : depth < maxDepth) (hc : MinCert s) (hf : s.value lit = VAL_FALSE) :
    {r : Bool × Solver // MinFrame r.2 s} :=
  let saved := s.minimize.size
  match minimizeBinaryChain s minimizing maxDepth lit depth hd hc hf with
  | ⟨(res, s'), hr⟩ =>
    ⟨(res, s'.finishMinimizeStack saved res), (finishMinimizeStack_frame s' saved res).trans hr⟩
termination_by (maxDepth + 2 - depth, 1, (s.trailIdx (IDX lit)).toNat + 1)

/-- The loop of `minimize_binary` (`for (unsigned next = lit;;)`): the trail position of `next`
  decreases (`MinCert`). -/
def minimizeBinaryChain (s : Solver) (minimizing : Bool) (maxDepth : Nat) (next : Lit)
    (depth : Nat) (hd : depth < maxDepth) (hc : MinCert s) (hf : s.value next = VAL_FALSE) :
    {r : Bool × Solver // MinFrame r.2 s} :=
  let idx := IDX next
  let tmp := s.minimizedIndex minimizing idx 1
  if hz : tmp != 0 then ⟨(tmp > 0, s), MinFrame.refl s⟩
  else
    let s1 : Solver := { s with minimize := s.minimize.push idx }
    if hb : !s1.isBinaryReason idx then
      have hb2 : s1.isBinaryReason idx = false := by simpa using hb
      match minimizeReference s1 minimizing maxDepth (s1.reasonIdx idx) next (depth + 1) (by omega) hc
          (hc.large hf (minimizedIndex_zero_c hz).1 hb2 (minimizedIndex_zero_c hz).2) with
      | ⟨r, hr⟩ => ⟨r, hr.trans (MinFrame.setMinimize s _)⟩
    else
      have hb2 : s1.isBinaryReason idx = true := by simpa using hb
      match minimizeBinaryChain s1 minimizing maxDepth (s1.reasonIdx idx) depth hd hc
          (hc.bin hf (minimizedIndex_zero_c hz).1 hb2).1 with
      | ⟨r, hr⟩ => ⟨r, hr.trans (MinFrame.setMinimize s _)⟩
termination_by (maxDepth + 2 - depth, 1, (s.trailIdx (IDX next)).toNat)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Prod.Lex.right _ (hc.bin hf (minimizedIndex_zero_c hz).1 hb2).2)

end

/-- Port of `kissat_minimize_literal` (minimize.c). -/
@[inline] def minimizeLiteralTop (s : Solver) (lit : Lit) (litInClause : Bool) (h : MinPre s lit) :
    {r : Bool × Solver // MinFrame r.2 s} :=
  s.minimizeLiteral false s.options.minimizedepth lit (if litInClause then 0 else 1) h.1 h.2

/-- Clear bit `b` of the variables `v[i..n)`. -/
def clearBitsUp (s : Solver) (v : U32Vec) (b : UInt8) (i n : Nat) : Solver :=
  if _h : i < n then (s.setABit (v.get! i) b false).clearBitsUp v b (i + 1) n
  else s
termination_by n - i

/-- Clear bit `b` of the variables `v[n-1-i], …, v[0]` for `i` from `k` (in this order). -/
def clearBitsDown (s : Solver) (v : U32Vec) (b : UInt8) (n k : Nat) : Solver :=
  if _h : k < n then (s.setABit (v.get! (n - 1 - k)) b false).clearBitsDown v b n (k + 1)
  else s
termination_by n - k

/-- `clearBitsUp` on the assignment bits alone. -/
def clearBitsUpBytes (bits : ByteArray) (v : U32Vec) (b : UInt8) (i n : Nat) : ByteArray :=
  if _h : i < n then
    let idx := (v.get! i).toNat
    clearBitsUpBytes (bits.set! idx (bits.get! idx &&& ~~~b)) v b (i + 1) n
  else bits
termination_by n - i

/-- `clearBitsDown` on the assignment bits alone. -/
def clearBitsDownBytes (bits : ByteArray) (v : U32Vec) (b : UInt8) (n k : Nat) : ByteArray :=
  if _h : k < n then
    let idx := (v.get! (n - 1 - k)).toNat
    clearBitsDownBytes (bits.set! idx (bits.get! idx &&& ~~~b)) v b n (k + 1)
  else bits
termination_by n - k

/-- Executable version of `clearBitsUp`; see `clearBitsUp_eq_clearBitsUpFast`. -/
def clearBitsUpFast (s : Solver) (v : U32Vec) (b : UInt8) (i n : Nat) : Solver :=
  let a := s.asg
  let s := { s with asg := {} }
  let bits := a.aBits
  let a := { a with aBits := .empty }
  { s with asg := { a with aBits := clearBitsUpBytes bits v b i n } }

/-- Executable version of `clearBitsDown`; see `clearBitsDown_eq_clearBitsDownFast`. -/
def clearBitsDownFast (s : Solver) (v : U32Vec) (b : UInt8) (n k : Nat) : Solver :=
  let a := s.asg
  let s := { s with asg := {} }
  let bits := a.aBits
  let a := { a with aBits := .empty }
  { s with asg := { a with aBits := clearBitsDownBytes bits v b n k } }

private theorem clearBitsUp_bytes (s : Solver) (v : U32Vec) (b : UInt8) (i n : Nat) :
    s.clearBitsUp v b i n =
      { s with asg := { s.asg with aBits := clearBitsUpBytes s.asg.aBits v b i n } } := by
  fun_induction s.clearBitsUp v b i n with
  | case1 s i hi ih =>
    rw [ih]
    conv => rhs; unfold clearBitsUpBytes
    rw [dite_eq_left hi]
    rfl
  | case2 s i hi =>
    conv => rhs; unfold clearBitsUpBytes
    rw [dite_eq_right hi]

private theorem clearBitsDown_bytes (s : Solver) (v : U32Vec) (b : UInt8) (n k : Nat) :
    s.clearBitsDown v b n k =
      { s with asg := { s.asg with aBits := clearBitsDownBytes s.asg.aBits v b n k } } := by
  fun_induction s.clearBitsDown v b n k with
  | case1 s k hk ih =>
    rw [ih]
    conv => rhs; unfold clearBitsDownBytes
    rw [dite_eq_left hk]
    rfl
  | case2 s k hk =>
    conv => rhs; unfold clearBitsDownBytes
    rw [dite_eq_right hk]

/-- The compiler runs `clearBitsUpFast`; proofs reason about `clearBitsUp`. -/
@[csimp] theorem clearBitsUp_eq_clearBitsUpFast : @clearBitsUp = @clearBitsUpFast := by
  funext s v b i n
  rw [clearBitsUp_bytes]
  rfl

/-- The compiler runs `clearBitsDownFast`; proofs reason about `clearBitsDown`. -/
@[csimp] theorem clearBitsDown_eq_clearBitsDownFast : @clearBitsDown = @clearBitsDownFast := by
  funext s v b n k
  rw [clearBitsDown_bytes]
  rfl

/-- Port of `kissat_reset_poisoned` (minimize.c). -/
def resetPoisoned (s : Solver) : Solver :=
  let s := s.clearBitsUp s.poisoned ABits.poisoned 0 s.poisoned.size
  { s with poisoned := s.poisoned.clear }

/-- The compaction loop of `compactClause`. -/
def compactLoop (c : U32Vec) (p q : Nat) : U32Vec × Nat :=
  if _h : p < c.size then
    let lit := c.get! p
    if lit != INVALID_LIT then compactLoop (c.set! q lit) (p + 1) (q + 1)
    else compactLoop c (p + 1) q
  else (c, q)
termination_by c.size - p
decreasing_by all_goals simp_all [U32Vec.size_set!]; omega

/-- Remove `INVALID_LIT` entries from `s.clause`. -/
def compactClause (s : Solver) : Solver :=
  let c := s.clause
  let s := { s with clause := .empty }
  let (c, q) := compactLoop c 0 0
  { s with clause := c.shrink q }

/-- Mark the variables of `clause[i..n)` as removable. -/
def markClauseRemovable (s : Solver) (i n : Nat) : Solver :=
  if _h : i < n then (s.pushRemovable (IDX (s.clause.get! i))).markClauseRemovable (i + 1) n
  else s
termination_by n - i

theorem markClauseRemovable_frame (s : Solver) (i n : Nat) : MinFrame (s.markClauseRemovable i n) s := by
  fun_induction s.markClauseRemovable i n with
  | case1 s i _ ih => exact ih.trans (pushRemovable_frame s _)
  | case2 => exact MinFrame.refl _

/-- All literals of the clause buffer are false (the deduced clause, `DFinal`). -/
def ClauseFalse (s : Solver) : Prop := ∀ q, q < s.clause.size → s.value (s.clause.get! q) = VAL_FALSE

theorem AsgFrame.setClause (s : Solver) (c : U32Vec) : AsgFrame { s with clause := c } s :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

theorem AsgFrame.setClauseIf (s : Solver) (b : Bool) (c : U32Vec) :
    AsgFrame (if b then { s with clause := c } else s) s := by
  split
  · exact AsgFrame.setClause s c
  · exact AsgFrame.refl s

theorem setClauseIf_get (s : Solver) (b : Bool) (p q : Nat) (v : UInt32) (h : p ≠ q) :
    (if b then { s with clause := s.clause.set! p v } else s).clause.get! q = s.clause.get! q := by
  split
  · exact U32Vec.get!_set!_ne _ _ _ _ h
  · rfl

/-- The minimization loop of `kissat_minimize_clause`: `for (p = end; --p > lits;)`, i.e.
  positions `i - 1, …, 1`. The literals are false (`MinPre`). -/
def minimizeDown (s : Solver) : (i : Nat) → MinCert s →
    (∀ q, q < i → s.value (s.clause.get! q) = VAL_FALSE) → Solver
  | 0, _, _ => s
  | 1, _, _ => s
  | i + 2, hc, hl =>
    let lit := s.clause.get! (i + 1)
    match s.minimizeLiteral true s.options.minimizedepth lit 0 hc (hl (i + 1) (by omega)) with
    | ⟨(ok, s'), hr⟩ =>
      minimizeDown (if ok then { s' with clause := s'.clause.set! (i + 1) INVALID_LIT } else s') (i + 1)
        (hc.frame ((AsgFrame.setClauseIf s' ok _).trans hr.toAsgFrame))
        (fun q hq => by
          rw [((AsgFrame.setClauseIf s' ok _).trans hr.toAsgFrame).valueEq,
            setClauseIf_get s' ok (i + 1) q _ (by omega), hr.clause]
          exact hl q (by omega))

/-- Port of `kissat_minimize_clause` (minimize.c). The literals of the clause are false. -/
def minimizeClause (s : Solver) (hc : MinCert s) (hl : ClauseFalse s) : Solver :=
  let n := s.clause.size
  let s1 := s.markClauseRemovable 0 n
  if s1.options.shrink > 2 then s1
  else
    let s2 := (s1.minimizeDown n (hc.frame (markClauseRemovable_frame s 0 n).toAsgFrame)
      (fun q hq => by
        rw [(markClauseRemovable_frame s 0 n).valueEq, (markClauseRemovable_frame s 0 n).clause]
        exact hl q hq)).compactClause
    -- ADD (literals_minimized, ...): METRIC
    s2.resetPoisoned

/-! ### `shrink.c` -/

def resetShrinkable (s : Solver) : Solver :=
  let s := s.clearBitsDown s.shrinkable ABits.shrinkable s.shrinkable.size 0
  { s with shrinkable := s.shrinkable.clear }

/-- The loop of `markShrinkableAsRemovable` over `shrinkable[n-1-k], …, shrinkable[0]`. -/
def markShrinkableLoop (s : Solver) (n k : Nat) : Solver :=
  if _h : k < n then
    let idx := s.shrinkable.get! (n - 1 - k)
    let s := s.setABit idx ABits.shrinkable false
    let s := if !s.abit idx ABits.removable then s.pushRemovable idx else s
    s.markShrinkableLoop n (k + 1)
  else s
termination_by n - k

def markShrinkableAsRemovable (s : Solver) : Solver :=
  let s := s.markShrinkableLoop s.shrinkable.size 0
  { s with shrinkable := s.shrinkable.clear }

/-- Port of `shrink_literal` (shrink.c): `0`, `1` or `-1`. The literal is false (`MinPre`), as
  `kissat_minimize_literal` needs. -/
def shrinkLiteral (s : Solver) (level : UInt32) (lit : Lit) (h : MinPre s lit) :
    {r : Int × Solver // MinFrame r.2 s} :=
  let idx := IDX lit
  let alevel := s.levelIdx idx
  if alevel == 0 then ⟨(0, s), MinFrame.refl s⟩
  else if s.abit idx ABits.shrinkable then ⟨(0, s), MinFrame.refl s⟩
  else if alevel < level then
    if s.abit idx ABits.removable then ⟨(0, s), MinFrame.refl s⟩
    else if s.options.shrink > 2 then
      match s.minimizeLiteralTop lit false h with
      | ⟨(ok, s'), hr⟩ => if ok then ⟨(0, s'), hr⟩ else ⟨(-1, s'), hr⟩
    else ⟨(-1, s), MinFrame.refl s⟩
  else ⟨(1, s.pushShrinkable idx), pushShrinkable_frame s idx⟩

/-- Replace the literals of `clause[p..e)` by `INVALID_LIT`, counting them. -/
def invalidateBlock (s : Solver) (p e cnt : Nat) : Nat × Solver :=
  if _h : p < e then
    if s.clause.get! p == INVALID_LIT then s.invalidateBlock (p + 1) e cnt
    else ({ s with clause := s.clause.set! p INVALID_LIT } : Solver).invalidateBlock (p + 1) e (cnt + 1)
  else (cnt, s)
termination_by e - p

/-- Port of `shrunken_block` (shrink.c), non-LOGGING build. -/
def shrunkenBlock (s : Solver) (beginBlock endBlock : Nat) (uip : Lit) : Nat × Solver :=
  let notUip := NOT uip
  let (blockShrunken, s) := s.invalidateBlock beginBlock endBlock 0
  let s := { s with clause := s.clause.set! beginBlock notUip }
  let blockShrunken := blockShrunken - 1
  let uidx := IDX uip
  let s := if !s.isAnalyzed uidx then s.pushAnalyzed uidx else s
  (blockShrunken, s.markShrinkableAsRemovable)

/-- The literal loop of `shrink_along_large`. -/
def shrinkLargeLoop (s : Solver) (level : UInt32) (uip : Lit) (ref : Ref) (i n opened : Nat)
    (hc : MinCert s) (hl : RefFalse s ref uip i n) : Nat × Bool × Solver :=
  if _h : i < n then
    let other := s.arena.lit ref i
    if he : other == uip then
      s.shrinkLargeLoop level uip ref (i + 1) n opened hc (fun k hk => hl k (by omega))
    else
      match s.shrinkLiteral level other ⟨hc, hl i (Nat.le_refl _) _h (by simpa using he)⟩ with
      | ⟨(tmp, s'), hr⟩ =>
        if tmp < 0 then (opened, true, s')
        else s'.shrinkLargeLoop level uip ref (i + 1) n (if tmp > 0 then opened + 1 else opened)
          (hc.frame hr.toAsgFrame) (fun k hk => (hl.frame hr.toAsgFrame) k (by omega))
  else (opened, false, s)
termination_by n - i

/-- Port of `shrink_along_large` (shrink.c). Returns `(open, failed)`. -/
def shrinkAlongLarge (s : Solver) (level : UInt32) (uip : Lit) (ref : Ref) (hc : MinCert s)
    (hl : RefFalse s ref uip 0 (s.arena.size ref).toNat) : Nat × Bool × Solver :=
  let s1 := if s.options.minimizeticks != 0 then INC! s search_ticks else s
  have h1 : MinFrame s1 s := MinFrame.ticks s _
  s1.shrinkLargeLoop level uip ref 0 (s1.arena.size ref).toNat 0 (hc.frame h1.toAsgFrame)
    (by rw [h1.arena]; exact hl.frame h1.toAsgFrame)

/-- The precondition of `shrink_along_reason` on `uip`: the literals of its reason other than
  `uip` are false. -/
def ReasonPre (s : Solver) (uip : Lit) (resolveLarge : Bool) : Prop :=
  MinCert s ∧ (s.isBinaryReason (IDX uip) = true → s.value (s.reasonIdx (IDX uip)) = VAL_FALSE) ∧
    (s.isBinaryReason (IDX uip) = false → resolveLarge = true →
      RefFalse s (s.reasonIdx (IDX uip)) uip 0 (s.arena.size (s.reasonIdx (IDX uip))).toNat)

/-- Port of `shrink_along_reason` (shrink.c). -/
def shrinkAlongReason (s : Solver) (level : UInt32) (uip : Lit) (resolveLarge : Bool)
    (h : ReasonPre s uip resolveLarge) : Nat × Bool × Solver :=
  let idx := IDX uip
  if hb : s.isBinaryReason idx then
    let (tmp, s) := (s.shrinkLiteral level (s.reasonIdx idx) ⟨h.1, h.2.1 hb⟩).val
    -- `shrink_along_binary` ignores `tmp < 0`: the reason literal is on the level of `uip`
    ((if tmp > 0 then 1 else 0), false, s)
  else if hr : resolveLarge then
    s.shrinkAlongLarge level uip (s.reasonIdx idx) h.1 (h.2.2 (by simpa using hb) hr)
  else (0, true, s)

/-- Trail walk of `shrink_block` (`do uip = *t--; while (!shrinkable)`): the previous shrinkable
  trail literal at or before position `t`, and its position. At `t = 0` with a literal that is
  not shrinkable C would read before the trail; this boundary is unreachable
  (`findShrinkable_spec`). -/
def findShrinkable (s : Solver) (t : Nat) : Lit × Nat :=
  let lit := s.asg.trail.get! t
  if s.abit (IDX lit) ABits.shrinkable then (lit, t)
  else if h : t = 0 then (lit, 0)
  else findShrinkable s (t - 1)
termination_by t

theorem findShrinkable_le (s : Solver) : ∀ t, (s.findShrinkable t).2 ≤ t
  | 0 => by rw [findShrinkable]; dsimp only; split <;> simp
  | t + 1 => by
    rw [findShrinkable]; dsimp only
    split
    · simp
    · rw [dite_eq_right (by omega)]
      have := findShrinkable_le s t; simp only [Nat.add_sub_cancel]; omega

/-- The rounds of the main loop of `shrink_block` from `(s, opened, n)`. -/
inductive BlockReach (level : UInt32) (rl : Bool) : Solver → Nat → Nat → Solver → Nat → Nat → Prop
  | here (s : Solver) (opened n : Nat) : BlockReach level rl s opened n s opened n
  | step {s : Solver} {opened n : Nat} {t : Solver} {o m : Nat} (hn : n ≠ 0)
      (ho : ¬ (opened == 1) = true) (h : ReasonPre s (s.findShrinkable (n - 1)).1 rl)
      (hf : ¬ (s.shrinkAlongReason level (s.findShrinkable (n - 1)).1 rl h).2.1 = true) :
      BlockReach level rl (s.shrinkAlongReason level (s.findShrinkable (n - 1)).1 rl h).2.2
        (opened + (s.shrinkAlongReason level (s.findShrinkable (n - 1)).1 rl h).1 - 1)
        (s.findShrinkable (n - 1)).2 t o m →
      BlockReach level rl s opened n t o m

/-- The precondition of the main loop of `shrink_block`: in every round the reason of the next
  shrinkable trail literal has false literals (`shrinkBlockLoop_spec`). -/
def BlockOK (s : Solver) (level : UInt32) (rl : Bool) (opened n : Nat) : Prop :=
  ∀ t o m, BlockReach level rl s opened n t o m → m ≠ 0 → ¬ (o == 1) = true →
    ReasonPre t (t.findShrinkable (m - 1)).1 rl

/-- Main loop of `shrink_block`. `n` is C's trail pointer `t` plus one (after reading the first
  trail literal C's `t` is `begin_trail - 1`); it decreases in every round. At `n = 0` C would
  read before the trail; this boundary is unreachable (`shrinkBlockLoop_spec`). -/
def shrinkBlockLoop (s : Solver) (level : UInt32) (resolveLarge : Bool) (opened n : Nat)
    (h : BlockOK s level resolveLarge opened n) : Lit × Bool × Solver :=
  if _hn : n = 0 then (INVALID_LIT, true, s) else
    let r := s.findShrinkable (n - 1)
    if ho : opened == 1 then (r.1, false, s)
    else
      have hr : ReasonPre s r.1 resolveLarge := h s opened n (.here s opened n) _hn ho
      let q := s.shrinkAlongReason level r.1 resolveLarge hr
      if hf : q.2.1 then (r.1, true, q.2.2)
      else shrinkBlockLoop q.2.2 level resolveLarge (opened + q.1 - 1) r.2
        (fun t o m ht => h t o m (.step _hn ho hr hf ht))
termination_by n
decreasing_by exact Nat.lt_of_le_of_lt (findShrinkable_le _ _) (by omega)

/-- The literals of `clause[p..e)` other than `INVALID_LIT` are false. -/
def ClauseLitsFalse (s : Solver) (p e : Nat) : Prop :=
  ∀ q, p ≤ q → q < e → s.clause.get! q ≠ INVALID_LIT → s.value (s.clause.get! q) = VAL_FALSE

theorem ClauseLitsFalse.frame {t s : Solver} (h : MinFrame t s) {p e : Nat}
    (hl : ClauseLitsFalse s p e) : ClauseLitsFalse t p e := by
  intro q h1 h2 h3
  rw [h.clause] at h3 ⊢
  rw [h.valueEq]
  exact hl q h1 h2 h3

/-- `shrink_literal` on the literals of the block `clause[p..e)`. -/
def shrinkBlockLits (s : Solver) (level : UInt32) (p e : Nat) (hc : MinCert s)
    (hl : ClauseLitsFalse s p e) : Solver :=
  if _h : p < e then
    let lit := s.clause.get! p
    let s' := if hi : lit == INVALID_LIT then s
      else (s.shrinkLiteral level lit ⟨hc, hl p (Nat.le_refl _) _h (by simpa using hi)⟩).val.2
    have hs' : MinFrame s' s := MinFrame.dite (fun hi =>
      (s.shrinkLiteral level lit ⟨hc, hl p (Nat.le_refl _) _h (by simpa using hi)⟩).property)
    s'.shrinkBlockLits level (p + 1) e (hc.frame hs'.toAsgFrame)
      (fun q h1 h2 => (hl.frame hs') q (by omega) h2)
  else s
termination_by e - p

/-- The precondition of `shrink_block`: the literals of the block are false, and so are the
  reason literals of the trail literals the main loop resolves (`BlockOK`). -/
def ShrinkBlockPre (s : Solver) (b e : Nat) (level : UInt32) (maxTrail : Nat) : Prop :=
  MinCert s ∧ ClauseLitsFalse s b e ∧ ∀ hc hl,
    BlockOK (s.shrinkBlockLits level b e hc hl) level
      ((s.shrinkBlockLits level b e hc hl).options.shrink > 1 : Bool) (e - b) (maxTrail + 1)

/-- Port of `shrink_block` (shrink.c). -/
def shrinkBlock (s : Solver) (beginBlock endBlock : Nat) (level : UInt32) (maxTrail : Nat)
    (h : ShrinkBlockPre s beginBlock endBlock level maxTrail) : Nat × Solver :=
  let opened := endBlock - beginBlock
  -- the shrinkable stack is empty (C asserts it in `minimize_and_shrink_block`; `BPre.sempty`)
  let s := s.shrinkBlockLits level beginBlock endBlock h.1 h.2.1
  let resolveLarge : Bool := s.options.shrink > 1
  let (uip, failed, s2) := s.shrinkBlockLoop level resolveLarge opened (maxTrail + 1) (h.2.2 _ _)
  if failed then (0, s2.resetShrinkable)
  else s2.shrunkenBlock beginBlock endBlock uip

/-- The loop of `next_block` (shrink.c) with `begin_block = b`: `while (begin_lits < begin_block)`. -/
def nextBlockLoop (s : Solver) (b : Nat) (level : UInt32) (maxTrail : Nat) : Nat × UInt32 × Nat :=
  if _h : 0 < b then
    let lit := s.clause.get! (b - 1)
    let idx := IDX lit
    let litLevel := s.levelIdx idx
    if level != INVALID_LEVEL && litLevel > level then (b, level, maxTrail)
    else
      let level := if level == INVALID_LEVEL then litLevel else level
      let tr := (s.trailIdx idx).toNat
      s.nextBlockLoop (b - 1) level (if tr > maxTrail then tr else maxTrail)
  else (b, level, maxTrail)
termination_by b

theorem nextBlockLoop_le (s : Solver) (b : Nat) (level : UInt32) (mt : Nat) :
    (s.nextBlockLoop b level mt).1 ≤ b := by
  fun_induction s.nextBlockLoop b level mt
  all_goals (simp_all; try omega)

/-- Port of `next_block` (shrink.c): returns `(beginBlock, level, maxTrail)`. -/
def nextBlock (s : Solver) (endBlock : Nat) : Nat × UInt32 × Nat :=
  s.nextBlockLoop endBlock INVALID_LEVEL 0

/-- The literal loop of `minimize_block`. -/
def minimizeBlockLoop (s : Solver) (p e minimized : Nat) (hc : MinCert s)
    (hl : ∀ q, p ≤ q → q < e → s.value (s.clause.get! q) = VAL_FALSE) : Nat × Solver :=
  if _h : p < e then
    let lit := s.clause.get! p
    match s.minimizeLiteralTop lit true ⟨hc, hl p (Nat.le_refl _) _h⟩ with
    | ⟨(ok, s'), hr⟩ =>
      if !ok then
        s'.minimizeBlockLoop (p + 1) e minimized (hc.frame hr.toAsgFrame)
          (fun q h1 h2 => by rw [hr.clause, hr.valueEq]; exact hl q (by omega) h2)
      else
        ({ s' with clause := s'.clause.set! p INVALID_LIT } : Solver).minimizeBlockLoop (p + 1) e
          (minimized + 1) (hc.frame ((AsgFrame.setClause s' _).trans hr.toAsgFrame))
          (fun q h1 h2 => by
            show s'.value ((s'.clause.set! p INVALID_LIT).get! q) = VAL_FALSE
            rw [U32Vec.get!_set!_ne _ _ _ _ (by omega), hr.clause, hr.valueEq]
            exact hl q (by omega) h2)
  else (minimized, s)
termination_by e - p

/-- The precondition of `minimize_block`: the literals of the block are false. -/
def MBPre (s : Solver) (b e : Nat) : Prop :=
  MinCert s ∧ ∀ q, b ≤ q → q < e → s.value (s.clause.get! q) = VAL_FALSE

/-- Port of `minimize_block` (shrink.c). -/
def minimizeBlock (s : Solver) (beginBlock endBlock : Nat) (h : MBPre s beginBlock endBlock) :
    Nat × Solver :=
  s.minimizeBlockLoop beginBlock endBlock 0 h.1 h.2

/-- The precondition of `minimize_and_shrink_block` (`minimizeAndShrinkBlock_spec`). -/
def MASPre (s : Solver) (endBlock : Nat) : Prop :=
  ¬ endBlock - (s.nextBlock endBlock).1 < 2 →
    ShrinkBlockPre s (s.nextBlock endBlock).1 endBlock (s.nextBlock endBlock).2.1
      (s.nextBlock endBlock).2.2 ∧
    ∀ h, ((s.shrinkBlock (s.nextBlock endBlock).1 endBlock (s.nextBlock endBlock).2.1
        (s.nextBlock endBlock).2.2 h).1 == 0) = true →
      MBPre (s.shrinkBlock (s.nextBlock endBlock).1 endBlock (s.nextBlock endBlock).2.1
        (s.nextBlock endBlock).2.2 h).2 (s.nextBlock endBlock).1 endBlock

/-- Port of `minimize_and_shrink_block` (shrink.c). Returns the new end. -/
def minimizeAndShrinkBlock (s : Solver) (endBlock : Nat) (h : MASPre s endBlock) : Nat × Solver :=
  let nb := s.nextBlock endBlock
  let opened := endBlock - nb.1
  if ho : opened < 2 then (nb.1, s)
  else
    let r := s.shrinkBlock nb.1 endBlock nb.2.1 nb.2.2 (h ho).1
    if hz : r.1 == 0 then
      let (_, s) := r.2.minimizeBlock nb.1 endBlock ((h ho).2 _ hz)
      (nb.1, s)
    else (nb.1, r.2)

/-- `next_block` consumes at least one literal. -/
theorem nextBlock_lt (s : Solver) {e : Nat} (he : 0 < e) : (s.nextBlock e).1 < e := by
  unfold nextBlock
  rw [nextBlockLoop, dite_eq_left he]
  have := nextBlockLoop_le s (e - 1)
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  exact Nat.lt_of_le_of_lt (this _ _) (by omega)

theorem minimizeAndShrinkBlock_fst (s : Solver) (e : Nat) (h : MASPre s e) :
    (s.minimizeAndShrinkBlock e h).1 = (s.nextBlock e).1 := by
  unfold minimizeAndShrinkBlock
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem minimizeAndShrinkBlock_lt (s : Solver) {e : Nat} (h : MASPre s e) (he : 0 < e) :
    (s.minimizeAndShrinkBlock e h).1 < e := by
  rw [minimizeAndShrinkBlock_fst]; exact nextBlock_lt s he

/-- The rounds of the outer loop of `kissat_shrink_clause` from `(s, endBlock)`. -/
inductive ClauseReach : Solver → Nat → Solver → Nat → Prop
  | here (s : Solver) (E : Nat) : ClauseReach s E s E
  | step {s : Solver} {E : Nat} {t : Solver} {E' : Nat} (hE : E ≠ 0) (h : MASPre s E) :
      ClauseReach (s.minimizeAndShrinkBlock E h).2 (s.minimizeAndShrinkBlock E h).1 t E' →
      ClauseReach s E t E'

/-- The precondition of `kissat_shrink_clause`: every block of the outer loop satisfies
  `MASPre` (`shrinkClause_spec`). -/
def ShrinkPre (s : Solver) (E : Nat) : Prop := ∀ t E', ClauseReach s E t E' → E' ≠ 0 → MASPre t E'

/-- Outer loop of `kissat_shrink_clause`: `while (end_block != begin_lits)`. -/
def shrinkClauseLoop (s : Solver) (endBlock : Nat) (h : ShrinkPre s endBlock) : Solver :=
  if _h : endBlock = 0 then s
  else
    have hm : MASPre s endBlock := h s endBlock (.here s endBlock) _h
    let r := s.minimizeAndShrinkBlock endBlock hm
    shrinkClauseLoop r.2 r.1 (fun t E' ht hE' => h t E' (.step _h hm ht) hE')
termination_by endBlock
decreasing_by exact minimizeAndShrinkBlock_lt s _ (by omega)

/-- Port of `kissat_shrink_clause` (shrink.c). -/
def shrinkClause (s : Solver) (h : ShrinkPre s s.clause.size) : Solver :=
  let s := s.shrinkClauseLoop s.clause.size h
  let s := s.compactClause
  -- ADD (literals_shrunken / literals_minshrunken): METRIC
  s.resetPoisoned

end Solver
end LeanKissat
