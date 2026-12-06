import LeanKissat.Proofs.Vec
import LeanKissat.Core.CountersTable

/-!
# Read/write lemmas for the packed statistics counters
-/

namespace LeanKissat
namespace Counters
open U32Vec

theorem u64_split (v : UInt64) : ((v >>> 32).toUInt32.toUInt64 <<< 32) ||| v.toUInt32.toUInt64 = v := by
  apply UInt64.toNat_inj.mp
  have hv := UInt64.toNat_lt v
  have hlo : v.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi : v.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
    UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  simp only [UInt64.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (32 % 2 ^ 64 % 64) = 32 by decide]
  have e1 : v.toNat / 2 ^ 32 % 2 ^ 32 = v.toNat / 2 ^ 32 := Nat.mod_eq_of_lt hhi
  have e2 : v.toNat / 2 ^ 32 * 2 ^ 32 % 2 ^ 64 = v.toNat / 2 ^ 32 * 2 ^ 32 :=
    Nat.mod_eq_of_lt (by have := Nat.div_mul_le_self v.toNat (2 ^ 32); omega)
  rw [e1, e2, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hlo]
  exact Nat.div_add_mod v.toNat (2 ^ 32)

theorem get_set_ne (c : Counters) (i j : Nat) (v : UInt64) (h : i ≠ j) : (c.set i v).get j = c.get j := by
  simp only [get, set]
  rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
    get!_set!_ne _ _ _ _ (by omega)]

theorem get_set_self (c : Counters) (i : Nat) (v : UInt64) (h : i < 336) :
    (c.set i v).get i = v := by
  have := c.hsize
  simp only [get, set]
  rw [get!_set!_self _ _ _ (by simp; omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_self _ _ _ (by omega)]
  exact u64_split v

theorem get_add_ne (c : Counters) (i j : Nat) (v : UInt64) (h : i ≠ j) : (c.add i v).get j = c.get j := by
  unfold add; exact get_set_ne c i j _ h

theorem get_sub_ne (c : Counters) (i j : Nat) (v : UInt64) (h : i ≠ j) : (c.sub i v).get j = c.get j := by
  unfold sub; exact get_set_ne c i j _ h

theorem get_add_self (c : Counters) (i : Nat) (v : UInt64) (h : i < 336) :
    (c.add i v).get i = c.get i + v := by
  unfold add; exact get_set_self c i _ h

end Counters
end LeanKissat
