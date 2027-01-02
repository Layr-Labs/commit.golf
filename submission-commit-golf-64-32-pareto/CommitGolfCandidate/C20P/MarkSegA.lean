import CommitGolfCandidate.C20P.MarkStep
import CommitGolfCandidate.C20C.Adv

/-! # C20-P. ALU segments of the P93 check mark loop. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem srl_bv (a k : Nat) (h : a < W64) : bv a >>> k = bv (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv, BitVec.toNat_ofNat, two64]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) h)]

theorem mul_bv (a b : Nat) : bv a * bv b = bv (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, bv, BitVec.toNat_ofNat]
  exact (Nat.mul_mod a b _).symm

end C20P
