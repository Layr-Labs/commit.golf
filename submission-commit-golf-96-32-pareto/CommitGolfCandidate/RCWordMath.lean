import CommitGolfCandidate.S5OpenMemory
namespace CommitGolfCandidate.S5Machine.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
theorem shifted (n k : Nat) : (BitVec.ofNat 64 n <<< k) = BitVec.ofNat 64 (n*2^k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_mod]
theorem div_three (j : Nat) (small : j<2^64) :
    rv64_divu (W j) 3=W (j/3) ∧ rv64_remu (W j) 3=W (j%3) := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp [rv64_divu,rv64_remu,W,BitVec.toNat_udiv,BitVec.toNat_umod,Nat.mod_eq_of_lt small] <;> omega
theorem shr (n k : Nat) (small : n<2^64) : (BitVec.ofNat 64 n >>> k) = BitVec.ofNat 64 (n/2^k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self ..) small)]
end CommitGolfCandidate.S5Machine.Open
