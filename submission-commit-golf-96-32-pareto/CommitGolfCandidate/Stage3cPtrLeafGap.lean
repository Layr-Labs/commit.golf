import CommitGolfCandidate.Stage3cPtrLeafGeom

namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Between wraparounds, the next leaf immediately follows the cursor moves. -/
theorem pc_linear (k : Nat) (_hk : k < LENGTH) (nz : (k + 1) % 128 ≠ 0) :
    leafPC (k + 1) = leafPC k + 12 + tailCount k := by
  have lt : k % 128 < 127 := by omega
  have mod1 : (k + 1) % 128 = k % 128 + 1 := by omega
  rw [leafPC,leafPC,tailCount,if_neg nz,mod1,local_step _ lt,moves_mod]
  omega

/-- The back-edge lands on the first word of the same tile. -/
theorem pc_wrap (k : Nat) (z : (k + 1) % 128 = 0) : leafPC (k + 1) = 4126 := by
  rw [leafPC,z]; decide

theorem jal_back :
    pcAt 5676 + signExtend21 (BitVec.ofNat 21 2090952) = pcAt 4126 := by
  decide

theorem beq_skip :
    pcAt 5675 + signExtend13 (BitVec.ofNat 13 12) = pcAt 5678 := by
  decide

theorem last_leaf_pc : leafPC (LENGTH - 1) = 5660 := by decide

end CommitGolfCandidate.Chained.BinaryMachine
