import CommitGolfCandidate.C20B.Stage

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


structure Tagged (i : Index) (s : MachineState) : Prop where
  trap : s.getReg .x9 = 4311744512
  idx : s.getReg .x26 = bv (LENGTH+i.val)

end C20B
