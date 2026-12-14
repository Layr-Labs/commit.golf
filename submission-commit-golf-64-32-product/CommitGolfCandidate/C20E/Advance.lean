import CommitGolfCandidate.C20E.Records
import CommitGolfCandidate.C20C.Adv
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem advance_run (o : Oracle) : Advances o := by
  intro u X v c
  exact adv_run (o := o) (u := u) (X := X) (v := v) (c := c)

end C20E
