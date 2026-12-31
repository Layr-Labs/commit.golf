import CommitGolfCandidate.W64C7CheckUnpack
import CommitGolfCandidate.QuartetConcrete

namespace CommitGolfCandidate.W64C7.HonestUnpack

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Sampling.Quartet
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack

set_option autoImplicit false

/-- The complete normalized check record at the entry to instruction 494. -/
structure Contents (s : MachineState) (leaves : DigestTape) (heap : Nat → BitVec 256)
    (pos : Index) (salt : BitVec 128) : Prop where
  nonce : readBuffer s REC_BUF 16 = salt
  quart : ∀ k, 1 ≤ k → k ≤ 3 → readBuf32 s (REC_BUF + 16 + 32 * (k - 1)) =
    leafAt leaves (4 * (pos.val / 4) + ((pos.val % 4) ^^^ k))
  sib : ∀ j, j < 14 → readBuf32 s (REC_BUF + 112 + 32 * j) =
    heap (if j = 0 then 4194304 + pos.val / 4 else ((4194304 + pos.val / 4) / 2 ^ j) ^^^ 1)

end CommitGolfCandidate.W64C7.HonestUnpack
