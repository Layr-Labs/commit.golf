import CommitGolfCandidate.ReconstructedCheckParentCall
import CommitGolfCandidate.ReconstructedCheckParentRun
import CommitGolfCandidate.ReconstructedCheckOracleMemory
import CommitGolfCandidate.ReconstructedCheckProgram
import CommitGolfCandidate.ReconstructedYLeaf

/-! Lane Y: the checker's leaf block (check words 197..237) computes the Y leaf of the opened value.
The F1 symbolic-execution model of the old two-permutation block (`ReconstructedCheckLeafPlan`,
`ReconstructedCheckLeafImage`, `ReconstructedCheckLeafWords`, and the F1 versions of this file,
`ReconstructedCheckLeaf` and `ReconstructedCheckLeafGeometry`) is no longer imported; it is the model for the
Y block proof (`CheckLeafPhysical.positive`). -/

namespace CommitGolfCandidate.Reconstruction.CheckLeafCall
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Binding Binding.Machine CheckValues CheckOracleMemory CheckRecorded
open TwoPermutationPrototype TwoPermutationPrototype.Sampling TwoPermutationPrototype.RV64

/-- The folded Y reply `P(W) ⊕ (q[0:8) ‖ 0)` for position `idx`, salt words `nonce` (registers x14/x15)
and the 32 opened value words `msg`; the block leaves its low 240 bits in x12, x13, x14, x11. -/
def leafReply (o : Oracle) (idx : Index) (nonce : Words 2) (msg : Words 32) : Block :=
  yReplyW o.permutation o.compression idx nonce msg

end CommitGolfCandidate.Reconstruction.CheckLeafCall
