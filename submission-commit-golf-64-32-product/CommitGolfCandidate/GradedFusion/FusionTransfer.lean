import CommitGolfCandidate.GradedFusion.FusionControlWords
import CommitGolfCandidate.GradedFusion.FusionUpperRegion
import CommitGolfCandidate.GradedFusion.FusionWriter

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open TwoPermutationPrototype.RV64.C3P (cpc)

/-- Every instruction and oracle continuation reachable from the fused lower tree
    executes exactly as in the pinned graded commitment, for all fuel allowances. -/
theorem upperProgramEq (fuel : Nat) (s : MachineState) (p : s.pc = cpc 40995) (coins : Bool) :
    execute trialCommit fuel s coins = execute Upper.referenceCommit fuel s coins :=
  Upper.upperContinuation Upper.checkedIndex fuel s p coins

end GradedFusion
