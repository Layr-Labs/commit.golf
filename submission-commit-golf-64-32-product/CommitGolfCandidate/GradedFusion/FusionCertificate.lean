import CommitGolfCandidate.GradedFusion.FusionChecks
import CommitGolfCandidate.GradedFusion.FusionTranscript

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.F64
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

theorem certificate : Certificate CommitGolf.Artifact.submission 66760 1263938827 140295 where
  admission := admission
  machineSuccess := measuredSuccess
  termination := verifiedTermination
  completeness := GradedParent.C8.completeness_of Honest.transcriptRefines accepted
  honestBudgets := verifiedBudgets
  proofSize := measuredProofSize
  proverCycles := measuredProverCycles
  binding := verifiedBinding
  hidingProperty := GradedParent.C8.c8_hiding_of_refines CommitGolf.Artifact.submission.scheme Honest.transcriptRefines

end GradedFusion
