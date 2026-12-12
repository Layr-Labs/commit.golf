import CommitGolfCandidate.GradedFusion.FusionCommitRun
import CommitGolfCandidate.GradedFusion.FusionOpenResources
import CommitGolfCandidate.GradedFusion.FusionResourceContract

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.F64
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

theorem commitFacts (o : Oracle) (msg : Message) (p : Execution × Nat)
    (hit : p ∈ support (o.run (CommitGolf.Artifact.submission.run .commit msg))) :
    p.1.exit = .success ∧ p.1.cycles = 1263938827 ∧ p.1.oracleCalls = 84186367 := by
  obtain ⟨a,b,c,_⟩ := commitResources o msg p hit
  exact ⟨a,b,c⟩

theorem opens : ResourceContract.OpeningFacts CommitGolf.Artifact.submission :=
  ⟨Opening.openingResources⟩

theorem measuredSuccess : CommitGolf.Artifact.submission.MachineSuccess :=
  ResourceContract.machine_success commitFacts opens

theorem measuredProofSize : CommitGolf.Artifact.submission.scheme.ProofSize 66760 := ResourceContract.proof_size opens

theorem measuredProverCycles : CommitGolf.Artifact.submission.ProverCycles 1263938827 140295 :=
  ResourceContract.prover_cycles commitFacts opens

theorem product : (1263938827+140295)*66760 = 84389922184720 := by decide +kernel

end GradedFusion
