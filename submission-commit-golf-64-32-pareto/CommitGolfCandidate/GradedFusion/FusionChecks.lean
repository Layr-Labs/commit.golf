import CommitGolfCandidate.GradedFusion.FusionPrice
import CommitGolfCandidate.GradedFusion.FusionChecker
import CommitGolfCandidate.GradedReference.C9GAcc
import CommitGolfCandidate.GradedReference.C9Term

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.F64
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

theorem checks : ResourceContract.CheckerFacts CommitGolf.Artifact.submission := by
  constructor
  · intro o i p hit
    rw [checkerExecution] at hit
    rw [GradedParent.C8.counted_check_observation' o i] at hit
    simp only [support_pure,Set.mem_singleton_iff] at hit
    subst p
    exact GradedParent.C9.checkTerminates o i
  · intro o i
    rw [sameCheckCall,GradedParent.C8.scheme_check_observation']
    exact GradedParent.C6.structuralCheckBudget o i

theorem verifiedTermination : CommitGolf.Artifact.submission.Termination := ResourceContract.termination commitFacts opens checks

theorem verifiedBudgets : CommitGolf.Artifact.submission.scheme.HonestBudgets := ResourceContract.honest_budgets commitFacts opens checks

theorem accepted : GradedParent.C8.HonestAccepted CommitGolf.Artifact.submission := by
  intro o msg ps salts
  let i := GradedParent.C8.honestCheckInput o msg ps salts
  have eq : GradedTwoPermutation.Checker.checkObservation CommitGolf.Artifact.submission o i =
      GradedTwoPermutation.Checker.checkObservation GradedReferenceImage.submission o i := by
    unfold GradedTwoPermutation.Checker.checkObservation
    rw [checkerExecution]
  change (GradedTwoPermutation.Checker.checkObservation CommitGolf.Artifact.submission o i).1.1.exit = .success
  rw [eq]
  exact GradedParent.C9.honestAccepted o msg ps salts

end GradedFusion
