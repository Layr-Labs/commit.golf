import CommitGolfCandidate.GradedFusion.FusionAdmission
import CommitGolfCandidate.GradedReference.C7Main

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.F64
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

private theorem programCheckCall (s : Submission) (c p : Image) (i : CheckInput) :
    (program s c p).scheme.check i.commitment i.positions i.values i.proof =
      s.scheme.check i.commitment i.positions i.values i.proof := rfl

theorem sameCheckCall (i : CheckInput) :
    CommitGolf.Artifact.submission.scheme.check i.commitment i.positions i.values i.proof =
      GradedReferenceImage.submission.scheme.check i.commitment i.positions i.values i.proof := by
  have eq := congrArg (fun s : Submission => s.scheme.check i.commitment i.positions i.values i.proof)
    programOfReference.symm
  exact eq.trans (programCheckCall GradedReferenceImage.submission _ _ i)

theorem verifiedBinding : CommitGolf.Artifact.submission.scheme.Binding := bindingTransfer.mpr GradedParent.C7.binding

end GradedFusion
