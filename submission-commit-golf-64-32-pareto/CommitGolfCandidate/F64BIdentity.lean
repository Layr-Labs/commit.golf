import CommitGolfCandidate.F64BImage
import CommitGolfCandidate.F64BReference
import CommitGolfCandidate.F64BDonor

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 100000
attribute [local irreducible] ArtifactEncoding.decode
abbrev donorB := F64BDonor.submission
def machineB := program donorB (F64BImage.submission.image .commit) (F64BImage.submission.image .opening)

private theorem checkCode : F64BImage.checkCode=F64BDonor.checkCode := rfl
private theorem checkData : F64BImage.checkData=F64BDonor.checkData := rfl
theorem checkImageB : F64BImage.submission.image .check=donorB.image .check := by
  change Image.mk (ArtifactEncoding.decode 32 F64BImage.checkCode) (ArtifactEncoding.decode 8 F64BImage.checkData) =
    Image.mk (ArtifactEncoding.decode 32 F64BDonor.checkCode) (ArtifactEncoding.decode 8 F64BDonor.checkData)
  rw [checkCode,checkData]

theorem matchesB : machineB=F64BImage.submission := by
  have h : machineB.image=F64BImage.submission.image := by
    funext k;cases k with
    | commit => rfl
    | opening => rfl
    | check => exact checkImageB.symm
  exact congrArg (fun f : Program → Image =>
    Submission.mk F64BImage.submission.sizes F64BImage.submission.layout f F64BImage.submission.steps) h

end CommitGolfCandidate.F64
