import CommitGolf.Artifact
import CommitGolfCandidate.GradedReference.Image
import CommitGolfCandidate.F64Interface

namespace GradedFusion
open CommitGolf CommitGolf.Riscv CommitGolfCandidate.F64
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000
attribute [local irreducible] ArtifactEncoding.decode

theorem admission : CommitGolf.Artifact.submission.Admission := by
  intro p
  cases p <;> simp only [CommitGolf.Artifact.submission,Image.Valid,Image.byteSize,LayoutValid,
    dataBase,ArtifactEncoding.length_decode] <;> decide

theorem checkImage : CommitGolf.Artifact.submission.image .check = GradedReferenceImage.submission.image .check := by
  change Image.mk (ArtifactEncoding.decode 32 CommitGolf.Artifact.checkCode) (ArtifactEncoding.decode 8 CommitGolf.Artifact.checkData) =
    Image.mk (ArtifactEncoding.decode 32 GradedReferenceImage.checkCode) (ArtifactEncoding.decode 8 GradedReferenceImage.checkData)
  have words : CommitGolf.Artifact.checkCode = GradedReferenceImage.checkCode := rfl
  have data : CommitGolf.Artifact.checkData = GradedReferenceImage.checkData := rfl
  rw [words,data]

theorem programOfReference : program GradedReferenceImage.submission
    (CommitGolf.Artifact.submission.image .commit) (CommitGolf.Artifact.submission.image .opening) = CommitGolf.Artifact.submission := by
  have images : (program GradedReferenceImage.submission
      (CommitGolf.Artifact.submission.image .commit) (CommitGolf.Artifact.submission.image .opening)).image = CommitGolf.Artifact.submission.image := by
    funext p
    cases p with
    | commit | opening => rfl
    | check => exact checkImage.symm
  exact congrArg (fun f : Program → Image =>
    Submission.mk CommitGolf.Artifact.submission.sizes CommitGolf.Artifact.submission.layout f CommitGolf.Artifact.submission.steps) images

theorem checkerExecution (input : CheckInput) :
    CommitGolf.Artifact.submission.run .check input = GradedReferenceImage.submission.run .check input := by
  rw [←programOfReference]; exact sameCheck .. 

theorem bindingTransfer : CommitGolf.Artifact.submission.scheme.Binding ↔ GradedReferenceImage.submission.scheme.Binding := by
  rw [←programOfReference]; exact sameBinding ..

end GradedFusion
