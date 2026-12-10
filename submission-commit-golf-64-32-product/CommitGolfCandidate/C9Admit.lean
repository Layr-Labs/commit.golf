import CommitGolf.Artifact
import CommitGolf.Statements

/-! # C9: admission of the frozen submission

`Submission.Admission`: each of the three frozen images is smaller than `MAX_PROGRAM_BYTES`, the six
contract buffers are 8-byte aligned, end below the image's data base and are pairwise disjoint, and
every program's fuel is positive and at most `STEP_LIMIT`. The kernel decides it on the official
artifact (the proof is the pinned leader's `paired_admitted`, applied to our artifact). -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv

-- Sequential elaboration, as in the leader's `C3PAdmission`.
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem admission : Artifact.submission.Admission := by
  intro program
  cases program <;>
    simp only [Artifact.submission, Image.Valid, Image.byteSize, LayoutValid,
      dataBase, ArtifactEncoding.length_decode] <;> decide

end CommitGolfCandidate.C9
