import CommitGolfCandidate.F64BFinal

namespace CommitGolf.Challenge

set_option Elab.async false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

def submission : CommitGolf.Submission :=
  CommitGolf.F64BImage.submission

theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := rfl

theorem certificate : CommitGolf.Certificate submission 67489 1261265435 179419 :=
  CommitGolfCandidate.F64.certificateB

end CommitGolf.Challenge
