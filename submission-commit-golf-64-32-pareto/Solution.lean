import CommitGolfCandidate.GradedFusion.FusionCertificate

namespace CommitGolf.Challenge

def submission : CommitGolf.Submission := CommitGolf.Artifact.submission

theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := rfl

theorem certificate : CommitGolf.Certificate submission 66760 1263938827 140678 :=
  GradedFusion.certificate

end CommitGolf.Challenge
