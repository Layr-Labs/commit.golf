import CommitGolfCandidate.C9Cert

/-! # Graded hash-chain candidate, commit-golf-64-32-product

The certificate is `CommitGolfCandidate.C9.certificate`; see `README.md` and the module docstrings
for the proof structure. -/

namespace CommitGolf.Challenge

def submission : CommitGolf.Submission := CommitGolf.Artifact.submission

theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := rfl

theorem certificate : CommitGolf.Certificate submission 66760 1270420997 52448 :=
  CommitGolfCandidate.C9.certificate

end CommitGolf.Challenge
