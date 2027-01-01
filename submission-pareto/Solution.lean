import CommitGolf.Artifact
import CommitGolfCandidate.Graft.Images

/-! Certificate for the graft build A images: 66,736 proof bytes, 602,678,580 commit cycles,
121,615 opening cycles at the eight-cycle permutation price. -/
namespace CommitGolf.Challenge

def submission : CommitGolf.Submission := CommitGolf.Artifact.submission

theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := rfl

theorem certificate : Certificate submission 66736 602678580 121615 :=
  CommitGolfCandidate.Graft.graft_certificate CommitGolfCandidate.Graft.Images.obligations

end CommitGolf.Challenge
