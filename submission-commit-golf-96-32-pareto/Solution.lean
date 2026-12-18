import CommitGolfCandidate.Stage3cCheckerLaw

namespace CommitGolf.Challenge

def submission := CommitGolf.Artifact.submission

theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := rfl

theorem certificate : Certificate submission 67520 921817098 185526 :=
  CommitGolfCandidate.Chained.BinaryMachine.Check.certified

end CommitGolf.Challenge
