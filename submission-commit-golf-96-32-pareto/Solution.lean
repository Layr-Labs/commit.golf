import CommitGolfCandidate.Stage3cCheckerLaw

namespace CommitGolf.Challenge

def submission := CommitGolf.Artifact.submission

theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := rfl

theorem certificate : Certificate submission 66912 948437013 186534 :=
  CommitGolfCandidate.Chained.BinaryMachine.Check.certified

end CommitGolf.Challenge
