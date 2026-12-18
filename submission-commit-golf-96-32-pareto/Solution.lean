import CommitGolfCandidate.Stage3cCheckerLaw

namespace CommitGolf.Challenge

def submission := CommitGolf.Artifact.submission

theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := rfl

theorem certificate : Certificate submission 67584 919195659 186838 :=
  CommitGolfCandidate.Chained.BinaryMachine.Check.certified

end CommitGolf.Challenge
