import CommitGolfCandidate.S16Certificate

namespace CommitGolf.Challenge
open CommitGolfCandidate

def submission := Artifact.submission

theorem submission_matches_artifact : submission=Artifact.submission := rfl

theorem certificate : Certificate submission 82560 808012019 248723 :=
  S16.Assembly.certified S16.Assembly.checkerLaw

end CommitGolf.Challenge
