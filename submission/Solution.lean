import CommitGolfCandidate.W64C7HonestAccept

namespace CommitGolf.Challenge

def submission : Submission := Artifact.submission

theorem submission_matches_artifact : submission = Artifact.submission := rfl

theorem certificate : Certificate submission 71544 503979669 149198 :=
  CommitGolfCandidate.W64C7.Laws.c7_certificate
    (CommitGolfCandidate.W64C7.CheckFinal.c7_check_contracts_of_nonempty_honest
      CommitGolfCandidate.W64C7.Honest.c7_honest_accepts_nonempty)

end CommitGolf.Challenge
