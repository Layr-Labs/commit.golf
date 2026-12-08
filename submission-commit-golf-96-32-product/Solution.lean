import CommitGolfCandidate.RungARotating
import CommitGolfCandidate.RungAAssembly
import CommitGolfCandidate.RungAOpeningProof
namespace CommitGolf.Challenge
open CommitGolfCandidate.RungA
def submission : CommitGolf.Submission := Artifact.submission
theorem submission_matches_artifact : submission=Artifact.submission := rfl
theorem certificate : Certificate submission 70080 840681239 112581 :=
  Assembly.certified (openingWithCommit _) rotatingCommitLaw
end CommitGolf.Challenge
