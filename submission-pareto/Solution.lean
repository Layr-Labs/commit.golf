import CommitGolfCandidate.SecurityBridge
import CommitGolf.Artifact

/-! Certified Pareto candidate implementation for `eigenlabs/commit-golf` (`pareto` track):
`proofBytes = 65322`, `commitCycles = 8136927587`, `openingCycles = 650000`.
Every certificate requirement is proved for the exact submitted RV64IM images. -/
namespace CommitGolf.Challenge

def submission : CommitGolf.Submission := CommitGolfCandidate.submission

set_option maxRecDepth 100000 in
theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := by
  rfl

theorem certificate : CommitGolf.Certificate submission 65322 8136927587 650000 :=
  CommitGolfCandidate.pareto_certificate

end CommitGolf.Challenge
