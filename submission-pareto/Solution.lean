import CommitGolfCandidate.SecurityBridge
import CommitGolf.Artifact

/-! Design Beta-Clean Pareto candidate for `eigenlabs/commit-golf` (`pareto` track):
`proofBytes = 65207`, `commitCycles = 3556837847`, `openingCycles = 565000`.
The certificate is indexed by the submitted RV64IM images and bounds. -/
namespace CommitGolf.Challenge

def submission : CommitGolf.Submission := CommitGolfCandidate.submission

set_option maxRecDepth 100000 in
theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := by
  rfl

theorem certificate : CommitGolf.Certificate submission 65207 3556837847 565000 :=
  CommitGolfCandidate.pareto_certificate

end CommitGolf.Challenge
