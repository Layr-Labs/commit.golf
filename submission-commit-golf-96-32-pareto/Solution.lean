import CommitGolfCandidate.SecurityBridge
import CommitGolf.Artifact

/-! Stage 2A Pareto candidate for `eigenlabs/commit-golf` (`commit-golf-96-32-pareto` track):
`proofBytes = 65321`, `commitCycles = 6543099747`, `openingCycles = 576000`.
The certificate is indexed by the submitted RV64IM images and bounds. -/
namespace CommitGolf.Challenge

def submission : CommitGolf.Submission := CommitGolfCandidate.submission

set_option maxRecDepth 100000 in
theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := by
  rfl

theorem certificate : CommitGolf.Certificate submission 65321 6543099747 576000 :=
  CommitGolfCandidate.pareto_certificate

end CommitGolf.Challenge
