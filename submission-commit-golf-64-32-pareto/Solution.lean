import CommitGolfCandidate.SecurityBridge
import CommitGolf.Artifact

/-! Stage 2A Pareto candidate for `eigenlabs/commit-golf` (`pareto` track):
`proofBytes = 65273`, `commitCycles = 4177713159`, `openingCycles = 572000`.
The certificate is indexed by the submitted RV64IM images and bounds. -/
namespace CommitGolf.Challenge

def submission : CommitGolf.Submission := CommitGolfCandidate.submission

set_option maxRecDepth 100000 in
theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := by
  rfl

theorem certificate : CommitGolf.Certificate submission 65273 4177713159 572000 :=
  CommitGolfCandidate.pareto_certificate

end CommitGolf.Challenge
