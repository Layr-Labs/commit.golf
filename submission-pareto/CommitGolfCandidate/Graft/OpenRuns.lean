import CommitGolfCandidate.C19B.OpenBound
import CommitGolfCandidate.C19B.OpenRecordProof

/-! Opener resource facts of graft build A (field `opening` of `GraftObligations`): every opening run succeeds
with at most `OPEN_BUDGET` calls, and a full batch takes at most 121,615 cycles (perm 8) and 66,736 proof bytes. -/
namespace CommitGolfCandidate.Graft

theorem graft_open_runs :
    GradedParent.GraftMachine.GraftOpenRuns CommitGolf.Artifact.submission 121615 66736 :=
  C19B.Op.opening C19B.Op.record_body

#print axioms graft_open_runs

end CommitGolfCandidate.Graft
