import CommitGolfCandidate.GT.Bridge
import CommitGolfCandidate.Graft.Leaf.Phase

/-! The last open obligation of build A's commit meaning. -/
namespace CommitGolfCandidate.Graft
open CommitGolf

theorem tree_runs : TreeRuns Artifact.submission Leaf.image Leaf.REST :=
  GT.tree_runs_of _ Leaf.exact_image _ (by unfold Leaf.REST; omega)

end CommitGolfCandidate.Graft
