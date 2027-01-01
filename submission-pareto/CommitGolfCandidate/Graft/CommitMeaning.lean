import CommitGolfCandidate.Graft.Leaf.Phase
import CommitGolfCandidate.Graft.TreeBridge

/-! `commitMeaning` of `GraftObligations` for build A, reduced to the deterministic tree statement:
`TreeRuns Artifact.submission Leaf.image Leaf.REST` (from every `LeafGood` state at word 90200, the coin-free rest
of the commit run halts with the graft root and a `GraftInv` trapdoor). -/

namespace CommitGolfCandidate.Graft
open CommitGolf

theorem commit_meaning_of_treeRuns (h : TreeRuns Artifact.submission Leaf.image Leaf.REST) :
    GraftCommitMeaning Artifact.submission (Inv Artifact.submission) :=
  Leaf.commit_meaning_of_tree (tree_of_run0 _ _ _ h)

end CommitGolfCandidate.Graft
