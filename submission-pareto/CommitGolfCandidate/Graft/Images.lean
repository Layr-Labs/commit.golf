import CommitGolf.Artifact
import CommitGolfCandidate.C18.Resources
import CommitGolfCandidate.C19B.CommitFacts
import CommitGolfCandidate.Graft.OpenRuns
import CommitGolfCandidate.Graft.OpenMeaning
import CommitGolfCandidate.Graft.Checker
import CommitGolfCandidate.Graft.CommitMeaning
import CommitGolfCandidate.GT.Tree

/-! # Graft obligations for the build A images

Every field of `GraftObligations` for the artifact generated from `programs.json`
(66,736-byte proofs, 602,678,580 commit cycles, 121,615 opening cycles at permutation price 8):

* `admission`: decision on the images (`C18.admission`);
* `commit`: commit resources (`C19B.Prover.commit`, exact cycle and call counts of every run);
* `opening`: opener success, budgets and proof length (`graft_open_runs`);
* `termination`, `checkCalls`, `accepts`, `trace`: grafted checker (`Graft/Checker.lean`);
* `Inv`, `commitMeaning`: trapdoor invariant and commit values (`Graft/CommitGlue.lean`,
  `Graft/CommitMeaning.lean`);
* `openMeaning`: opener values (`graft_open_meaning`). -/

namespace CommitGolfCandidate.Graft.Images
open CommitGolf CommitGolfCandidate.Graft

/-- The obligations, given the deterministic tree-phase statement `TreeRuns`. -/
def obligationsOf (tree : TreeRuns Artifact.submission Leaf.image Leaf.REST) :
    GraftObligations Artifact.submission 66736 602678580 121615 where
  admission := CommitGolf.C18.admission
  commit := C19B.Prover.commit
  opening := graft_open_runs
  termination := CheckerProof.graft_termination
  checkCalls := CheckerProof.graft_check_calls
  Inv := Inv Artifact.submission
  commitMeaning := commit_meaning_of_treeRuns tree
  openMeaning := graft_open_meaning
  accepts := CheckerProof.graft_accepts
  trace := CheckerProof.graft_trace

/-- The obligations, closed. -/
def obligations : GraftObligations Artifact.submission 66736 602678580 121615 :=
  obligationsOf CommitGolfCandidate.Graft.tree_runs

end CommitGolfCandidate.Graft.Images
