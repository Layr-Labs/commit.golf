import CommitGolfCandidate.W64CommitRun
import CommitGolfCandidate.W64OpeningLaw
import CommitGolfCandidate.W64Laws
import CommitGolfCandidate.W64Virtual
import CommitGolfCandidate.W64Serialize
import CommitGolfCandidate.W64RootCopy
import CommitGolfCandidate.W64Setup
import CommitGolfCandidate.W64Latch
import CommitGolfCandidate.W64LeafFrame
import CommitGolfCandidate.W64Cells
import CommitGolfCandidate.W64GroupPointers
import CommitGolfCandidate.W64RootMask
import CommitGolfCandidate.W64UpperRows
import CommitGolfCandidate.W64WriterBudget
import CommitGolfCandidate.W64Tile
import CommitGolfCandidate.W64Frame
import CommitGolfCandidate.W64GroupCode
import CommitGolfCandidate.W64GroupRoot
import CommitGolfCandidate.W64OpenEntry
import CommitGolfCandidate.W64ReplayRow
import CommitGolfCandidate.W64Empty
import CommitGolfCandidate.W64Pairs
import CommitGolfCandidate.W64ReadSet
import CommitGolfCandidate.W64Writer
import CommitGolfCandidate.W64OpeningCode

namespace CommitGolf.Challenge

def submission : Submission := Artifact.submission

theorem submission_matches_artifact : submission = Artifact.submission := rfl

theorem certificate : Certificate submission 71904 505092471 158216 :=
  CommitGolfCandidate.W64.assemble CommitGolfCandidate.W64.Commit.law CommitGolfCandidate.W64.OpenRun.law

end CommitGolf.Challenge
