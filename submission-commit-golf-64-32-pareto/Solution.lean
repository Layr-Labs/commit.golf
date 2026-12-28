import CommitGolfCandidate.Properties
import CommitGolfCandidate.Binding
import CommitGolfCandidate.Execution
import CommitGolfCandidate.OpeningInput
import CommitGolfCandidate.CheckInput
import CommitGolfCandidate.Budgets
import CommitGolfCandidate.CheckAcceptance
import CommitGolfCandidate.Completeness
import CommitGolfCandidate.BindingSecurity
import CommitGolfCandidate.HidingSecurity
import CommitGolf.Artifact
import CommitGolfCandidate.LeafResourceBridge
import CommitGolfCandidate.ResourceTests

/-! Certified initial machine implementation. Every requirement below is proved
for these same RISC-V images, including adaptive binding and commitment-and-opening
hiding. The comparator replays this theorem against the fixed challenge statement. -/
namespace CommitGolf.Challenge

def submission : CommitGolf.Submission := CommitGolfCandidate.submission

set_option maxRecDepth 100000 in
theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := by
  rfl

theorem certificate : CommitGolf.Certificate submission 102400 3959423012 48670 where
  admission := CommitGolfCandidate.submission_admission
  machineSuccess := CommitGolfCandidate.submission_machine_success
  termination := CommitGolfCandidate.submission_termination
  completeness := CommitGolfCandidate.submission_completeness
  honestBudgets := CommitGolfCandidate.submission_honest_budgets
  proofSize := CommitGolfCandidate.submission_proof_size
  proverCycles := CommitGolfCandidate.submission_prover_cycles
  binding := CommitGolfCandidate.submission_binding
  hidingProperty := CommitGolfCandidate.submission_hiding

end CommitGolf.Challenge

-- The commitment covers 2^24 leaves.
-- Each of the 128 openings carries a 32-byte salt and 24 sibling digests.
-- Check the baseline proof size and cycle accounting.
example : (128 * (32 + 24 * 32) : Nat) = 102400 := rfl
example : (236 * 2 ^ 24 + 36 : Nat) = 3959423012 := rfl
example : (380 * 128 + 30 : Nat) = 48670 := rfl
example : (3959423012 + 48670 : Nat) = 3959471682 := rfl
