import CommitGolf.Artifact
import CommitGolf.Statements

/-! Integer ledger lemmas for Wave 1B. Parameters are exact instruction/oracle counts. -/
namespace CommitGolf.C18
open CommitGolf.Riscv
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000
attribute [local irreducible] ArtifactEncoding.decode

theorem admission : Artifact.submission.Admission := by
  intro p
  cases p <;> simp only [Artifact.submission, Image.Valid, Image.byteSize, LayoutValid,
    dataBase, ArtifactEncoding.length_decode] <;> decide

def commitSteps : Nat := 345823339

theorem commit_ledger : commitSteps = 345823339 ∧ commitSteps ≤ 2 ^ 31 ∧
    commitSteps + 7 * 50331647 + 29 * 16777216 + 2 * 16777216 = 1218238564 := by decide

def wire (k : Nat) := 784 * k
def openSteps (k : Nat) := 12 + 533 * k
def openCycles (k : Nat) := openSteps k + 7 * (62 * k) + 29 * k
def checkSteps (k : Nat) := 16 + 651 * k

theorem batch_bound :
    wire BATCH ≤ 100352 ∧ openCycles BATCH ≤ 127500 := by
  unfold wire openCycles openSteps BATCH
  decide

theorem commit_calls : 50331647 + 16777216 ≤ COMMIT_BUDGET := by decide

theorem public_calls (k : Nat) (hk : k ≤ LENGTH) :
    62 * k + k ≤ OPEN_BUDGET k ∧ 26 * k + k ≤ CHECK_BUDGET k ∧
      26 * k + k ≤ 2 ^ 31 := by
  change k ≤ 16777216 at hk
  unfold OPEN_BUDGET CHECK_BUDGET
  omega

theorem sufficient_space_fuel (k : Nat) (hk : k ≤ LENGTH) :
    wire k ≤ 17179869184 ∧ openSteps k ≤ 2 ^ 40 ∧ checkSteps k ≤ 2 ^ 40 := by
  change k ≤ 16777216 at hk
  unfold wire openSteps checkSteps
  omega

end CommitGolf.C18
