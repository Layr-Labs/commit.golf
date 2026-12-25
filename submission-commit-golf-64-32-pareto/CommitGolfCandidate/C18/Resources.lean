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

/-- Commit instruction count of the pair-merged-salt image: one `RANDOM(32)` per leaf pair
(`8388608` calls at `4` cycles) instead of one `RANDOM(16)` per leaf. -/
def commitSteps : Nat := 312140892

theorem commit_ledger : commitSteps = 312140892 ∧ commitSteps ≤ 2 ^ 31 ∧
    commitSteps + 7 * 50331647 + 29 * 16777216 + 4 * 8388608 = 1184556117 := by decide

def wire (k : Nat) := 4096 + 560 * k + (if k = 1 then 2048 else 0)
def openSteps (k : Nat) := 1049 + 366 * k + (if k = 1 then 516 else 0)
def openCycles (k : Nat) := openSteps k + 7 * (57 * k) + 29 * k
def checkSteps (k : Nat) := 2000 + 500 * k

theorem batch_bound :
    wire BATCH ≤ 75776 ∧ openCycles BATCH ≤ 102681 := by
  unfold wire openCycles openSteps BATCH
  decide

theorem commit_calls : 50331647 + 16777216 ≤ COMMIT_BUDGET := by decide

theorem public_calls (k : Nat) (hk : k ≤ LENGTH) :
    57 * k + k ≤ OPEN_BUDGET k ∧ (k = 1 → 84 ≤ CHECK_BUDGET k) ∧
      (2 ≤ k → 127 + 20 * k ≤ CHECK_BUDGET k) ∧ 127 + 20 * k ≤ 2 ^ 31 := by
  change k ≤ 16777216 at hk
  unfold OPEN_BUDGET CHECK_BUDGET
  omega

theorem sufficient_space_fuel (k : Nat) (hk : k ≤ LENGTH) :
    wire k ≤ 17179869184 ∧ openSteps k ≤ 2 ^ 40 ∧ checkSteps k ≤ 2 ^ 40 := by
  change k ≤ 16777216 at hk
  unfold wire openSteps checkSteps
  split_ifs <;> omega

end CommitGolf.C18
