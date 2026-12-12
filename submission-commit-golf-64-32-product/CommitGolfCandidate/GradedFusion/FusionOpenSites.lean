import CommitGolf.Artifact
import CommitGolfCandidate.F64OpenProgram

namespace GradedFusion.Opening

deriving instance DecidableEq for CommitGolf.Riscv.Instruction

end GradedFusion.Opening

namespace CommitGolfCandidate.F64.GradedRebuild
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
attribute [local irreducible] ArtifactEncoding.decode

abbrev trialOpening : Image := CommitGolf.Artifact.submission.image .opening
def trialOpenWord (i : Nat) : BitVec 32 :=
  if h : i < 12960 then CommitGolf.Artifact.openingCode.get 32 ⟨i,h⟩ else 0

theorem openFetch {i : Nat} {s : MachineState} (fit : i < 12960) (hp : BSites.site i s) :
    fetch trialOpening s = decodeInstruction (trialOpenWord i) := by
  rw [trialOpenWord,dite_eq_left fit]
  exact BSites.fetchedAt _ _ rfl fit s hp (by decide)

private theorem equalRebuild : ∀ i : Fin 263,
    trialOpenWord (12697+i.val) = BOpen.newWord (12697+i.val) := by decide +kernel

theorem trialFetchB (i : Nat) (hi : i<260) (s : MachineState) (hp : s.pc = pc (12697+i)) :
    fetch trialOpening s = some (.base (OpenProgram.expected .B i)) := by
  rw [openFetch (by omega) hp,equalRebuild ⟨i, Nat.lt_trans hi (by decide : 260 < 263)⟩,← BOpen.fetchedNew (by omega) hp]
  exact OpenProgram.bFetch i hi s hp

end CommitGolfCandidate.F64.GradedRebuild
