import CommitGolfCandidate.D2ROMSites0
import CommitGolfCandidate.D2ROMSites1
import CommitGolfCandidate.D2ROMSites2
import CommitGolfCandidate.D2CoreRagged
import CommitGolfCandidate.RDGroup
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
theorem bulkListed (j : Fin 126) : listed (refPC j) (instructions j.val (coreAt j.val)) := by
  by_cases h1 : j.val < 42
  · have h := bulkBlock0 ⟨j.val, h1⟩
    simpa only [Nat.zero_add, Fin.eta] using fastSound h
  · by_cases h2 : j.val < 84
    · have h := bulkBlock1 ⟨j.val - 42, by omega⟩
      have eq : 42 + (j.val - 42) = j.val := by omega
      have feq : (⟨42 + (j.val - 42), by omega⟩ : Fin 126) = j := Fin.ext eq
      rw [feq, eq] at h
      exact fastSound h
    · have h := bulkBlock2 ⟨j.val - 84, by omega⟩
      have eq : 84 + (j.val - 84) = j.val := by omega
      have feq : (⟨84 + (j.val - 84), by omega⟩ : Fin 126) = j := Fin.ext eq
      rw [feq, eq] at h
      exact fastSound h
theorem finishListed : ∀ j : Fin 126, listed (refPC j + (1003 + turnCharge j.val)) (instructions j.val (finishOps (j.val % 84))) := by decide +kernel
theorem raggedListed : listed 210060 (instructions 0 raggedCore) ∧ listed 210755 (instructions 0 (finishOps 0)) :=
  ⟨fastSound (by decide +kernel), by decide +kernel⟩
end CommitGolfCandidate.RungD.Tile
