import CommitGolfCandidate.D2Chunks
import CommitGolfCandidate.D2CoreFull
import CommitGolfCandidate.D2BumpSites
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4

/-- Check the final level-five addresses and conditional advances once per bank index. -/
theorem backs : ∀ j : Fin 42,
    listedFast (refPC ⟨j.val, by omega⟩ + 862) (instructions j.val (unifiedCore.drop 850)) = true := by decide +kernel
end CommitGolfCandidate.RungD.Tile
