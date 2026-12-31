import CommitGolfCandidate.D2Chunks
import CommitGolfCandidate.D2CoreFull
import CommitGolfCandidate.D2BumpSites
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4

/-- The nine-phase row cursor and the 42-tile level-five bank have joint
    period 126. Check the suffix at every actual PC, not just one bank. -/
theorem backs : ∀ j : Fin 126,
    listedFast (refPC j + 862) (instructions j.val (unifiedCore.drop 850)) = true := by decide +kernel
end CommitGolfCandidate.RungD.Tile
