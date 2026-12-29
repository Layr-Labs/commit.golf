import CommitGolfCandidate.D2ROMSites0
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
theorem stripeCopies : ∀ j : Fin 126, sameStripe j = true := by decide +kernel
end CommitGolfCandidate.RungD.Tile
