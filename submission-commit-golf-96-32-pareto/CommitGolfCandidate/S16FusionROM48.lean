import CommitGolfCandidate.S16Fusion
namespace CommitGolfCandidate.S16.Fusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 RungA.Kernel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
theorem b48 : Sites bulkAt 48 27 full := by decide +kernel
theorem t48 : Sites tailAt 48 27 full := by decide +kernel
theorem b49 : Sites bulkAt 49 27 full := by decide +kernel
theorem t49 : Sites tailAt 49 27 full := by decide +kernel
theorem b50 : Sites bulkAt 50 27 full := by decide +kernel
theorem t50 : Sites tailAt 50 27 full := by decide +kernel
theorem b51 : Sites bulkAt 51 27 full := by decide +kernel
theorem t51 : Sites tailAt 51 27 full := by decide +kernel
theorem b52 : Sites bulkAt 52 27 full := by decide +kernel
theorem t52 : Sites tailAt 52 27 full := by decide +kernel
theorem b53 : Sites bulkAt 53 27 full := by decide +kernel
theorem t53 : Sites tailAt 53 27 full := by decide +kernel
theorem b54 : Sites bulkAt 54 27 full := by decide +kernel
theorem t54 : Sites tailAt 54 10 tail := by decide +kernel
theorem b55 : Sites bulkAt 55 27 full := by decide +kernel
theorem b56 : Sites bulkAt 56 27 full := by decide +kernel
theorem b57 : Sites bulkAt 57 27 full := by decide +kernel
theorem b58 : Sites bulkAt 58 27 full := by decide +kernel
theorem b59 : Sites bulkAt 59 27 full := by decide +kernel
end CommitGolfCandidate.S16.Fusion
