import CommitGolfCandidate.S16Fusion
namespace CommitGolfCandidate.S16.Fusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 RungA.Kernel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
theorem b24 : Sites bulkAt 24 27 full := by decide +kernel
theorem t24 : Sites tailAt 24 27 full := by decide +kernel
theorem b25 : Sites bulkAt 25 27 full := by decide +kernel
theorem t25 : Sites tailAt 25 27 full := by decide +kernel
theorem b26 : Sites bulkAt 26 27 full := by decide +kernel
theorem t26 : Sites tailAt 26 27 full := by decide +kernel
theorem b27 : Sites bulkAt 27 27 full := by decide +kernel
theorem t27 : Sites tailAt 27 27 full := by decide +kernel
theorem b28 : Sites bulkAt 28 27 full := by decide +kernel
theorem t28 : Sites tailAt 28 27 full := by decide +kernel
theorem b29 : Sites bulkAt 29 27 full := by decide +kernel
theorem t29 : Sites tailAt 29 27 full := by decide +kernel
theorem b30 : Sites bulkAt 30 27 full := by decide +kernel
theorem t30 : Sites tailAt 30 27 full := by decide +kernel
theorem b31 : Sites bulkAt 31 27 full := by decide +kernel
theorem t31 : Sites tailAt 31 27 full := by decide +kernel
theorem b32 : Sites bulkAt 32 27 full := by decide +kernel
theorem t32 : Sites tailAt 32 27 full := by decide +kernel
theorem b33 : Sites bulkAt 33 27 full := by decide +kernel
theorem t33 : Sites tailAt 33 27 full := by decide +kernel
theorem b34 : Sites bulkAt 34 27 full := by decide +kernel
theorem t34 : Sites tailAt 34 27 full := by decide +kernel
theorem b35 : Sites bulkAt 35 27 full := by decide +kernel
theorem t35 : Sites tailAt 35 27 full := by decide +kernel
end CommitGolfCandidate.S16.Fusion
