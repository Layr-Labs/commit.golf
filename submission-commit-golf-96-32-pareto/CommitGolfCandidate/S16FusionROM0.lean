import CommitGolfCandidate.S16Fusion
namespace CommitGolfCandidate.S16.Fusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 RungA.Kernel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
theorem b0 : Sites bulkAt 0 27 full := by decide +kernel
theorem t0 : Sites tailAt 0 27 full := by decide +kernel
theorem b1 : Sites bulkAt 1 27 full := by decide +kernel
theorem t1 : Sites tailAt 1 27 full := by decide +kernel
theorem b2 : Sites bulkAt 2 27 full := by decide +kernel
theorem t2 : Sites tailAt 2 27 full := by decide +kernel
theorem b3 : Sites bulkAt 3 27 full := by decide +kernel
theorem t3 : Sites tailAt 3 27 full := by decide +kernel
theorem b4 : Sites bulkAt 4 27 full := by decide +kernel
theorem t4 : Sites tailAt 4 27 full := by decide +kernel
theorem b5 : Sites bulkAt 5 27 full := by decide +kernel
theorem t5 : Sites tailAt 5 27 full := by decide +kernel
theorem b6 : Sites bulkAt 6 27 full := by decide +kernel
theorem t6 : Sites tailAt 6 27 full := by decide +kernel
theorem b7 : Sites bulkAt 7 27 full := by decide +kernel
theorem t7 : Sites tailAt 7 27 full := by decide +kernel
theorem b8 : Sites bulkAt 8 27 full := by decide +kernel
theorem t8 : Sites tailAt 8 27 full := by decide +kernel
theorem b9 : Sites bulkAt 9 27 full := by decide +kernel
theorem t9 : Sites tailAt 9 27 full := by decide +kernel
theorem b10 : Sites bulkAt 10 27 full := by decide +kernel
theorem t10 : Sites tailAt 10 27 full := by decide +kernel
theorem b11 : Sites bulkAt 11 27 full := by decide +kernel
theorem t11 : Sites tailAt 11 27 full := by decide +kernel
end CommitGolfCandidate.S16.Fusion
