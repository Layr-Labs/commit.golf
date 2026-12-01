import CommitGolfCandidate.RungARotTables
namespace CommitGolfCandidate.RungA.Rot
open Kernel
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
theorem bulkPart0 : Sites bulkAt 0 full := by decide +kernel
theorem lastPart0 : Sites lastAt 0 full := by decide +kernel
theorem bulkPart1 : Sites bulkAt 1 full := by decide +kernel
theorem lastPart1 : Sites lastAt 1 full := by decide +kernel
theorem bulkPart2 : Sites bulkAt 2 full := by decide +kernel
theorem lastPart2 : Sites lastAt 2 full := by decide +kernel
theorem bulkPart3 : Sites bulkAt 3 full := by decide +kernel
theorem lastPart3 : Sites lastAt 3 full := by decide +kernel
theorem bulkPart4 : Sites bulkAt 4 full := by decide +kernel
theorem lastPart4 : Sites lastAt 4 full := by decide +kernel
theorem bulkPart5 : Sites bulkAt 5 full := by decide +kernel
theorem lastPart5 : Sites lastAt 5 full := by decide +kernel
end CommitGolfCandidate.RungA.Rot
