import CommitGolfCandidate.W64GroupPointers

namespace CommitGolfCandidate.W64.Pointers
open CommitGolf RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 W64.Slots
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Packed-image checks for lanes 0–21 in all four placements. -/
theorem lane0 : testedLane 0=true := by decide +kernel
theorem lane1 : testedLane 1=true := by decide +kernel
theorem lane2 : testedLane 2=true := by decide +kernel
theorem lane3 : testedLane 3=true := by decide +kernel
theorem lane4 : testedLane 4=true := by decide +kernel
theorem lane5 : testedLane 5=true := by decide +kernel
theorem lane6 : testedLane 6=true := by decide +kernel
theorem lane7 : testedLane 7=true := by decide +kernel
theorem lane8 : testedLane 8=true := by decide +kernel
theorem lane9 : testedLane 9=true := by decide +kernel
theorem lane10 : testedLane 10=true := by decide +kernel
theorem lane11 : testedLane 11=true := by decide +kernel
theorem lane12 : testedLane 12=true := by decide +kernel
theorem lane13 : testedLane 13=true := by decide +kernel
theorem lane14 : testedLane 14=true := by decide +kernel
theorem lane15 : testedLane 15=true := by decide +kernel
theorem lane16 : testedLane 16=true := by decide +kernel
theorem lane17 : testedLane 17=true := by decide +kernel
theorem lane18 : testedLane 18=true := by decide +kernel
theorem lane19 : testedLane 19=true := by decide +kernel
theorem lane20 : testedLane 20=true := by decide +kernel
theorem lane21 : testedLane 21=true := by decide +kernel

end CommitGolfCandidate.W64.Pointers
