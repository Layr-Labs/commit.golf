import CommitGolfCandidate.W64GroupPointers

namespace CommitGolfCandidate.W64.Pointers
open CommitGolf RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 W64.Slots
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Packed-image checks for lanes 22–42 in all four placements. -/
theorem lane22 : testedLane 22=true := by decide +kernel
theorem lane23 : testedLane 23=true := by decide +kernel
theorem lane24 : testedLane 24=true := by decide +kernel
theorem lane25 : testedLane 25=true := by decide +kernel
theorem lane26 : testedLane 26=true := by decide +kernel
theorem lane27 : testedLane 27=true := by decide +kernel
theorem lane28 : testedLane 28=true := by decide +kernel
theorem lane29 : testedLane 29=true := by decide +kernel
theorem lane30 : testedLane 30=true := by decide +kernel
theorem lane31 : testedLane 31=true := by decide +kernel
theorem lane32 : testedLane 32=true := by decide +kernel
theorem lane33 : testedLane 33=true := by decide +kernel
theorem lane34 : testedLane 34=true := by decide +kernel
theorem lane35 : testedLane 35=true := by decide +kernel
theorem lane36 : testedLane 36=true := by decide +kernel
theorem lane37 : testedLane 37=true := by decide +kernel
theorem lane38 : testedLane 38=true := by decide +kernel
theorem lane39 : testedLane 39=true := by decide +kernel
theorem lane40 : testedLane 40=true := by decide +kernel
theorem lane41 : testedLane 41=true := by decide +kernel
theorem lane42 : testedLane 42=true := by decide +kernel

end CommitGolfCandidate.W64.Pointers
