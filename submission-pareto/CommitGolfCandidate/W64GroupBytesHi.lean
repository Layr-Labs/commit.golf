import CommitGolfCandidate.W64GroupPointers

namespace CommitGolfCandidate.W64.Pointers
open CommitGolf RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 W64.Slots
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Packed-image checks for lanes 43–63 in all four placements. -/
theorem lane43 : testedLane 43=true := by decide +kernel
theorem lane44 : testedLane 44=true := by decide +kernel
theorem lane45 : testedLane 45=true := by decide +kernel
theorem lane46 : testedLane 46=true := by decide +kernel
theorem lane47 : testedLane 47=true := by decide +kernel
theorem lane48 : testedLane 48=true := by decide +kernel
theorem lane49 : testedLane 49=true := by decide +kernel
theorem lane50 : testedLane 50=true := by decide +kernel
theorem lane51 : testedLane 51=true := by decide +kernel
theorem lane52 : testedLane 52=true := by decide +kernel
theorem lane53 : testedLane 53=true := by decide +kernel
theorem lane54 : testedLane 54=true := by decide +kernel
theorem lane55 : testedLane 55=true := by decide +kernel
theorem lane56 : testedLane 56=true := by decide +kernel
theorem lane57 : testedLane 57=true := by decide +kernel
theorem lane58 : testedLane 58=true := by decide +kernel
theorem lane59 : testedLane 59=true := by decide +kernel
theorem lane60 : testedLane 60=true := by decide +kernel
theorem lane61 : testedLane 61=true := by decide +kernel
theorem lane62 : testedLane 62=true := by decide +kernel
theorem lane63 : testedLane 63=true := by decide +kernel

end CommitGolfCandidate.W64.Pointers
