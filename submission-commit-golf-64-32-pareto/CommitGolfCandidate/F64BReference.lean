import CommitGolfCandidate.F64Interface
import CommitGolfCandidate.R1bWire

namespace CommitGolfCandidate.F64
open TwoPermutationPrototype

def referenceB : Reference where
  heap := Hybrid.heap
  wire := Hybrid.wireBuilder
  root := by intros; rfl

end CommitGolfCandidate.F64
