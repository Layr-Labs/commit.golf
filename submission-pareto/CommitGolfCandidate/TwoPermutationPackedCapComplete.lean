import CommitGolfCandidate.TwoPermutationPackedCapSuffix
import CommitGolfCandidate.TwoPermutationPackedCapDecode

namespace TwoPermutationPrototype.Packed.Checker
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.Sampling

theorem execute_cap_suffix (oracle : Oracle) (groups : List Nat) (before : MachineState)
    (pointer claim fuel : Nat) (ready : CapSuffixReady groups before pointer claim)
    (fuelBound : 25056 ≤ fuel) : CapFinished oracle groups before pointer claim fuel :=
  execute_cap_suffix_with actualFrontier oracle groups before pointer claim fuel ready fuelBound

theorem canonical_cap_heap (oracle : Oracle) (leaves : DigestTape) :
    CapHeapCorrect oracle (transcriptHeap true oracle.compression leaves) := by
  intro node positive below
  have room : 256 ≤ LENGTH := by decide
  rw [transcript_heap_parent true oracle.compression leaves node positive (by omega)]
  unfold projectInternal projectNode
  simp only [↓reduceIte, show ¬ levelFull ≤ node by unfold levelFull; omega, show ¬ levelLow ≤ node by unfold levelLow; omega]
  rfl

end TwoPermutationPrototype.Packed.Checker
