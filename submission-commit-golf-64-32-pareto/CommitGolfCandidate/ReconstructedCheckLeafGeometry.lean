import CommitGolfCandidate.ReconstructedCheckLeaf

namespace CommitGolfCandidate.Reconstruction.CheckLeafGeometry
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Binding CheckValues CheckOracleMemory CheckRecorded CheckLeafCall
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2048

structure Geometry where
  frame : Nat
  message : Nat

structure Placed (g : Geometry) : Prop where
  frameA : g.frame%8=0
  msgA : g.message%8=0
  frameRoom : g.frame+2400≤MEMORY_BYTES
  msgRoom : g.message+256≤MEMORY_BYTES
  apart : g.frame+2400≤g.message ∨ g.message+256≤g.frame

def base (g : Geometry) : Nat→Nat | 1=>g.frame | 2=>g.message | _=>0

end CommitGolfCandidate.Reconstruction.CheckLeafGeometry
