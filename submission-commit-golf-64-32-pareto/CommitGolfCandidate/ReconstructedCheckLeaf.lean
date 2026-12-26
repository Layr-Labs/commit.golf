import CommitGolfCandidate.ReconstructedCheckLeafCall

namespace CommitGolfCandidate.Reconstruction.CheckLeaf
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Binding
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling

/-- The public rows of the checker's leaf block, in call order: `q = C(E[0:64))`, `r = C(E[192:256))`,
then the permutation of the window. -/
def rows (o : Oracle) (idx : Index) (n : Words 2) (msg : Words 32) :=
  yRows o.permutation o.compression idx (ySaltOf n) (yEntryOf msg)

end CommitGolfCandidate.Reconstruction.CheckLeaf
