import CommitGolfCandidate.ReconstructedLeafContent
import CommitGolfCandidate.ReconstructedLeafModel
import CommitGolfCandidate.ReconstructedLeafCodeReceipts

/-! # Lane Y leaf phase

The tile (words 8429..53524, `LeafCode`) runs `headOps`, phase A (2048 x `aOps`: `q`, `r` compressions),
`midOps`, phase B (2048 x `bBody`: salt copy, tags, permutation, feed-forward, heap tag) and `tailOps`;
words 53525..53527 decrement `x20` (8192 tiles) and jump back to 8429.
Leaf `j` (slot `s = j % 2048`) reads table slot `j` through `x8` and writes its heap slot through `x19`. -/

namespace CommitGolfCandidate.Reconstruction.LeafTrace
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open LeafModel LeafContent CommitBlocks CommitSetup

def startState (msg : Message) (r : BitVec (128*LENGTH)) :=
  CommitKey.tileStart (Artifact.submission.initialState .commit msg) r

end CommitGolfCandidate.Reconstruction.LeafTrace
