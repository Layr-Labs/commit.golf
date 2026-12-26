import CommitGolfCandidate.ReconstructedLeafContent
import CommitGolfCandidate.ReconstructedYLeaf
import CommitGolfCandidate.ReconstructedHidingTranscript

namespace CommitGolfCandidate.Reconstruction.LeafTape
open CommitGolf TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open HidingTape LeafContent

/-- Leaf `i`'s Y reply uses exactly the table salt that the shared transcript builder sees.
Model: F1 `LeafTape.digest` (unfold + `SaltTable.tape_eq`; `(x.setWidth 128).setWidth 120 = x` for x : BitVec 120). -/
theorem digest (o : Oracle) (k : SaltTable.Key) (msg : Message) (i : Index) :
    outputDigest (lastReply o k msg i) =
      yFullLeafDigests (BiPermutation.equiv Block o.permutation) o.compression msg (SaltTable.tape k) i := by
  have salt : ((SaltTable.salt k i).setWidth 128).setWidth 120 = SaltTable.salt k i := by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  unfold yFullLeafDigests lastReply
  rw [SaltTable.tape_eq, salt]
  rfl

end CommitGolfCandidate.Reconstruction.LeafTape
