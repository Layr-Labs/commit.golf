import CommitGolfCandidate.GradedFusion.FusionGradeContent
import CommitGolfCandidate.GradedFusion.FusionUpperEntry

namespace GradedFusion.Honest
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.F64
open TwoPermutationPrototype.Sampling (PairWord pairedSaltTape)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

def realTree (o : Oracle) (msg : Message) (w : List (List PairWord)) :=
  GradedParent.C8.gradedHeap o.compression
    (GradedTwoPermutation.Sampling.c3pFullLeafDigests o.compression
      (GradedTwoPermutation.Sampling.BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation)
      msg (pairedSaltTape w.flatten))

theorem gradedLowMatches (o : Oracle) (msg : Message) (w : List (List PairWord)) (n : Nat) (lo : 65536 ≤ n) :
    heap referenceB o msg (pairedSaltTape w.flatten) n = realTree o msg w n :=
  (lowGradedHeap _ _ n lo).symm

/-- Every retained fused root has the mathematical value of the graded tree for
    the same message, fixed oracle and complete tape of private coins. -/
theorem gradedRootRows (o : Oracle) (msg : Message) (w : List (List PairWord)) (good : GoodDraws w) :
    ∀ j < 262144, readBuffer (upperState o msg w) (tdBase+32*(262144+j)) 32 = realTree o msg w (262144+j) := by
  intro j hj
  obtain ⟨_,_,_,_,_,_,_,_,_,_,roots,_⟩ := upperEntryContents o msg w good
  exact (roots j hj).trans (gradedLowMatches o msg w _ (by omega))

end GradedFusion.Honest
