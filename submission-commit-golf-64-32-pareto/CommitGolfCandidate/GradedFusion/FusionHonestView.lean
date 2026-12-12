import CommitGolfCandidate.GradedFusion.FusionHonestOpen
import CommitGolfCandidate.GradedFusion.FusionEmpty

namespace GradedFusion.Honest
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.F64 GradedFusion.Opening GradedParent GradedParent.C9
open GradedTwoPermutation GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open TwoPermutationPrototype.Sampling (PairWord)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode List.range List.mapM

theorem transcriptForState (o : Oracle) (msg : Message) (P : Positions) (w : List (List PairWord)) (R : MachineState)
    (root : readBuffer R rootBase 32 = realTree o msg w 1)
    (high : ∀ n, 0 < n → n < 524288 → readBuffer R (tdBase+32*n) 32 = realTree o msg w n)
    (replies : ∀ i : Index, readBuffer R (tdBase+replyOffset+200*i.val) 200 =
      reply o msg (TwoPermutationPrototype.Sampling.pairedSaltTape w.flatten) i) :
    GradedParent.fixedOracleRun o (CommitGolf.Artifact.submission.scheme.opening (storedTD R) P >>= fun proof =>
      pure (readBuffer R rootBase 32,proof)) =
      pure (c3pHonestView C8.c4Builder o.compression (BiPermutation.equiv Block o.permutation) msg P
        (TwoPermutationPrototype.Sampling.pairedSaltTape w.flatten)) := by
  rw [fixed_oracle_run_bind]
  by_cases zero : P.card=0
  · rw [show GradedParent.fixedOracleRun o (CommitGolf.Artifact.submission.scheme.opening (storedTD R) P) = pure []
         from emptyProof o _ P zero,pure_bind,fixed_oracle_run_pure]
    apply congrArg Pure.pure; apply Prod.ext root
    change [] = C8.c4Proof (realTree o msg w) P _
    simp only [C8.c4Proof,ite_eq_left zero]
  · rw [honestNonempty o msg w R high replies P (by omega),pure_bind,fixed_oracle_run_pure]
    apply congrArg Pure.pure; exact Prod.ext root rfl

end GradedFusion.Honest
