import CommitGolfCandidate.GradedFusion.FusionHonestView
import CommitGolfCandidate.GradedFusion.FusionCommitMeaning

namespace GradedFusion.Honest
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.F64 GradedFusion.Opening GradedParent GradedParent.C9
open GradedTwoPermutation GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode List.range List.mapM

theorem transcriptRefines : C3PTranscriptRefines CommitGolf.Artifact.submission.scheme C8.c4Builder := by
  intro o msg P
  let V := fun salts => c3pHonestView C8.c4Builder o.compression (BiPermutation.equiv Block o.permutation) msg P salts
  unfold executableTranscript
  rw [fixed_oracle_run_bind,distribution,bind_assoc]
  simp only [pure_bind]
  rw [bind_congr_of_forall_mem_support _ (g := fun w => (pure (V (pairedSaltTape w.flatten)) : ProbComp _)) ?step]
  case step =>
    intro w hw
    obtain ⟨root,high,replies⟩ := endContents o msg w (pairDraws_good w hw)
    exact transcriptForState o msg P w (endState o msg w) root high replies
  unfold pairDraws
  have flat := map_tiles_flatten (m := ProbComp) (List.range 2048) (List.range 4096)
    ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  have e : ((List.range 2048).mapM (fun _ => (List.range 4096).mapM (fun _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256)))) >>=
          fun w => (pure (V (pairedSaltTape w.flatten)) : ProbComp _)) =
      (((List.range 2048).flatMap (fun _ => List.range 4096)).mapM (fun _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256))) >>=
          fun words => pure (V (pairedSaltTape words))) := by
    rw [←flat,bind_assoc]
    simp only [pure_bind]
  rw [e]
  exact paired_salt_draws_uniform _ (by rw [TwoPermutationPrototype.PackedOpening.flat_map_const_length]; simp; rfl)
    (fun salts => pure (V salts))

end GradedFusion.Honest
