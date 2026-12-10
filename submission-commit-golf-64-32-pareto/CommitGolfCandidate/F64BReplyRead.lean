import CommitGolfCandidate.F64BOpenInput

namespace CommitGolfCandidate.F64.BOpening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.PackedOpening
open TwoPermutationPrototype.PackedOpening.Prepass TwoPermutationPrototype.PackedCertificate
open TwoPermutationPrototype.RV64.C3P (pInput pLeaves replyW)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 130000
set_option pp.maxSteps 900
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode setupPrefix proofFromTrapdoor trapdoorOf honestYs

theorem repliesWords {o m salts ps pre post}
    (stored : Stored referenceB o m salts (readBuffer pre tdBase tdBytes))
    (fixed : Rebuilt .B (parent .B o.compression) ps pre post) :
    ∀ j (hj : j < 2 ^ 24), (window (memoryView post) (replyW + 25 * j) : Words 25) =
      replyWords (o.permutation (pInput o m salts ⟨j, hj⟩)) := by
  intro j hj
  have rep := repairedReplies stored fixed ⟨j, hj⟩
  have address : tdBase + (replyOffset + 200*j) = 8*(replyW + 25*j) := by
    unfold tdBase replyOffset replyW; omega
  rw [address, read_permutation_window] at rep
  exact (TwoPermutationPrototype.PackedOpening.reply_pack _).symm.trans (congrArg replyWords rep)

end CommitGolfCandidate.F64.BOpening
