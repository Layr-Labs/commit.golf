import CommitGolfCandidate.GradedFusion.FusionSeedSim
import CommitGolfCandidate.GradedReference.C9OBytes

namespace GradedFusion.Honest
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.F64 GradedFusion.Opening GradedParent.C9 GradedTwoPermutation.RV64
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

theorem readableBound (P : Positions) (n : Nat) (read : BReader.readable P n) : n < 16777216 := by
  rcases read with ⟨_,hi⟩|⟨h,j,sel,rfl⟩
  · omega
  · have hb := selectedBound P sel
    obtain ⟨lo,hi,_⟩ := sel
    interval_cases h <;> norm_num [LENGTH,LOG_LENGTH] at hb ⊢ <;> omega

theorem readerNode (o : Oracle) (td : TD) (P : Positions) (t : MachineState)
    (fix : Rebuilt .B (parent .B o.compression) P (savedState (init td P)) t)
    (n : Nat) (bound : n<16777216) :
    mNode (GradedParent.C8.oM0 (virtualTD t) P) n = readBuffer t (tdBase+32*n) 32 := by
  rw [show tdBase+32*n=8*(GradedParent.C8.TDw+4*n) by change 4294971424+32*n=8*(536871428+4*n); omega,
    C3Leaves.c3_read_digest]
  unfold mNode
  apply congrArg GradedTwoPermutation.Sampling.packDigestWords
  funext ⟨k,hk⟩
  exact referenceWord o td P t fix _ (by change 536871428+4*n+k < 2^33; omega)

theorem readerReply (o : Oracle) (td : TD) (P : Positions) (t : MachineState)
    (fix : Rebuilt .B (parent .B o.compression) P (savedState (init td P)) t) (i : Index) :
    mReply (GradedParent.C8.oM0 (virtualTD t) P) i = readBuffer t (tdBase+replyOffset+200*i.val) 200 := by
  have size : i.val < 16777216 := i.isLt
  rw [show tdBase+replyOffset+200*i.val=8*(GradedParent.C8.TDw+67108885+25*i.val) by
    unfold tdBase replyOffset; change _=8*(536871428+67108885+25*i.val); omega,read_permutation_window]
  unfold mReply
  apply congrArg packBuffer
  funext ⟨k,hk⟩
  exact referenceWord o td P t fix _ (by change 536871428+67108885+25*i.val+k < 2^33; omega)

end GradedFusion.Honest
