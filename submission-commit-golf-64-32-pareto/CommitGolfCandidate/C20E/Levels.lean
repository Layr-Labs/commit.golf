import CommitGolfCandidate.C20E.Tagged
import CommitGolfCandidate.C20C.Chain
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 4000000
def pathFields (f : Nat → Digest) (i : Index) := (List.range 16).map (sibling f i)

/-- All sixteen levels of a single record. C20C.Chain supplies the
instruction checks for every block in the frozen checker. -/
theorem all_levels (o : Oracle) (d : DigestTape) (i : Index) :
    Advance o (gradedHeap o.compression d) i 4437 0 5178 16
      (pathFields (gradedHeap o.compression d) i) := by
  have b1 : Advance o (gradedHeap o.compression d) i 4437 0 4466 1
      [sibling (gradedHeap o.compression d) i 0] := full1 o d i code1
  have b2 : Advance o (gradedHeap o.compression d) i 4466 1 4494 2
      [sibling (gradedHeap o.compression d) i 1] := full2 o d i code2
  have b3 : Advance o (gradedHeap o.compression d) i 4494 2 4535 3
      [sibling (gradedHeap o.compression d) i 2] := packed o d i code3 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have b4 : Advance o (gradedHeap o.compression d) i 4535 3 4576 4
      [sibling (gradedHeap o.compression d) i 3] := packed o d i code4 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have b5 : Advance o (gradedHeap o.compression d) i 4576 4 4617 5
      [sibling (gradedHeap o.compression d) i 4] := packed o d i code5 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have b6 : Advance o (gradedHeap o.compression d) i 4617 5 4658 6
      [sibling (gradedHeap o.compression d) i 5] := packed o d i code6 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have b7 : Advance o (gradedHeap o.compression d) i 4658 6 4699 7
      [sibling (gradedHeap o.compression d) i 6] := packed o d i code7 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have b8 : Advance o (gradedHeap o.compression d) i 4699 7 4740 8
      [sibling (gradedHeap o.compression d) i 7] := packed o d i code8 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have b9 : Advance o (gradedHeap o.compression d) i 4740 8 4788 9
      [sibling (gradedHeap o.compression d) i 8] := tagged o d i 0 code9 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b10 : Advance o (gradedHeap o.compression d) i 4788 9 4839 10
      [sibling (gradedHeap o.compression d) i 9] := tagged o d i 1 code10 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b11 : Advance o (gradedHeap o.compression d) i 4839 10 4893 11
      [sibling (gradedHeap o.compression d) i 10] := tagged o d i 2 code11 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b12 : Advance o (gradedHeap o.compression d) i 4893 11 4950 12
      [sibling (gradedHeap o.compression d) i 11] := tagged o d i 3 code12 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b13 : Advance o (gradedHeap o.compression d) i 4950 12 5007 13
      [sibling (gradedHeap o.compression d) i 12] := tagged o d i 4 code13 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b14 : Advance o (gradedHeap o.compression d) i 5007 13 5064 14
      [sibling (gradedHeap o.compression d) i 13] := tagged o d i 5 code14 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b15 : Advance o (gradedHeap o.compression d) i 5064 14 5121 15
      [sibling (gradedHeap o.compression d) i 14] := tagged o d i 6 code15 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b16 : Advance o (gradedHeap o.compression d) i 5121 15 5178 16
      [sibling (gradedHeap o.compression d) i 15] := tagged o d i 7 code16 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  intro s A Q fs g
  exact (b1.trans (b2.trans (b3.trans (b4.trans (b5.trans (b6.trans (b7.trans (b8.trans (b9.trans (b10.trans (b11.trans (b12.trans (b13.trans (b14.trans (b15.trans (b16)))))))))))))))) g

end C20E
