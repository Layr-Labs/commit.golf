import CommitGolfCandidate.C20Q.Tagged
import CommitGolfCandidate.C20C.Chain
namespace C20Q
open C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 4000000
def pathFields (f : Nat → Digest) (i : Index) := (List.range 15).map (sibling f i)

/-- All fifteen levels of a single record. C20C.Chain supplies the
instruction checks for every block in the frozen checker. -/
theorem all_levels (o : Oracle) (d : DigestTape) (i : Index) :
    Advance o (gradedHeap o.compression d) i 4436 0 5183 15
      (pathFields (gradedHeap o.compression d) i) := by
  have b1 : Advance o (gradedHeap o.compression d) i 4436 0 4464 1
      [sibling (gradedHeap o.compression d) i 0] := full1 o d i code1
  have b2 : Advance o (gradedHeap o.compression d) i 4464 1 4492 2
      [sibling (gradedHeap o.compression d) i 1] := full2 o d i code2
  have b3 : Advance o (gradedHeap o.compression d) i 4492 2 4533 3
      [sibling (gradedHeap o.compression d) i 2] := packed o d i code3 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have b4 : Advance o (gradedHeap o.compression d) i 4533 3 4574 4
      [sibling (gradedHeap o.compression d) i 3] := packed o d i code4 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have b5 : Advance o (gradedHeap o.compression d) i 4574 4 4615 5
      [sibling (gradedHeap o.compression d) i 4] := packed o d i code5 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have b6 : Advance o (gradedHeap o.compression d) i 4615 5 4656 6
      [sibling (gradedHeap o.compression d) i 5] := packed o d i code6 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have b7 : Advance o (gradedHeap o.compression d) i 4656 6 4697 7
      [sibling (gradedHeap o.compression d) i 6] := packed o d i code7 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have b8 : Advance o (gradedHeap o.compression d) i 4697 7 4738 8
      [sibling (gradedHeap o.compression d) i 7] := packed o d i code8 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have b9 : Advance o (gradedHeap o.compression d) i 4738 8 4786 9
      [sibling (gradedHeap o.compression d) i 8] := tagged o d i 0 code9 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b10 : Advance o (gradedHeap o.compression d) i 4786 9 4837 10
      [sibling (gradedHeap o.compression d) i 9] := tagged o d i 1 code10 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b11 : Advance o (gradedHeap o.compression d) i 4837 10 4888 11
      [sibling (gradedHeap o.compression d) i 10] := tagged o d i 2 code11 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b12 : Advance o (gradedHeap o.compression d) i 4888 11 4945 12
      [sibling (gradedHeap o.compression d) i 11] := tagged o d i 3 code12 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b13 : Advance o (gradedHeap o.compression d) i 4945 12 5002 13
      [sibling (gradedHeap o.compression d) i 12] := tagged o d i 4 code13 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b14 : Advance o (gradedHeap o.compression d) i 5002 13 5059 14
      [sibling (gradedHeap o.compression d) i 13] := tagged o d i 5 code14 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have b15 : Advance o (gradedHeap o.compression d) i 5059 14 5121 15
      [sibling (gradedHeap o.compression d) i 14] := tagged o d i 6 code15 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have jmp : Advance o (gradedHeap o.compression d) i 5121 15 5183 15 [] := by
    intro s A Q fs g
    let v := execInstrBr s (.JAL .x0 (BitVec.ofNat 21 (4 * (5183 - 5121))))
    have hr : Reach o s v [] :=
      one_step (o := o) g.pc i5119_skip (fun h => by cases h)
        (by simp [ordinaryStep, memoryArgumentsValid, memAccess])
    have hpc : At 5183 v := by
      have gpc := g.pc
      unfold At C19B.At at gpc ⊢
      change (s.pc + signExtend21 (BitVec.ofNat 21 (4 * (5183 - 5121)))).toNat = 4096 + 4 * 5183
      have hse : signExtend21 (BitVec.ofNat 21 (4 * (5183 - 5121))) = bv 248 := by decide
      rw [hse, BitVec.toNat_add, gpc, bv_toNat (by omega), two64]
    refine ⟨v, [], hr, ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩,
      ⟨hpc, g.x19, g.x26, g.x15, g.x22, g.x23, g.x5, g.x11, g.x13, g.pad,
        by simpa [widths] using g.decode.move (t := v) (fun _ _ _ _ => rfl),
        g.value⟩⟩
  intro s A Q fs g
  have h := (b1.trans (b2.trans (b3.trans (b4.trans (b5.trans (b6.trans (b7.trans (b8.trans (b9.trans (b10.trans (b11.trans (b12.trans (b13.trans (b14.trans (b15.trans jmp))))))))))))))) g
  have hr15 : List.range 15 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] := by decide
  rw [pathFields, hr15]
  simpa using h

end C20Q
