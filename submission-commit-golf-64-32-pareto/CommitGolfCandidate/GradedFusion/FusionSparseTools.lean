import CommitGolfCandidate.F64BRebuilt
import CommitGolfCandidate.F64BReadSet
import CommitGolfCandidate.F64BLow
import CommitGolfCandidate.InputMemory

namespace CommitGolfCandidate.F64.GradedSparse
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.Sampling
set_option maxHeartbeats 1200000
attribute [local irreducible] readBuffer

theorem keptUpper {ps pre post} {par : Nat → BitVec 256 → BitVec 256 → BitVec 256}
    {g} (b : Rebuilt g par ps pre post) (a : Nat) (small : a < tdBase+32*2^19) :
    post.getByte (BitVec.ofNat 64 a) = pre.getByte (BitVec.ofNat 64 a) := by
  apply b.frame a (by unfold tdBase at small;omega)
  intro h j sel
  obtain ⟨lo,hi,_⟩:=sel
  left
  interval_cases h <;> norm_num [tdBase,LENGTH,LOG_LENGTH] at small ⊢ <;> omega

theorem windowFrame {a width : Nat} {s t : MachineState}
    (same : ∀ k<width, t.getByte (BitVec.ofNat 64 (a+k)) = s.getByte (BitVec.ofNat 64 (a+k))) :
    readBuffer t a width = readBuffer s a width := by
  unfold readBuffer
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [same i (Finset.mem_range.mp hi)]

end CommitGolfCandidate.F64.GradedSparse
