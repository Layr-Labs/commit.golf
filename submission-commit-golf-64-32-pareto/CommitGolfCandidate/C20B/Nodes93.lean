import CommitGolfCandidate.C20B.HeapTop
import CommitGolfCandidate.P93.Semantics93

/-! P93 stored-heap facts used by the value proofs (records and writer). -/

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem nodes93_eq (t : Sparse) (c : Compression) {n : Nat} (h : n < 524288) :
    GradedParent.P93.nodes93 t c n = nodes t c n := by
  unfold GradedParent.P93.nodes93 nodes; rw [if_pos h, if_pos h]

theorem Stored.heap93 {d : TD} {s : MachineState} (h : Stored d s) (c : Compression)
    (n : Nat) (small : n < 262144) :
    readBuffer s (4311744512+32*n) 32 = GradedParent.P93.nodes93 (sparse d) c n := by
  rw [nodes93_eq _ _ (by omega)]; exact h.heap c n small

theorem Stored.heapAt93 {d : TD} {s : MachineState} (h : Stored d s) (c : Compression)
    (n : Nat) (small : n < 524288) :
    readBuffer s (4311744512+nodeOff n) 32 = GradedParent.P93.nodes93 (sparse d) c n := by
  rw [nodes93_eq _ _ small]; exact h.heapAt c n small

/-- Narrow-stored P93 nodes (heights 6 … 17 that are not hardened): 238 bits under `swapW23`. -/
theorem soft93 (c : Compression) (T : DigestTape) {j : Nat} (lo : 128 ≤ j) (hi : j < 524288)
    (nh : ¬(256 ≤ j ∧ j < 65536)) :
    (GradedParent.C2.T.swapW23 (GradedParent.P93.gradedHeap93 c T j)).toNat < 2^238 := by
  have size : LENGTH = 16777216 := rfl
  rw [GradedParent.P93.gradedHeap93, dif_pos ⟨by omega, by omega⟩, if_neg nh,
    if_pos (by omega : j < LENGTH / 2), if_pos hi]
  unfold GradedParent.C2.T.Rows.narrowStore
  rw [GradedParent.C2.T.swapW23_involutive]
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    show (0 : BitVec 18).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or]
  exact Nat.mod_lt _ (by norm_num)

/-- Hardened P93 nodes keep `b93 (hardIndex j)` bits under `swapW23`. -/
theorem hard93 (c : Compression) (T : DigestTape) {j : Nat} (lo : 256 ≤ j) (hi : j < 65536) :
    (GradedParent.C2.T.swapW23 (GradedParent.P93.gradedHeap93 c T j)).toNat <
      2^(GradedParent.P93.b93 (hardIndex j)) := by
  have size : LENGTH = 16777216 := rfl
  rw [GradedParent.P93.gradedHeap93, dif_pos ⟨by omega, by omega⟩, if_pos ⟨lo, hi⟩]
  unfold GradedParent.P93.hardParent93 GradedParent.P93.hardStore93
  rw [GradedParent.C2.T.swapW23_involutive, BitVec.toNat_ofNat]
  refine lt_of_le_of_lt (Nat.mod_le _ _) ?_
  unfold GradedParent.C2.T.low
  exact Nat.mod_lt _ (by positivity)

end C20B
