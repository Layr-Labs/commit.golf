import CommitGolfCandidate.C20B.Stage

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-! Stored heap nodes of an honest trapdoor already fit their field width:
soft nodes below height nine are padded to 238 bits and hardened nodes keep
only `b h` low bits. -/

theorem heap_soft (c : Compression) (t : DigestTape) {j : Nat} (lo : 65536 ≤ j) (hi : j < 524288) :
    (gradedHeap c t j).toNat < 2^238 := by
  have size : LENGTH = 16777216 := rfl
  rw [gradedHeap, dif_pos ⟨by omega, by omega⟩, if_neg (by omega)]
  unfold GradedTwoPermutation.Hybrid.normalize
  rw [if_pos (by omega), if_pos hi]
  simp only [GradedTwoPermutation.Hybrid.pad238, BitVec.toNat_append]
  simp
  exact BitVec.isLt _

theorem heap_hard (c : Compression) (t : DigestTape) {j : Nat} (lo : 256 ≤ j) (hi : j < 65536) :
    (gradedHeap c t j).toNat < 2^(GradedParent.C2.T.b (hardIndex j)) := by
  have size : LENGTH = 16777216 := rfl
  rw [gradedHeap, dif_pos ⟨by omega, by omega⟩, if_pos ⟨lo, hi⟩]
  unfold hardParent GradedParent.C2.T.Rows.hardStore
  rw [BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by positivity))

/-- The sibling node at heights six to fifteen of an honest trapdoor fits its field. -/
theorem upper_top {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) {h : Nat} (ge : 6 ≤ h) (le : h ≤ 15) :
    (nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^h) ^^^ 1)).toNat < 2^(levelWidth h) := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < LENGTH := i.isLt
  generalize hn : (LENGTH+i.val)/2^h = n
  have half : (n ^^^ 1) / 2 = n / 2 := by
    have := Nat.shiftRight_xor_distrib (a := n) (b := 1) (i := 1)
    simpa [Nat.shiftRight_eq_div_pow] using this
  have lo : 2^(24-h) ≤ n := by
    rw [← hn, Nat.le_div_iff_mul_le (by positivity), ← Nat.pow_add, show 24-h+h = 24 by omega]; omega
  have hi : n < 2^(25-h) := by
    rw [← hn, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show 25-h+h = 25 by omega]; omega
  have pos : 0 < n ^^^ 1 := by
    have : 2 ≤ 2^(24-h) := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^(24-h) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have small : n ^^^ 1 < 524288 := by
    have : 2^(25-h) ≤ 524288 := by
      calc 2^(25-h) ≤ 2^19 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 524288 := by norm_num
    omega
  rw [read_node ok.2 _ pos]
  generalize tape o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) m salts = T
  generalize n ^^^ 1 = j at pos small half
  by_cases soft : h ≤ 8
  · have : 65536 ≤ j := by
      have : 2^16 ≤ 2^(24-h) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have w : levelWidth h = 238 := by
      unfold levelWidth; split_ifs <;> omega
    rw [w]; exact heap_soft _ _ this small
  · have lj : 256 ≤ j := by
      have : 2^9 ≤ 2^(24-h) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hj : j < 65536 := by
      have : 2^(25-h) ≤ 2^16 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have bh : GradedParent.C2.T.b (hardIndex j) =
        if j < 8192 then 231 else if j < 16384 then 232 else if j < 32768 then 233 else 235 := by
      unfold hardIndex
      split_ifs <;> first | rfl | omega
    refine lt_of_lt_of_le (heap_hard _ _ lj hj) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [bh]
    have lw : levelWidth h = if h = 9 then 235 else if h = 10 then 233 else if h = 11 then 232 else 231 := by
      unfold levelWidth; split_ifs <;> first | rfl | omega
    rw [lw]
    interval_cases h <;> norm_num at lo hi <;> split_ifs <;> omega

/-- A frontier (cap) node of an honest trapdoor fits its cap width. -/
theorem cap_top {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) {n : Nat} (pos : 0 < n) (lt : n < 512) :
    (nodes (sparse r.2) o.compression n).toNat < 2^(capWidth n) := by
  have size : LENGTH = 16777216 := rfl
  rw [read_node ok.2 _ pos]
  generalize tape o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) m salts = T
  by_cases soft : n < 256
  · rw [capWidth, ite_eq_right (by omega : ¬256 ≤ n)]
    rw [gradedHeap, dif_pos ⟨pos, by omega⟩, if_neg (by omega)]
    unfold GradedTwoPermutation.Hybrid.normalize
    rw [if_pos (by omega), if_pos (by omega)]
    simp only [GradedTwoPermutation.Hybrid.pad238, BitVec.toNat_append]
    simp
    exact BitVec.isLt _
  · rw [capWidth, ite_eq_left (by omega : 256 ≤ n)]
    have bh : GradedParent.C2.T.b (hardIndex n) = 231 := by
      unfold hardIndex
      split_ifs <;> first | rfl | omega
    rw [← bh]
    exact heap_hard _ _ (by omega) (by omega)

end C20B
