import CommitGolfCandidate.C20B.Stage

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-! Stored heap nodes of an honest trapdoor already fit their field width under `swapW23`:
stored soft nodes at heights six through eight are padded to 238 bits and hardened nodes keep
only `b h` low bits of `swapW23`. -/

theorem heap_soft (c : Compression) (t : DigestTape) {j : Nat} (lo : 65536 ≤ j) (hi : j < 524288) :
    (GradedParent.C2.T.swapW23 (gradedHeap c t j)).toNat < 2^238 := by
  have size : LENGTH = 16777216 := rfl
  rw [gradedHeap, dif_pos ⟨by omega, by omega⟩, if_neg (by omega),
    if_pos (by omega : j < LENGTH), if_pos (by omega : j < 8388608)]
  unfold GradedParent.C2.T.Rows.narrowStore
  rw [GradedParent.C2.T.swapW23_involutive]
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    show (0 : BitVec 18).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or]
  exact Nat.mod_lt _ (by norm_num)

theorem heap_hard (c : Compression) (t : DigestTape) {j : Nat} (lo : 256 ≤ j) (hi : j < 65536) :
    (GradedParent.C2.T.swapW23 (gradedHeap c t j)).toNat < 2^(GradedParent.C2.T.b (hardIndex j)) := by
  have size : LENGTH = 16777216 := rfl
  rw [gradedHeap, dif_pos ⟨by omega, by omega⟩, if_pos ⟨lo, hi⟩]
  unfold hardParent
  rw [GradedParent.C2.T.Rows.hardStore_swap_toNat, GradedParent.C2.T.low]
  exact Nat.mod_lt _ (by positivity)

/-- The sibling node at heights six and seven of an honest trapdoor fits its field
(these siblings are never tagged by the commitment). -/
theorem upper_top {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {h : Nat} (ge : 6 ≤ h) (le : h ≤ 7) :
    (GradedParent.C2.T.swapW23 (nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^h) ^^^ 1))).toNat < 2^(levelWidth h) := by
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
  have big : 131072 ≤ n := by
    have : 2^17 ≤ 2^(24-h) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have small : n ^^^ 1 < 524288 := by
    have : 2^(25-h) ≤ 524288 := by
      calc 2^(25-h) ≤ 2^19 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 524288 := by norm_num
    omega
  have pos : 0 < n ^^^ 1 := by omega
  rw [read_node ok.2 _ pos (by unfold TagClass; omega)]
  generalize tape o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) m salts = T
  have w : levelWidth h = 238 := by
    unfold levelWidth; split_ifs <;> omega
  rw [w]; exact heap_soft _ _ (by omega) small

/-- A soft frontier (cap) node of an honest trapdoor fits its cap width. -/
theorem cap_top {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) {n : Nat} (pos : 0 < n) (lt : n < 256) :
    (GradedParent.C2.T.swapW23 (nodes (sparse r.2) o.compression n)).toNat < 2^(capWidth n) := by
  have size : LENGTH = 16777216 := rfl
  rw [read_node ok.2 _ pos (by unfold TagClass; omega)]
  generalize tape o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) m salts = T
  rw [capWidth, ite_eq_right (by omega : ¬256 ≤ n)]
  rw [gradedHeap, dif_pos ⟨pos, by omega⟩, if_neg (by omega),
    if_pos (by omega : n < LENGTH), if_pos (by omega : n < 8388608)]
  unfold GradedParent.C2.T.Rows.narrowStore
  rw [GradedParent.C2.T.swapW23_involutive]
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    show (0 : BitVec 18).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or]
  exact Nat.mod_lt _ (by norm_num)

end C20B
