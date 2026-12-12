import CommitGolfCandidate.F64BLow
import CommitGolfCandidate.F64Cells
import CommitGolfCandidate.C3PTranscript

namespace CommitGolfCandidate.F64.BBottom
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (memoryView_congr)
open CommitGolfCandidate (read_buffer_memory_congr read_buffer_slice initial_input_byte inputByte aligned_byte)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

/-! ### Helper lemmas for replies, buffers, and low tree nodes -/

theorem readBuffer_eq_of_memView {s t : MachineState} {a n : Nat} (fit : a + n ≤ 2 ^ 64)
    (hw : ∀ k < n, memoryView t ((a + k) / 8) = memoryView s ((a + k) / 8)) :
    readBuffer t a n = readBuffer s a n := by
  unfold readBuffer
  congr 1
  apply Finset.sum_congr rfl; intro k hk
  have hkn : k < n := Finset.mem_range.mp hk
  have hb (u : MachineState) : u.getByte (BitVec.ofNat 64 (a + k)) = extractByte (memoryView u ((a + k) / 8)) ((a + k) % 8) := by
    have decomp : a + k = 8 * ((a + k) / 8) + (a + k) % 8 := by omega
    conv_lhs => rw [decomp]
    simpa only [memoryView, wordAddress, Nat.div_eq_of_lt (show (a + k) % 8 < 8 by omega), Nat.mul_zero, Nat.add_zero,
      Nat.mod_eq_of_lt (show (a + k) % 8 < 8 by omega)] using aligned_byte u ((a + k) / 8) ((a + k) % 8) (by omega)
  rw [hb t, hb s, hw k hkn]

theorem reply_readBuffer_of_window (s : MachineState) (W0 : Nat) (r : Block)
    (hw : (window (memoryView s) W0 : Words 25) = replyWords r) :
    readBuffer s (8 * W0) 200 = r := by
  exact (read_permutation_window s W0).trans
    ((congrArg packBuffer hw).trans (TwoPermutationPrototype.PackedOpening.pack_reply_block r))

theorem node_shift (f : Nat → BitVec 256 → BitVec 256 → BitVec 256)
    (g : Nat → BitVec 256) :
    ∀ h K j, node f (fun i => g (2 ^ h * K + i)) h j = node f g h (K + j) := by
  intro h
  induction h with
  | zero => intro K j; simp [node]
  | succ h ih =>
    intro K j
    simp only [node]
    have hpow : ∀ i, 2 ^ (h + 1) * K + i = 2 ^ h * (2 * K) + i := fun i => by rw [Nat.pow_succ]; ring
    simp only [hpow]
    rw [ih (2 * K) (2 * j), ih (2 * K) (2 * j + 1),
        show 2 * K + 2 * j = 2 * (K + j) by omega,
        show 2 * K + (2 * j + 1) = 2 * (K + j) + 1 by omega]

theorem node_heap_B (H : Compression) (leaves : DigestTape) :
    ∀ h (hb : h ≤ 6) j (hj : j < 2 ^ (24 - h)),
      node (parent .B H) (fun i => if hi : i < LENGTH then leaves ⟨i, hi⟩ else 0) h j =
        Hybrid.heap H leaves (2 ^ (24 - h) + j) := by
  intro h
  induction h with
  | zero =>
    intro _ j hj
    have hj' : j < LENGTH := hj
    simp only [node, dif_pos hj']
    exact (Hybrid.heap_leaf H leaves ⟨j, hj'⟩).symm
  | succ h ih =>
    intro hb j hj
    have lowerHeight : h ≤ 5 := by omega
    have pow : 2 ^ (24 - h) = 2 * 2 ^ (24 - (h + 1)) := by interval_cases h <;> decide
    have npos : 0 < 2 ^ (24 - (h + 1)) + j := by positivity
    have nh : 2 ^ (24 - (h + 1)) + j < LENGTH := by
      change _ < 16777216; interval_cases h <;> norm_num at * <;> omega
    rw [node, Hybrid.heap_parent H leaves _ ⟨npos, nh⟩,
        ih (by omega) (2 * j) (by omega), ih (by omega) (2 * j + 1) (by omega),
        lowProjection H (h + 1) j (by omega) hb hj, pow,
        show 2 * (2 ^ (24 - (h + 1)) + j) = 2 * 2 ^ (24 - (h + 1)) + 2 * j by ring,
        show 2 * 2 ^ (24 - (h + 1)) + 2 * j + 1 = 2 * 2 ^ (24 - (h + 1)) + (2 * j + 1) by omega]

private theorem tileOfLeaf (w : List (List PairWord)) (gw : GoodDraws w) (j : Nat) (hj : j < 2^24) :
    j/8192 < w.length := by rw [gw.1]; omega

private theorem slotOfLeaf (w : List (List PairWord)) (gw : GoodDraws w) (j : Nat) (hj : j < 2^24) :
    (j/2)%4096 < (w[j/8192]'(tileOfLeaf w gw j hj)).length := by
  rw [gw.2 _ (List.getElem_mem (tileOfLeaf w gw j hj))]
  exact Nat.mod_lt _ (by decide)

theorem paired_salt_at_4096 (w : List (List PairWord)) (gw : GoodDraws w)
    (j : Nat) (hj : j < 2 ^ 24) :
    pairedSaltTape w.flatten ⟨j, hj⟩ =
      pairSalt ((w[j/8192]'(tileOfLeaf w gw j hj))[(j/2)%4096]'(slotOfLeaf w gw j hj)) (j.testBit 0) := by
  have hm := tileOfLeaf w gw j hj
  have hp := slotOfLeaf w gw j hj
  have tile : w[j/8192]? = some (w[j/8192]'hm) := List.getElem?_eq_getElem hm
  have slot : (w[j/8192]'hm)[(j/2)%4096]? = some ((w[j/8192]'hm)[(j/2)%4096]'hp) :=
    List.getElem?_eq_getElem hp
  have e := flatten_get 4096 w (j/8192) ((j/2)%4096) gw.2 (Nat.mod_lt _ (by decide))
  rw [show 4096 * (j/8192) + (j/2)%4096 = j/2 by omega, tile, Option.getD_some, slot] at e
  simp only [pairedSaltTape, e, Option.getD_some]

end CommitGolfCandidate.F64.BBottom
