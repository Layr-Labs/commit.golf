import CommitGolfCandidate.C20B.Memory
import CommitGolfCandidate.C19B.OpenRow
import CommitGolfCandidate.GradedReference.C7Tag.Formats

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C2.T
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem last_half (y : Nat) (al : y%8 = 0) (hi : y ≤ 8192) :
    alignToDword (bv (y+22)) = bv (y+16) ∧ byteOffset (bv (y+22))/2 = 3 := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [align_toNat, bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : y+22 < 2^64), Nat.mod_eq_of_lt (by omega : y+16 < 2^64)]
    omega
  · rw [byteOffset_mod, bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : y+22 < 2^64)]
    omega

theorem trim_word (w : Word) (j : Nat) (hj : j < 64) :
    (replaceHalfword w 3 0).getLsbD j = (decide (j < 48) && w.getLsbD j) := by
  have mask : ~~~(0xFFFF#64 <<< (3*16 : Nat)) = 0xFFFFFFFFFFFF#64 := by decide
  have bits : (0xFFFFFFFFFFFF#64).getLsbD j = decide (j < 48) := by
    change ((BitVec.ofNat 64 (2^48-1)).getLsbD j) = _
    rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, Nat.testBit_two_pow_sub_one]
  simp only [replaceHalfword, mask, BitVec.getLsbD_or, BitVec.getLsbD_and, bits]
  simp [Bool.and_comm]

theorem pad_concat (w x y z : Word) :
    (((w ++ replaceHalfword x 3 0) ++ y) ++ z) = wideStore (((w ++ x) ++ y) ++ z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [wideStore, swapW23_getLsbD _ j hj]
  simp only [drop240, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases h1 : j < 128
  · simp only [h1, show j < 240 by omega, ↓reduceIte, decide_true, Bool.true_and]
    rw [swapW23_getLsbD _ j hj]
    simp only [h1, ↓reduceIte]
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
    by_cases h0 : j < 64
    · simp only [h0, ↓reduceIte]
    · simp only [h0, show j - 64 < 64 by omega, ↓reduceIte]
  · by_cases h2 : j < 192
    · simp only [h1, h2, ↓reduceIte]
      have lt : j - 64 - 64 < 64 := by omega
      simp only [show ¬(j < 64) by omega, show ¬(j - 64 < 64) by omega, lt, ↓reduceIte]
      rw [trim_word x _ lt]
      by_cases h3 : j + 64 < 240
      · simp only [h3, ↓reduceIte, decide_true, Bool.true_and]
        rw [swapW23_getLsbD _ (j + 64) (by omega)]
        simp only [show ¬(j + 64 < 128) by omega, show ¬(j + 64 < 192) by omega,
          show j + 64 - 64 = j by omega, ↓reduceIte]
        rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
        simp only [show ¬(j < 64) by omega, show ¬(j - 64 < 64) by omega, lt,
          show j - 64 - 64 < 48 by omega, ↓reduceIte, decide_true, Bool.true_and]
      · simp [h3, show ¬(j - 64 - 64 < 48) by omega]
    · simp only [h1, h2, show j - 64 < 240 by omega, ↓reduceIte, decide_true, Bool.true_and]
      rw [swapW23_getLsbD _ (j - 64) (by omega)]
      simp only [show ¬(j - 64 < 128) by omega, show j - 64 < 192 by omega,
        show j - 64 + 64 = j by omega, ↓reduceIte]
      rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
      simp only [show ¬(j < 64) by omega, show ¬(j - 64 < 64) by omega,
        show ¬(j - 64 - 64 < 64) by omega, ↓reduceIte]

/-- The SH at offset 22 clears bytes `[22..24)` (`W2[48..64)`), giving `wideStore`. -/
theorem trim_read (s : MachineState) (y : Nat) (al : y%8=0) (hi : y ≤ 8192) :
    readBuffer (s.setHalfword (bv (y+22)) 0) y 32 = wideStore (readBuffer s y 32) := by
  obtain ⟨a,b⟩ := last_half y al hi
  have ne (x : Nat) (hx : x ≠ 16) (hx2 : x < 32) : bv (y+x) ≠ bv (y+16) := by
    intro e
    have he := congrArg BitVec.toNat e
    rw [bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at he
    omega
  have ne0 : bv y ≠ bv (y+16) := by simpa using ne 0 (by decide) (by decide)
  rw [read_digest_words _ _ al,read_digest_words s _ al]
  simp only [MachineState.setHalfword, a, b, MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_ne ne0, MachineState.getMem_setMem_ne (ne 8 (by decide) (by decide)),
    MachineState.getMem_setMem_ne (ne 24 (by decide) (by decide))]
  exact pad_concat _ _ _ _

end C20B
