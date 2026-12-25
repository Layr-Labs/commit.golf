import CommitGolfCandidate.C20B.Memory
import CommitGolfCandidate.C19B.OpenRow
import CommitGolfCandidate.GradedReference.ProjectedCompression
import CommitGolfCandidate.GradedReference.TwoPermutationHybridPaths

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.ShortTree
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem last_half (y : Nat) (al : y%8 = 0) (hi : y ≤ 8192) :
    alignToDword (bv (y+30)) = bv (y+24) ∧ byteOffset (bv (y+30))/2 = 3 := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [align_toNat, bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : y+30 < 2^64), Nat.mod_eq_of_lt (by omega : y+24 < 2^64)]
    omega
  · rw [byteOffset_mod, bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : y+30 < 2^64)]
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
    (((replaceHalfword w 3 0 ++ x) ++ y) ++ z) = padLow (((w ++ x) ++ y) ++ z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [padLow,low240,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',Nat.zero_add]
  by_cases lo : j < 192
  · have lt : j < 240 := by omega
    simp [lt]
    simp [show j-64-64 < 64 by omega]
  · have lt : j-64-64-64 < 64 := by omega
    have iff' : j-64-64-64 < 48 ↔ j < 240 := by omega
    simp [show ¬ j < 64 by omega,show ¬ j-64 < 64 by omega,show ¬ j-64-64 < 64 by omega]
    exact (trim_word w _ lt).trans (by simp only [iff'])

/-- The SH at offset 30 retains all 240 low bits of the reply. -/
theorem trim_read (s : MachineState) (y : Nat) (al : y%8=0) (hi : y ≤ 8192) :
    readBuffer (s.setHalfword (bv (y+30)) 0) y 32 = padLow (readBuffer s y 32) := by
  obtain ⟨a,b⟩ := last_half y al hi
  have ne (x : Nat) (lt : x < 24) : bv (y+x) ≠ bv (y+24) := by
    intro e
    have he := congrArg BitVec.toNat e
    rw [bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at he
    omega
  have ne0 : bv y ≠ bv (y+24) := ne 0 (by decide)
  rw [read_digest_words _ _ al,read_digest_words s _ al]
  simp only [MachineState.setHalfword, a, b, MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_ne ne0, MachineState.getMem_setMem_ne (ne 8 (by decide)),
    MachineState.getMem_setMem_ne (ne 16 (by decide))]
  exact pad_concat _ _ _ _

/-! MB-1: the 238-bit trim `ld x1,24(x12); slli x1,x1,18; srli x1,x1,18; sd x1,24(x12)` keeps
the low 46 bits of the top word, hence the low 238 bits of the row. -/

theorem trim238_word (w : Word) (j : Nat) (hj : j < 64) :
    ((w <<< (18:Nat)) >>> (18:Nat)).getLsbD j = (decide (j < 46) && w.getLsbD j) := by
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : j < 46
  · have e : 18 + j - 18 = j := by omega
    simp [h, e, show 18 + j < 64 by omega]
  · simp [h, show ¬ (18 + j < 64) by omega]

theorem pad238_concat (w x y z : Word) :
    ((((w <<< (18:Nat)) >>> (18:Nat)) ++ x) ++ y) ++ z =
      GradedTwoPermutation.Hybrid.pad238 (((w ++ x) ++ y) ++ z) := by
  have key := trim238_word w
  generalize ((w <<< (18:Nat)) >>> (18:Nat)) = m at key ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [GradedTwoPermutation.Hybrid.pad238,low238,BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb',Nat.zero_add]
  by_cases lo : j < 192
  · have lt : j < 238 := by omega
    simp [lt]
    simp [show j-64-64 < 64 by omega]
  · have lt : j-64-64-64 < 64 := by omega
    have iff' : j-64-64-64 < 46 ↔ j < 238 := by omega
    simp [show ¬ j < 64 by omega,show ¬ j-64 < 64 by omega,show ¬ j-64-64 < 64 by omega]
    exact (key _ lt).trans (by simp only [iff'])

/-- The 238-bit trim retains the low 238 bits of the row. -/
theorem trim238_read (s : MachineState) (y : Nat) (al : y%8=0) :
    readBuffer (s.setMem (bv (y+24)) ((s.getMem (bv (y+24)) <<< (18:Nat)) >>> (18:Nat))) y 32 =
      GradedTwoPermutation.Hybrid.pad238 (readBuffer s y 32) := by
  have ne (x : Nat) (lt : x < 24) : bv (y+x) ≠ bv (y+24) := by
    intro e
    have he := congrArg BitVec.toNat e
    rw [bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at he
    omega
  have ne0 : bv y ≠ bv (y+24) := ne 0 (by decide)
  rw [read_digest_words _ _ al,read_digest_words s _ al]
  simp only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne ne0,
    MachineState.getMem_setMem_ne (ne 8 (by decide)),
    MachineState.getMem_setMem_ne (ne 16 (by decide))]
  exact pad238_concat _ _ _ _

theorem readBuffer_mem {s t : MachineState} (h : s.mem = t.mem) (x n : Nat) :
    readBuffer s x n = readBuffer t x n := by
  simp only [readBuffer, MachineState.getByte, MachineState.getMem, h]

end C20B
