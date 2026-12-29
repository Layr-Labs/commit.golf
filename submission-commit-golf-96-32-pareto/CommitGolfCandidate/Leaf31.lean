import CommitGolfCandidate.TruncMask
import CommitGolfCandidate.ChainedQueryGraph
namespace CommitGolfCandidate.Leaf31
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Trunc Chained
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] readBuffer

private theorem last_mask (x : BitVec 256) :
    replaceByte (x.extractLsb' 192 64) 7 0 = (pad31 x).extractLsb' 192 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hb
  simp only [replaceByte, pad31, prefix31, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
  interval_cases bit <;> simp

private theorem low_words (x : BitVec 256) (w : Nat) (hw : w < 3) :
    x.extractLsb' (64*w) 64 = (pad31 x).extractLsb' (64*w) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hb
  have inside : 64*w+bit < 248 := by omega
  change (x.extractLsb' (64*w) 64).getLsbD bit =
    (((0 : BitVec 8) ++ prefix31 x).extractLsb' (64*w) 64).getLsbD bit
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append (x := (0 : BitVec 8)) (y := prefix31 x) (i := 64*w+bit),
    if_pos inside]
  simp [prefix31, BitVec.getLsbD_extractLsb', inside]

/-- The result memory is exactly what the padded oracle response would
have written, including every unaligned memory lookup outside that reply. -/
theorem masked_reply_memory (state : MachineState) (base : Nat) (answer : BitVec 256)
    (aligned : base % 8 = 0) (bound : base + 32 ≤ 2^64) :
    ((writeBits state (BitVec.ofNat 64 base) answer).setByte
      (BitVec.ofNat 64 (base+31)) 0).mem =
    (writeBits state (BitVec.ofNat 64 base) (pad31 answer)).mem := by
  have off : byteOffset (BitVec.ofNat 64 (base+31)) = 7 := by
    rw [byte_offset, BitVec.toNat_ofNat]; omega
  have addr : alignToDword (BitVec.ofNat 64 (base+31)) = BitVec.ofNat 64 (base+24) :=
    word_address base 31 aligned
  funext q
  change (((writeBits state (BitVec.ofNat 64 base) answer).setByte _ 0).getMem q) = _
  by_cases last : q = BitVec.ofNat 64 (base+24)
  · subst q
    rw [MachineState.setByte, addr, off, MachineState.getMem_setMem_eq]
    change replaceByte _ 7 _ = (writeBits state _ _).getMem (BitVec.ofNat 64 (base+8*3))
    rw [output_word state base 3 _ aligned (by decide), output_word state base 3 _ aligned (by decide)]
    exact last_mask answer
  · rw [MachineState.setByte, addr, MachineState.getMem_setMem_ne last]
    by_cases someWord : ∃ k < 4, q = BitVec.ofNat 64 (base+8*k)
    · obtain ⟨k, hk, rfl⟩ := someWord
      change _ = (writeBits state _ _).getMem _
      rw [output_word state base k _ aligned hk, output_word state base k _ aligned hk]
      apply low_words
      by_contra! large
      have eq : k=3 := by omega
      exact last (by rw [eq])
    · have away : ∀ i < 32, q ≠ alignToDword (BitVec.ofNat 64 base + BitVec.ofNat 64 i) := by
        intro i hi eq; apply someWord
        exact ⟨i/8, by omega, eq.trans (by rw [← BitVec.ofNat_add, word_address base i aligned])⟩
      exact (writeBits_memory_outside state _ q answer away).trans
        (writeBits_memory_outside state _ q (pad31 answer) away).symm


end CommitGolfCandidate.Leaf31
