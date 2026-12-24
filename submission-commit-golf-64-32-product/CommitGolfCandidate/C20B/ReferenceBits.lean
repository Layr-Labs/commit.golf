import CommitGolfCandidate.C20B.Carry
import CommitGolfCandidate.C20B.Memory
import CommitGolfCandidate.GradedReference.C8Spec

namespace C20B
open GradedParent CommitGolf CommitGolf.Riscv GradedParent.C8 RiscvZkvm.Rv64

set_option autoImplicit false

private def foldBits (bits : List Bool) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => if bits.getD i false then acc + 2^i else acc) 0

private theorem foldBits_spec (bits : List Bool) (n : Nat) :
    foldBits bits n < 2^n ∧ ∀ j < n, (foldBits bits n).testBit j = bits.getD j false := by
  induction n with
  | zero => simp [foldBits]
  | succ n ih =>
    have step : foldBits bits (n+1) =
        2^n * (bits.getD n false).toNat + foldBits bits n := by
      simp only [foldBits, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases bits.getD n false <;> simp [Nat.add_comm]
    rw [step]
    constructor
    · rw [pow_succ]
      have := ih.1
      cases bits.getD n false <;> simp <;> omega
    · intro j hj
      rw [Nat.testBit_two_pow_mul_add _ ih.1]
      split
      · exact ih.2 _ (by assumption)
      · have : j = n := by omega
        subst j
        cases bits.getD n false <;> simp

/-- The reference's eight additions yield precisely the given little-endian byte. -/
theorem byte_of_bits_eq {bits : List Bool} {byte : Byte}
    (h : ∀ i < 8, bits.getD i false = byte.getLsbD i) :
    byteOfBits bits = byte := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change (BitVec.ofNat 8 (foldBits bits 8)).getLsbD j = _
  rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, (foldBits_spec bits 8).2 j hj, h j hj]

/-- A carry word supplies the reference bytes, including the last
partial byte and the zeros above the end of the bit string. -/
theorem carry_byte {word : Word} {bits : List Bool} (h : WordBits word bits)
    (j : Nat) (bound : j < 8) :
    word.extractLsb' (8*j) 8 = byteOfBits (bits.drop (8*j)) := by
  symm
  apply byte_of_bits_eq
  intro i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, BitVec.getLsbD_extractLsb',
    decide_eq_true hi, Bool.true_and, h _ (by omega)]
  rfl

/-- The final stored carry word supplies every byte the ABI can read
from that word, including the case of an empty carry. -/
theorem stored_carry_byte {s : MachineState} {base : Nat} {bits : List Bool} {word : Word}
    (al : base % 8 = 0) (h : WordBits word bits) (j : Nat) (bound : j < 8) :
    (s.setMem (BitVec.ofNat 64 base) word).getByte (BitVec.ofNat 64 (base+j)) =
      byteOfBits (bits.drop (8*j)) := by
  rw [byte_aligned _ _ _ al, Nat.div_eq_of_lt bound, Nat.mod_eq_of_lt bound,
    Nat.mul_zero, Nat.add_zero, wordAt, MachineState.getMem_setMem_eq]
  exact carry_byte h j bound

/-- The residual portion of each split field comes from the low bits
of its third word (`W2`, starting at bit 128) under the `drop22_23` (`swapW23`) layout. -/
theorem reference_remainder (digest : Digest) (r : Nat) (hr : r < 64) :
    restPart (192+r) digest =
      (List.range r).map (digest.extractLsb' 128 64).getLsbD := by
  simp only [restPart, fieldBits, encodeVal, show 192 ≤ 192+r ∧ 192+r < 256 by omega,
    and_self, ↓reduceIte, show (192+r)/64=3 by omega, Nat.reduceMul]
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    have hj : j < r := by simpa using h₂
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range,
      BitVec.getLsbD_extractLsb', decide_eq_true (by omega : j < 64), Bool.true_and]
    rw [GradedParent.C2.T.swapW23_getLsbD _ (192 + j) (by omega)]
    simp [show ¬(192 + j < 128) by omega, show ¬(192 + j < 192) by omega,
      show 192 + j - 64 = 128 + j by omega]

end C20B
