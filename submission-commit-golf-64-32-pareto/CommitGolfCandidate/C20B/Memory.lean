import CommitGolfCandidate.GradedReference.WriteMemory

namespace C20B
open CommitGolf CommitGolf.Riscv GradedParent RiscvZkvm.Rv64

set_option autoImplicit false

/-- A doubleword at a natural byte address in the trusted memory model. -/
abbrev wordAt (state : MachineState) (address : Nat) : Word :=
  state.getMem (BitVec.ofNat 64 address)

theorem extract_byte (word : Word) (i : Nat) :
    extractByte word i = word.extractLsb' (8*i) 8 := by
  simpa only [extractByte, BitVec.truncate, Nat.mul_comm i 8] using
    (BitVec.setWidth_ushiftRight_eq_extractLsb (b := word) (w' := 8*i) (w'' := 8))

theorem extract_extract {n : Nat} (word : BitVec n) {start width offset length : Nat}
    (within : offset+length ≤ width) :
    (word.extractLsb' start width).extractLsb' offset length =
      word.extractLsb' (start+offset) length := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hi,
    decide_eq_true (by omega : offset+i < width), Bool.true_and, Nat.add_assoc]

theorem byte_aligned (state : MachineState) (base j : Nat) (al : base % 8 = 0) :
    state.getByte (BitVec.ofNat 64 (base+j)) =
      (wordAt state (base+8*(j/8))).extractLsb' (8*(j%8)) 8 := by
  have address : base+j = 8*(base/8+j/8)+j%8 := by omega
  rw [address, aligned_byte _ _ _ (by omega), extract_byte]
  simp only [Nat.div_eq_of_lt (Nat.mod_lt j (by decide : 0 < 8)), Nat.mul_zero, Nat.add_zero, Nat.mod_mod]
  rw [show 8*(base/8+j/8)=base+8*(j/8) by omega]

theorem word_eq_of_bytes {x y : Word}
    (h : ∀ i < 8, x.extractLsb' (8*i) 8 = y.extractLsb' (8*i) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have eq := congrArg (fun b : Byte => b.getLsbD (j%8)) (h (j/8) (by omega))
  simpa only [BitVec.getLsbD_extractLsb', decide_eq_true (by omega : j%8 < 8),
    Bool.true_and, show 8*(j/8)+j%8=j by omega] using eq

/-- Every aligned word is recovered from the actual serialized read. -/
theorem read_buffer_word (state : MachineState) (base count k : Nat)
    (al : base % 8 = 0) (inside : 8*k+8 ≤ count) :
    (readBuffer state base count).extractLsb' (64*k) 64 = wordAt state (base+8*k) := by
  apply word_eq_of_bytes
  intro j hj
  rw [extract_extract _ (by omega : 8*j+8 ≤ 64)]
  have byte := read_buffer_byte state base count (8*k+j) (by omega)
  rw [show 64*k+8*j=8*(8*k+j) by omega, byte, byte_aligned _ _ _ al]
  rw [show (8*k+j)/8=k by omega, show (8*k+j)%8=j by omega]

/-- A serialized read is determined by its consecutive aligned words. -/
theorem read_buffer_of_words (state : MachineState) (base count : Nat) (al : base%8 = 0)
    {value : BitVec (8*count)}
    (words : ∀ i, 8*i < count → wordAt state (base+8*i) = value.extractLsb' (64*i) 64) :
    readBuffer state base count = value := by
  have h := read_serialized_slice state value base 0 count (fun j hj => by
    rw [byte_aligned _ _ _ al, words _ (by omega), extract_extract _ (by omega : 8*(j%8)+8 ≤ 64)]
    congr 1
    omega)
  simpa using h

/-- A byte-serialized oracle write provides the promised full aligned word. -/
theorem write_bits_word {n : Nat} (state : MachineState) (base k : Nat) (value : BitVec n)
    (al : base%8 = 0) (inside : 8*k+8 ≤ (n+7)/8) (bound : (n+7)/8 ≤ 2^64) :
    wordAt (writeBits state (BitVec.ofNat 64 base) value) (base+8*k) =
      value.extractLsb' (64*k) 64 := by
  apply word_eq_of_bytes
  intro j hj
  rw [extract_extract _ (by omega : 8*j+8 ≤ 64)]
  have b := write_bits_byte state (BitVec.ofNat 64 base) value (8*k+j) (by omega) bound
  rw [← BitVec.ofNat_add, byte_aligned _ _ _ al] at b
  simpa only [show (8*k+j)/8=k by omega, show (8*k+j)%8=j by omega,
    show 8*(8*k+j)=64*k+8*j by omega] using b

end C20B
