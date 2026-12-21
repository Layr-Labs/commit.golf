import CommitGolfCandidate.WriteMemoryCore

/-! Byte-level effect of a 32-bit store, and the memory a pair's draw leaves: 43 drawn bytes
with the pair's tag stored at offsets 20 and 44 and a zero byte at offset 19. -/
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

theorem extract_replace (m : Word) (pos off : Nat) (v : BitVec 32) (hp : pos < 2) (ho : off < 8) :
    extractByte (replaceWord32 m pos v) off =
      if 4*pos ≤ off ∧ off < 4*pos+4 then v.extractLsb' (8*(off-4*pos)) 8 else extractByte m off := by
  interval_cases pos <;> interval_cases off <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [extractByte, replaceWord32]
    simp (config := {decide := true}) [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hb]
    try (interval_cases b <;> simp)

theorem tag_byte_offset (a : Word) : byteOffset a = a.toNat % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 3

theorem tag_split_address (a : Word) : alignToDword a + BitVec.ofNat 64 (byteOffset a) = a := by
  unfold alignToDword byteOffset
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have disjoint : (a &&& ~~~7#64) &&& (a &&& 7#64) = 0 := by
    ext i
    simp only [BitVec.getElem_and, BitVec.getElem_not]
    cases h : (7#64)[i] <;> simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ disjoint]
  ext i
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases h : (7#64)[i] <;> simp

theorem offset_nat (x : Nat) (hx : x < 2^64) : byteOffset (BitVec.ofNat 64 x) = x % 8 := by
  rw [tag_byte_offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

theorem align_nat (x : Nat) (hx : x < 2^64) :
    alignToDword (BitVec.ofNat 64 x) = BitVec.ofNat 64 (8*(x/8)) := by
  have parts := tag_split_address (BitVec.ofNat 64 x)
  rw [offset_nat x hx] at parts
  have joined : BitVec.ofNat 64 (8*(x/8)) + BitVec.ofNat 64 (x%8) = BitVec.ofNat 64 x := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have eq := congrArg (fun v : Word => v - BitVec.ofNat 64 (x%8)) (parts.trans joined.symm)
  simpa only [BitVec.add_sub_cancel] using eq

theorem sw_byte (s : MachineState) (A Q : Nat) (v : BitVec 32) (hA : A % 4 = 0) (hAb : A + 4 ≤ 2^64)
    (hQ : Q < 2^64) :
    (s.setWord32 (BitVec.ofNat 64 A) v).getByte (BitVec.ofNat 64 Q) =
      if A ≤ Q ∧ Q < A+4 then v.extractLsb' (8*(Q-A)) 8 else s.getByte (BitVec.ofNat 64 Q) := by
  unfold MachineState.getByte MachineState.setWord32
  simp only
  rw [align_nat A (by omega), align_nat Q hQ, offset_nat A (by omega), offset_nat Q hQ]
  by_cases same : A/8 = Q/8
  · rw [same, MachineState.getMem_setMem_eq, extract_replace _ _ _ _ (by omega) (by omega)]
    by_cases c : A ≤ Q ∧ Q < A+4
    · rw [if_pos (by omega), if_pos c]
      congr 2
      omega
    · rw [if_neg (by omega), if_neg c]
  · have ne : BitVec.ofNat 64 (8*(Q/8)) ≠ BitVec.ofNat 64 (8*(A/8)) := by
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      omega
    rw [MachineState.getMem_setMem_ne ne, if_neg (by omega)]

/-- The memory one pair's draw leaves at destination `a`: the draw, then the low word of `a`
stored at `a+20` and at `a+44`, then a zero byte at `a+19`. -/
def pairFill {bits : Nat} (s : MachineState) (a : Nat) (w : BitVec bits) : MachineState :=
  (((writeBits s (BitVec.ofNat 64 a) w).setWord32 (BitVec.ofNat 64 (a+20)) (BitVec.ofNat 32 a)).setWord32
    (BitVec.ofNat 64 (a+44)) (BitVec.ofNat 32 a)).setByte (BitVec.ofNat 64 (a+19)) 0

theorem pair_fill_byte {bits : Nat} (s : MachineState) (a q : Nat) (w : BitVec bits)
    (al : a % 8 = 0) (fit : a + 48 ≤ 2^64) (hq : q < 2^64) :
    (pairFill s a w).getByte (BitVec.ofNat 64 q) =
      if q = a+19 then 0
      else if a+44 ≤ q ∧ q < a+48 then (BitVec.ofNat 32 a).extractLsb' (8*(q-(a+44))) 8
      else if a+20 ≤ q ∧ q < a+24 then (BitVec.ofNat 32 a).extractLsb' (8*(q-(a+20))) 8
      else (writeBits s (BitVec.ofNat 64 a) w).getByte (BitVec.ofNat 64 q) := by
  unfold pairFill
  rw [set_byte_read]
  by_cases e : q = a+19
  · rw [if_pos (by rw [e]), if_pos e]
  · have ne : BitVec.ofNat 64 q ≠ BitVec.ofNat 64 (a+19) := by
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (by omega)] at this
      exact e this
    rw [if_neg ne, if_neg e]
    rw [sw_byte _ (a+44) q _ (by omega) (by omega) hq, sw_byte _ (a+20) q _ (by omega) (by omega) hq,
      show a+44+4 = a+48 by omega, show a+20+4 = a+24 by omega]

theorem pair_fill_drawn {bits : Nat} (s : MachineState) (a j : Nat) (w : BitVec bits)
    (al : a % 8 = 0) (fit : a + 48 ≤ 2^64) (inside : j < (bits+7)/8) (size : (bits+7)/8 ≤ 48)
    (notZero : j ≠ 19) (notTag : ¬ (20 ≤ j ∧ j < 24)) (notTag' : ¬ (44 ≤ j ∧ j < 48)) :
    (pairFill s a w).getByte (BitVec.ofNat 64 (a+j)) = w.extractLsb' (8*j) 8 := by
  have hj : j < 48 := by omega
  rw [pair_fill_byte s a (a+j) w al fit (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    BitVec.ofNat_add]
  exact write_bits_byte s _ w j inside (by omega)

theorem pair_fill_zero {bits : Nat} (s : MachineState) (a : Nat) (w : BitVec bits)
    (al : a % 8 = 0) (fit : a + 48 ≤ 2^64) :
    (pairFill s a w).getByte (BitVec.ofNat 64 (a+19)) = 0 := by
  rw [pair_fill_byte s a (a+19) w al fit (by omega), if_pos rfl]

theorem pair_fill_fresh {bits : Nat} (s : MachineState) (a j : Nat) (w : BitVec bits)
    (al : a % 8 = 0) (fit : a + 48 ≤ 2^64) (above : (bits+7)/8 ≤ j) (lo : 24 ≤ j) (hj : j < 44) :
    (pairFill s a w).getByte (BitVec.ofNat 64 (a+j)) = s.getByte (BitVec.ofNat 64 (a+j)) := by
  rw [pair_fill_byte s a (a+j) w al fit (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  apply write_bits_byte_outside
  intro i hi e
  have := congrArg BitVec.toNat e
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem pair_fill_tag {bits : Nat} (s : MachineState) (a j : Nat) (w : BitVec bits)
    (al : a % 8 = 0) (fit : a + 48 ≤ 2^64) (k : Nat) (hk : k < 4) (base : j = 20 ∨ j = 44) :
    (pairFill s a w).getByte (BitVec.ofNat 64 (a+j+k)) = (BitVec.ofNat 32 a).extractLsb' (8*k) 8 := by
  rw [pair_fill_byte s a (a+j+k) w al fit (by omega), if_neg (by omega)]
  rcases base with rfl | rfl
  · rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
  · rw [if_pos (by omega)]; congr 2; omega

theorem pair_fill_outside {bits : Nat} (s : MachineState) (a q : Nat) (w : BitVec bits)
    (al : a % 8 = 0) (fit : a + 48 ≤ 2^64) (hq : q < 2^64) (size : (bits+7)/8 ≤ 48)
    (away : q < a ∨ a + 48 ≤ q) :
    (pairFill s a w).getByte (BitVec.ofNat 64 q) = s.getByte (BitVec.ofNat 64 q) := by
  rw [pair_fill_byte s a q w al fit hq, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  apply write_bits_byte_outside
  intro i hi e
  have := congrArg BitVec.toNat e
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,
    Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem pair_fill_read_outside {bits : Nat} (s : MachineState) (a r n : Nat) (w : BitVec bits)
    (al : a % 8 = 0) (fit : a + 48 ≤ 2^64) (size : (bits+7)/8 ≤ 48) (rfit : r + n ≤ 2^64)
    (away : r + n ≤ a ∨ a + 48 ≤ r) :
    readBuffer (pairFill s a w) r n = readBuffer s r n := by
  unfold readBuffer
  apply congrArg (BitVec.ofNat (8*n))
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [pair_fill_outside s a (r+j) w al fit (by omega) size (by omega)]

end CommitGolfCandidate.Chained.BinaryMachine
