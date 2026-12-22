import CommitGolfCandidate.C20C.Field
set_option linter.deprecated false

/-! # C20-C. Word-level values: little-endian word sums, oracle reads and writes

Every value the checker exchanges with the oracle is a little-endian sequence of aligned
64-bit words.  `nw s a n` is the natural number held by the `n` words at `a`. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false

/-- The natural value of `n` little-endian words at `a`. -/
def nw (s : MachineState) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (s.getMem (bv a)).toNat + 2 ^ 64 * nw s (a + 8) n

theorem nw_zero (s : MachineState) (a : Nat) : nw s a 0 = 0 := rfl

theorem nw_succ (s : MachineState) (a n : Nat) :
    nw s a (n + 1) = (s.getMem (bv a)).toNat + 2 ^ 64 * nw s (a + 8) n := rfl

theorem nw_lt (s : MachineState) (a n : Nat) : nw s a n < 2 ^ (64 * n) := by
  induction n generalizing a with
  | zero => simp [nw]
  | succ n ih =>
    rw [nw_succ]
    have h1 := (s.getMem (bv a)).isLt
    have h2 := ih (a + 8)
    rw [show 64 * (n + 1) = 64 + 64 * n by ring, Nat.pow_add]
    calc (s.getMem (bv a)).toNat + 2 ^ 64 * nw s (a + 8) n
        < 2 ^ 64 + 2 ^ 64 * nw s (a + 8) n := by omega
      _ = 2 ^ 64 * (nw s (a + 8) n + 1) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * n) := Nat.mul_le_mul_left _ h2

/-- Same words, same value. -/
theorem nw_congr {s t : MachineState} {a n : Nat}
    (h : ∀ j < n, t.getMem (bv (a + 8 * j)) = s.getMem (bv (a + 8 * j))) : nw t a n = nw s a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [nw_succ, nw_succ, show a = a + 8 * 0 by ring, h 0 (by omega)]
    congr 2
    apply ih
    intro j hj
    have := h (j + 1) (by omega)
    rw [show a + 8 * 0 + 8 + 8 * j = a + 8 * (j + 1) by ring]
    exact this

theorem nw_four (s : MachineState) (a : Nat) :
    nw s a 4 = (s.getMem (bv a)).toNat + 2 ^ 64 * (s.getMem (bv (a + 8))).toNat +
      2 ^ 128 * (s.getMem (bv (a + 16))).toNat + 2 ^ 192 * (s.getMem (bv (a + 24))).toNat := by
  simp only [nw, Nat.add_assoc]; ring_nf

theorem word_digits (u : Word) :
    u.toNat = ∑ i ∈ Finset.range 8, (extractByte u i).toNat * 2 ^ (8 * i) := by
  simp only [extractByte_toNat]
  have := u.isLt
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  omega

/-- Byte sum of `m` bytes at `a` (the trusted `readBuffer` numerator). -/
def bsum (s : MachineState) (a m : Nat) : Nat :=
  ∑ j ∈ Finset.range m, (s.getByte (bv (a + j))).toNat * 2 ^ (8 * j)

theorem bsum_words (s : MachineState) (a n : Nat) (al : a % 8 = 0) (h : a + 8 * n ≤ W64) :
    bsum s a (8 * n) = nw s a n := by
  induction n generalizing a with
  | zero => simp [bsum, nw]
  | succ n ih =>
    rw [show 8 * (n + 1) = 8 + 8 * n by ring, bsum, Finset.sum_range_add, nw_succ]
    have first : ∑ j ∈ Finset.range 8, (s.getByte (bv (a + j))).toNat * 2 ^ (8 * j) =
        (s.getMem (bv a)).toNat := by
      rw [word_digits (s.getMem (bv a))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [word_byte s al (Finset.mem_range.mp hj) (by omega)]
    rw [first]
    congr 1
    rw [← ih (a + 8) (by omega) (by omega), bsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show a + (8 + j) = a + 8 + j by ring, show 8 * (8 + j) = 64 + 8 * j by ring, Nat.pow_add]
    ring

theorem readBuffer_nw (s : MachineState) (a n : Nat) (al : a % 8 = 0) (h : a + 8 * n ≤ W64) :
    (readBuffer s a (8 * n)).toNat = nw s a n := by
  have e : (readBuffer s a (8 * n)).toNat = bsum s a (8 * n) % 2 ^ (8 * (8 * n)) := by
    unfold readBuffer bsum
    rw [BitVec.toNat_ofNat]
  rw [e, bsum_words s a n al h, Nat.mod_eq_of_lt]
  have := nw_lt s a n
  rwa [show 8 * (8 * n) = 64 * n by ring]

/-- The compression input is the eight words at `a`. -/
theorem cin_nw (s : MachineState) (a : Nat) (al : a % 8 = 0) (h : a + 64 ≤ W64) :
    (cin s a).toNat = nw s a 8 := by
  change (BitVec.ofNat 512 (readBuffer s a 64).toNat).toNat = _
  rw [BitVec.toNat_ofNat, toNat_readBuffer_cast s a (m := 8 * 8) rfl, readBuffer_nw s a 8 al h]
  exact Nat.mod_eq_of_lt (by have := nw_lt s a 8; simpa [COMPRESSION_INPUT_LENGTH] using this)

set_option exponentiation.threshold 2048 in
/-- The permutation input is the 25 words at `a`. -/
theorem pin_nw (s : MachineState) (a : Nat) (al : a % 8 = 0) (h : a + 200 ≤ W64) :
    (pin s a).toNat = nw s a 25 := by
  change (BitVec.ofNat 1600 (readBuffer s a 200).toNat).toNat = _
  rw [BitVec.toNat_ofNat, toNat_readBuffer_cast s a (m := 8 * 25) rfl, readBuffer_nw s a 25 al h]
  exact Nat.mod_eq_of_lt (by have := nw_lt s a 25; simpa [PERMUTATION_WIDTH] using this)

theorem readBuffer32_nw (s : MachineState) (a : Nat) (al : a % 8 = 0) (h : a + 32 ≤ W64) :
    (readBuffer s a 32).toNat = nw s a 4 :=
  readBuffer_nw s a 4 al h

/-! ### Oracle writes -/

theorem wb_reg {bits : Nat} (s : MachineState) (a : Word) (y : BitVec bits) (r : Reg) :
    (writeBits s a y).getReg r = s.getReg r := writeBits_register s a y r

theorem wb_pc {bits : Nat} (s : MachineState) (a : Word) (y : BitVec bits) :
    (writeBits s a y).pc = s.pc + 4 := by
  unfold writeBits; rfl

theorem wb_word {bits : Nat} (s : MachineState) (d j : Nat) (y : BitVec bits) (al : d % 8 = 0)
    (inside : 8 * j + 8 ≤ (bits + 7) / 8) (hd : d + (bits + 7) / 8 ≤ W64) :
    ((writeBits s (bv d) y).getMem (bv (d + 8 * j))).toNat = y.toNat / 2 ^ (64 * j) % 2 ^ 64 := by
  rw [word_digits]
  have terms : ∀ i ∈ Finset.range 8,
      (extractByte ((writeBits s (bv d) y).getMem (bv (d + 8 * j))) i).toNat * 2 ^ (8 * i) =
        (y.toNat / 2 ^ (64 * j) / 2 ^ (8 * i) % 256) * 2 ^ (8 * i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← word_byte _ (by omega) hi' (by omega)]
    have w := write_bits_byte s (bv d) y (8 * j + i) (by omega) (by omega)
    rw [show bv (d + 8 * j + i) = bv d + BitVec.ofNat 64 (8 * j + i) by
      rw [bv_add]; congr 1; ring, w]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      ← Nat.pow_add]
    rw [show 8 * (8 * j + i) = 64 * j + 8 * i by ring]
  rw [Finset.sum_congr rfl terms]
  set z := y.toNat / 2 ^ (64 * j)
  have := Nat.mod_lt z (show 0 < 2 ^ 64 by positivity)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.div_div_eq_div_mul]
  norm_num
  omega

theorem wb_frame {bits : Nat} (s : MachineState) (d a : Nat) (y : BitVec bits) (al : a % 8 = 0)
    (ha : a + 8 ≤ W64) (hd : d + (bits + 7) / 8 ≤ W64)
    (out : a + 8 ≤ d ∨ d + (bits + 7) / 8 ≤ a) :
    (writeBits s (bv d) y).getMem (bv a) = s.getMem (bv a) := by
  apply word_congr al ha
  intro i hi
  apply write_bits_byte_outside
  intro k hk e
  rw [bv_add] at e
  have := (bv_inj (by omega) (by omega)).mp e
  omega

/-- A compression reply written at `d` is read back as the four words at `d`. -/
theorem wb_nw4 (s : MachineState) (d : Nat) (y : BitVec 256) (al : d % 8 = 0)
    (hd : d + 32 ≤ W64) : nw (writeBits s (bv d) y) d 4 = y.toNat := by
  rw [nw_four]
  have w0 := wb_word s d 0 y al (by norm_num) (by norm_num; omega)
  have w1 := wb_word s d 1 y al (by norm_num) (by norm_num; omega)
  have w2 := wb_word s d 2 y al (by norm_num) (by norm_num; omega)
  have w3 := wb_word s d 3 y al (by norm_num) (by norm_num; omega)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.pow_zero, Nat.div_one] at w0 w1 w2 w3
  rw [w0, w1, w2, w3]
  have := y.isLt
  norm_num at *
  omega

/-! ### Halfword stores into the top halfword of an aligned word -/

theorem replaceHalfword_three (w : Word) (h : BitVec 16) :
    (replaceHalfword w 3 h).toNat = w.toNat % 2 ^ 48 + h.toNat * 2 ^ 48 := by
  unfold replaceHalfword
  have m : (~~~(0xFFFF#64 <<< (3 * 16)) : Word) = BitVec.ofNat 64 (2 ^ 48 - 1) := by decide
  simp only [m]
  rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  have hh := h.isLt
  have h1 : (2 ^ 48 - 1 : Nat) % 2 ^ 64 = 2 ^ 48 - 1 := by norm_num
  have h2 : h.toNat % 2 ^ 64 = h.toNat := Nat.mod_eq_of_lt (by omega)
  have h3 : (h.toNat <<< (3 * 16)) % 2 ^ 64 = h.toNat <<< 48 := by
    rw [Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt; norm_num; omega
  rw [h1, Nat.and_two_pow_sub_one_eq_mod, h2, h3, Nat.lor_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by positivity)), Nat.shiftLeft_eq]
  ring

theorem getMem_setHalfword_top (s : MachineState) {A b : Nat} (h : BitVec 16) (alA : A % 8 = 0)
    (hA : A + 8 ≤ W64) (alb : b % 8 = 0) (hb : b + 8 ≤ W64) :
    (s.setHalfword (bv (A + 6)) h).getMem (bv b) =
      if b = A then replaceHalfword (s.getMem (bv A)) 3 h else s.getMem (bv b) := by
  unfold MachineState.setHalfword
  rw [C19B.align_ofNat (by omega), C19B.byteOffset_ofNat (by omega),
    show A + 6 - (A + 6) % 8 = A by omega, show (A + 6) % 8 / 2 = 3 by omega]
  exact getMem_setMem_bv s _ (by omega) (by omega)

/-! ### Word arithmetic used by the record code -/

theorem bv_toNat' (n : Nat) (h : n < W64) : (bv n).toNat = n := bv_toNat h

theorem orient_bv (i sh : Nat) (hi : i < W64) :
    ((bv i >>> sh) &&& 1#64) <<< 5 = bv (32 * (i / 2 ^ sh % 2)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight, bv_toNat hi,
    show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, bv_toNat (by omega)]
  omega

theorem flip_bv (b : Nat) (hb : b < 2) : bv (32 * b) ^^^ 32#64 = bv (32 * (1 - b)) := by
  interval_cases b <;> decide

theorem mask_toNat (w : Word) (k : Nat) (hk : k < 64) :
    ((w <<< k) >>> k).toNat = w.toNat % 2 ^ (64 - k) := shl_shr_toNat w k hk

end C20C
