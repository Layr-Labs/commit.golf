import CommitGolfCandidate.W64C7CheckCode
import CommitGolfCandidate.W64C7CheckBits
import CommitGolfCandidate.W64C7CheckHard
import CommitGolfCandidate.GradedReference.C7Tag.GPaths

/-! # W64-C7+d14+d8 `check.code` cap unpack (`ch[1828..1919)`), frontier walk (`ch[285..343]`, `ch[700..704]`), and root check (`ch[344..366]`) -/
namespace CommitGolfCandidate.W64C7.CheckCap

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits CommitGolfCandidate.W64C7.CheckHard
open CommitGolfCandidate.W64C7.Format
open GradedParent.C2.T GradedParent.C2.T.Rows
open GradedTwoPermutation.Sampling

set_option Elab.async false
set_option autoImplicit false


private theorem bne_nt_eq (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (h : s.getReg r1 = s.getReg r2) :
    execInstrBr s (.BNE r1 r2 imm) = s.setPC (s.pc + 4) := by
  dsimp only [execInstrBr]; rw [if_neg (by rw [bne_iff_ne]; exact not_not.mpr h)]

private theorem bne_t_eq (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (h : s.getReg r1 ≠ s.getReg r2) :
    execInstrBr s (.BNE r1 r2 imm) = s.setPC (s.pc + signExtend13 imm) := by
  dsimp only [execInstrBr]; rw [if_pos (bne_iff_ne.mpr h)]

private theorem beq_t_eq (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (h : s.getReg r1 = s.getReg r2) :
    execInstrBr s (.BEQ r1 r2 imm) = s.setPC (s.pc + signExtend13 imm) := by
  dsimp only [execInstrBr]; rw [if_pos (beq_iff_eq.mpr h)]

private theorem beq_nt_eq (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (h : s.getReg r1 ≠ s.getReg r2) :
    execInstrBr s (.BEQ r1 r2 imm) = s.setPC (s.pc + 4) := by
  dsimp only [execInstrBr]; rw [if_neg (by rw [beq_iff_eq]; exact h)]

def MARK_BUF : Nat := 0x1000
def NODE_BUF : Nat := 0x4000

theorem mark_addr_valid (n : Nat) (hn : n < 512) :
    let a := BitVec.ofNat 64 (MARK_BUF + 8 * n)
    a.toNat = MARK_BUF + 8 * n ∧ a.toNat % 8 = 0 ∧ a.toNat + 8 ≤ MEM_CAP := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  dsimp only
  have hto : (BitVec.ofNat 64 (MARK_BUF + 8 * n)).toNat = MARK_BUF + 8 * n := by
    rw [BitVec.toNat_ofNat]; unfold MARK_BUF; omega
  rw [hto]; unfold MARK_BUF; omega

theorem node_addr_valid (n : Nat) (hn : n < 512) :
    let a := BitVec.ofNat 64 (NODE_BUF + 32 * n)
    a.toNat = NODE_BUF + 32 * n ∧ a.toNat % 8 = 0 ∧ a.toNat + 32 ≤ MEM_CAP := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  dsimp only
  have hto : (BitVec.ofNat 64 (NODE_BUF + 32 * n)).toNat = NODE_BUF + 32 * n := by
    rw [BitVec.toNat_ofNat]; unfold NODE_BUF; omega
  rw [hto]; unfold NODE_BUF; omega

theorem se13_neg_40 (base : Nat) (hge : 10 ≤ base) (hfit : 4096 + 4 * base < 2 ^ 64) :
    wordPC base + signExtend13 (BitVec.ofNat 13 8156) = wordPC (base - 9) := by
  have hval : signExtend13 (BitVec.ofNat 13 8156) = BitVec.ofNat 64 (2 ^ 64 - 36) := by
    unfold signExtend13; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 13 8156).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat]; norm_num
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; norm_num
  rw [hval]; unfold wordPC; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hfit, show (2 ^ 64 - 36) % 2 ^ 64 = 2 ^ 64 - 36 by norm_num,
      Nat.mod_eq_of_lt (by omega : 4096 + 4 * (base - 9) < 2 ^ 64)]
  omega

theorem se13_neg_96 (base : Nat) (hge : 25 ≤ base) (hfit : 4096 + 4 * base < 2 ^ 64) :
    wordPC base + signExtend13 (BitVec.ofNat 13 8096) = wordPC (base - 24) := by
  have hval : signExtend13 (BitVec.ofNat 13 8096) = BitVec.ofNat 64 (2 ^ 64 - 96) := by
    unfold signExtend13; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 13 8096).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat]; norm_num
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; norm_num
  rw [hval]; unfold wordPC; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hfit, show (2 ^ 64 - 96) % 2 ^ 64 = 2 ^ 64 - 96 by norm_num,
      Nat.mod_eq_of_lt (by omega : 4096 + 4 * (base - 24) < 2 ^ 64)]
  omega

theorem se12_neg1 : signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (2 ^ 64 - 1) := by
  unfold signExtend12; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
  have hmsb : (BitVec.ofNat 12 4095).msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat]; norm_num
  rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; norm_num

theorem se21_cap_to_285 :
    wordPC 1918 + signExtend21 (BitVec.ofNat 21 2090620) = wordPC 285 := by
  have hval : signExtend21 (BitVec.ofNat 21 2090620) = BitVec.ofNat 64 (2 ^ 64 - 6532) := by
    unfold signExtend21; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 21 2090620).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat]; norm_num
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; norm_num
  rw [hval]; unfold wordPC; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; norm_num

theorem se13_cap_rej_1902 :
    wordPC 1902 + signExtend13 (BitVec.ofNat 13 5760) = wordPC 1294 := by
  have hval : signExtend13 (BitVec.ofNat 13 5760) = BitVec.ofNat 64 (2 ^ 64 - 2432) := by
    unfold signExtend13; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 13 5760).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat]; norm_num
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; norm_num
  rw [hval]; unfold wordPC; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; norm_num

theorem se13_cap_rej_1911 :
    wordPC 1911 + signExtend13 (BitVec.ofNat 13 5724) = wordPC 1294 := by
  have hval : signExtend13 (BitVec.ofNat 13 5724) = BitVec.ofNat 64 (2 ^ 64 - 2468) := by
    unfold signExtend13; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 13 5724).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat]; norm_num
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; norm_num
  rw [hval]; unfold wordPC; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; norm_num

theorem markOf_parent (ordered : List Index) (n : Nat) (hn1 : 1 ≤ n) (hn : n < 256) :
    markOf ordered n = (markOf ordered (2 * n) || markOf ordered (2 * n + 1)) := by
  unfold markOf
  suffices ∀ i : Index,
      (let g := 256 + i.val / 65536; let h := Nat.log2 n; if h ≤ 8 then g >>> (8 - h) == n else false) =
      ((let g := 256 + i.val / 65536; let h := Nat.log2 (2 * n); if h ≤ 8 then g >>> (8 - h) == 2 * n else false) ||
       (let g := 256 + i.val / 65536; let h := Nat.log2 (2 * n + 1); if h ≤ 8 then g >>> (8 - h) == 2 * n + 1 else false)) by
    induction ordered with
    | nil => rfl
    | cons a l ih =>
      simp only [List.any_cons]
      rw [this a, ih]
      simp only [Bool.or_assoc, Bool.or_left_comm]
  intro i
  have hl1 : Nat.log2 (2 * n) = Nat.log2 n + 1 := by
    rw [Nat.log2_def, if_pos (by omega : 2 ≤ 2 * n), show 2 * n / 2 = n by omega]
  have hl2 : Nat.log2 (2 * n + 1) = Nat.log2 n + 1 := by
    rw [Nat.log2_def, if_pos (by omega : 2 ≤ 2 * n + 1), show (2 * n + 1) / 2 = n by omega]
  have hlt8 : Nat.log2 n < 8 := (Nat.log2_lt (by omega : n ≠ 0)).mpr (by omega : n < 2 ^ 8)
  simp only [hl1, hl2, show Nat.log2 n ≤ 8 by omega, show Nat.log2 n + 1 ≤ 8 by omega, ↓reduceIte]
  set g := 256 + i.val / 65536
  set s := 8 - (Nat.log2 n + 1)
  have hsh : g >>> (8 - Nat.log2 n) = (g >>> s) / 2 := by
    rw [show 8 - Nat.log2 n = s + 1 by omega, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hsh]
  by_cases h0 : (g >>> s) / 2 = n
  · have hpar : g >>> s = 2 * n ∨ g >>> s = 2 * n + 1 := by omega
    rcases hpar with he | he
    · rw [he, show 2 * n / 2 = n by omega]; simp
    · rw [he, show (2 * n + 1) / 2 = n by omega]; simp
  · have h1 : g >>> s ≠ 2 * n := by omega
    have h2 : g >>> s ≠ 2 * n + 1 := by omega
    rw [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]; rfl

theorem readBits_write_dword_bytes (s : MachineState) (base : Nat) (w : Word)
    (hal : base % 8 = 0) (hfit : base + 8 ≤ MEM_CAP) :
    let t := s.setMem (BitVec.ofNat 64 base) w
    (∀ j < 8, (t.getByte (BitVec.ofNat 64 (base + j))).toNat = (w.toNat >>> (8 * j)) % 256) ∧
    (∀ a, alignToDword a ≠ BitVec.ofNat 64 base → t.getByte a = s.getByte a) := by
  intro t
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  refine ⟨?_, fun a hne => by unfold MachineState.getByte; exact congrArg (fun x => extractByte x (byteOffset a)) (MachineState.getMem_setMem_ne hne)⟩
  intro j hj
  unfold MachineState.getByte
  rw [alignToDword_ofNat_lt (base + j) (by omega), show base + j - (base + j) % 8 = base by omega,
      byteOffset_ofNat_lt (base + j) (by omega), show (base + j) % 8 = j by omega,
      getMem_setMem_self]
  unfold extractByte
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.mul_comm]

/-- Verifies the 4-dword write into `NODE_BUF + 32 * n` stores `BitVec.ofNat 256 (natOfBits bits)`. -/
theorem node_four_dwords_eq (s : MachineState) (n : Nat) (w0 w1 w2 w3 : Word)
    (bits : List Bool) (hlen : bits.length = 192 + (bits.length - 192)) (hb_lo : 192 < bits.length) (hb_hi : bits.length ≤ 256)
    (h0 : w0 = BitVec.ofNat 64 (natOfBits (bits.take 64)))
    (h1 : w1 = BitVec.ofNat 64 (natOfBits ((bits.drop 64).take 64)))
    (h2 : w2 = BitVec.ofNat 64 (natOfBits ((bits.drop 128).take 64)))
    (h3 : w3 = BitVec.ofNat 64 (natOfBits (bits.drop 192)))
    (hn : n < 512)
    (hm0 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * n)) = w0)
    (hm1 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * n + 8)) = w1)
    (hm2 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * n + 16)) = w2)
    (hm3 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * n + 24)) = w3) :
    readBuf32 s (NODE_BUF + 32 * n) = BitVec.ofNat 256 (natOfBits bits) := by
  let _ := hlen
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 256
  · rw [readBuf32, readBuffer_testBit s (NODE_BUF + 32 * n) 32 i (by omega)]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (natOfBits_lt bits)
          (Nat.pow_le_pow_right (by norm_num) hb_hi)),
        natOfBits_testBit]
    have hmc : MEM_CAP = 2 ^ 36 := rfl
    have hnb : NODE_BUF = 0x4000 := rfl
    unfold MachineState.getByte
    have hal : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i / 8)) =
        BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * (i / 64)) := by
      rw [alignToDword_ofNat_lt _ (by omega)]; congr 1; omega
    have hbo : byteOffset (BitVec.ofNat 64 (NODE_BUF + 32 * n + i / 8)) = (i / 8) % 8 := by
      rw [byteOffset_ofNat_lt _ (by omega)]; omega
    rw [hal, hbo, extractByte_eq_testBit _ _ _ (by omega) (by omega),
        show 8 * ((i / 8) % 8) + i % 8 = i % 64 by omega]
    have hcase : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 := by omega
    rcases hcase with hc | hc | hc | hc
    · rw [hc, show 8 * 0 = 0 by rfl, Nat.add_zero, hm0, h0,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (natOfBits_lt _) (Nat.pow_le_pow_right (by norm_num) (by rw [List.length_take]; omega))), natOfBits_testBit]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), Nat.mod_eq_of_lt (by omega : i < 64)]
    · rw [hc, show 8 * 1 = 8 by rfl, hm1, h1,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (natOfBits_lt _) (Nat.pow_le_pow_right (by norm_num) (by rw [List.length_take, List.length_drop]; omega))), natOfBits_testBit]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 64 + i % 64 = i by omega]
    · rw [hc, show 8 * 2 = 16 by rfl, hm2, h2,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (natOfBits_lt _) (Nat.pow_le_pow_right (by norm_num) (by rw [List.length_take, List.length_drop]; omega))), natOfBits_testBit]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 128 + i % 64 = i by omega]
    · rw [hc, show 8 * 3 = 24 by rfl, hm3, h3,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (natOfBits_lt _)
            (Nat.pow_le_pow_right (by norm_num) (by rw [List.length_drop]; omega))), natOfBits_testBit]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_drop, show 192 + i % 64 = i by omega]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBuf32 s (NODE_BUF + 32 * n)).isLt
          (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- Strict length + zero canonical padding check (`ch[1895..1912)`):
if it does not reject, then `streamBase + (bitPos + 7) / 8 = proofBase + proofLen` and all
trailing bits in the final partial byte are `0`. -/
theorem cap_pad_check_spec (s : MachineState) (streamBase bitPos proofBase proofLen : Nat)
    (hpc : s.pc = wordPC 1895)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hxs : s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
    (hxb : s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 bitPos)
    (hbw_lt : bitPos + 7 < 2 ^ 64)
    (hsb_lt : streamBase + (bitPos + 7) / 8 < 2 ^ 64)
    (hend_fit : proofBase + proofLen ≤ MEM_CAP)
    (hs_lt : streamBase < 2 ^ 64)
    (fuel : Nat) :
    (¬ (streamBase + (bitPos + 7) / 8 = proofBase + proofLen ∧
        (bitPos % 8 ≠ 0 → (s.getByte (BitVec.ofNat 64 (streamBase + bitPos / 8))).toNat >>> (bitPos % 8) = 0)) →
      ∃ z : Execution, execute cimg (20 + fuel) s false = pure z ∧
        z.exit = .failure ∧ z.cycles ≤ 20 ∧ z.oracleCalls = 0) ∧
    (streamBase + (bitPos + 7) / 8 = proofBase + proofLen ∧
        (bitPos % 8 ≠ 0 → (s.getByte (BitVec.ofNat 64 (streamBase + bitPos / 8))).toNat >>> (bitPos % 8) = 0) →
      ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 17 ∧
        t.pc = wordPC 1912 ∧
        t.getReg .x30 = BitVec.ofNat 64 STATE_BUF ∧
        (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → t.getReg r = s.getReg r) ∧
        t.mem = s.mem ∧
        execute cimg (20 + fuel) s false =
          (do let z ← execute cimg (fuel + (20 - cyc)) t false; pure (z.charge cyc 0))) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hend_lt : proofBase + proofLen < 2 ^ 64 := by omega
  have hb8 := state_buf_off_valid 8 (Or.inr (Or.inl rfl))
  have hb16 := state_buf_off_valid 16 (Or.inr (Or.inr (Or.inl rfl)))
  let s1 := execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))
  let s2 := execInstrBr s1 (.LD .x28 .x30 (BitVec.ofNat 12 8))
  let s3 := execInstrBr s2 (.LD .x29 .x30 (BitVec.ofNat 12 16))
  let s4 := execInstrBr s3 (.ADDI .x29 .x29 (BitVec.ofNat 12 7))
  let s5 := execInstrBr s4 (.SRLI .x29 .x29 (BitVec.ofNat 6 3))
  let s6 := execInstrBr s5 (.ADD .x28 .x28 .x29)
  let s7 := execInstrBr s6 (.ADD .x29 .x15 .x17)
  let s8 := execInstrBr s7 (.BNE .x28 .x29 (BitVec.ofNat 13 5760))
  have hf : ∀ j < 17, ∀ u : MachineState, u.pc = wordPC (1895 + j) →
      fetch cimg u = some (.base (unpackCapInstrs.getD (67 + j) .EBREAK)) := fun j hj u upc =>
    fetch_unpackCapInstrs (67 + j) (by omega) u (by rw [upc]; congr 1; omega)
  have hcyc_cap : ∀ j < 91, instructionCycles (.base (unpackCapInstrs.getD j .EBREAK)) = 1 := by
    intro j hj; interval_cases j <;> rfl
  have p1 : s1.pc = wordPC 1896 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 1897 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 1898 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  have p4 : s4.pc = wordPC 1899 := by dsimp only [s4, execInstrBr]; rw [pc_setPC, p3, wordPC_add4]
  have p5 : s5.pc = wordPC 1900 := by dsimp only [s5, execInstrBr]; rw [pc_setPC, p4, wordPC_add4]
  have p6 : s6.pc = wordPC 1901 := by dsimp only [s6, execInstrBr]; rw [pc_setPC, p5, wordPC_add4]
  have p7 : s7.pc = wordPC 1902 := by dsimp only [s7, execInstrBr]; rw [pc_setPC, p6, wordPC_add4]
  have h30_1 : s1.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x30 ≠ .x0)]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hto : ((BitVec.ofNat 20 86).zeroExtend 32 <<< 12 : BitVec 32).toNat = STATE_BUF := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; unfold STATE_BUF; norm_num
    have hmsb : ((BitVec.ofNat 20 86).zeroExtend 32 <<< 12 : BitVec 32).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, hto]; unfold STATE_BUF; norm_num
    rw [hmsb]; simp [BitVec.toNat_setWidth, hto, STATE_BUF]
  have h28_2 : s2.getReg .x28 = BitVec.ofNat 64 streamBase := by
    dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h30_1, hb8.1]; exact hxs
  have h30_2 : s2.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x28), h30_1]
  have h29_3 : s3.getReg .x29 = BitVec.ofNat 64 bitPos := by
    dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), h30_2, hb16.1]; exact hxb
  have h29_5 : s5.getReg .x29 = BitVec.ofNat 64 ((bitPos + 7) / 8) := by
    dsimp only [s5, s4, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0),
        h29_3, se12_ofNat_lt 7 (by omega), ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, show (3#6).toNat = 3 by rfl,
        Nat.mod_eq_of_lt (by omega : bitPos + 7 < 2 ^ 64), Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 by norm_num,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (bitPos + 7) / 8 < 2 ^ 64)]
  have h28_5 : s5.getReg .x28 = BitVec.ofNat 64 streamBase := by
    dsimp only [s5, s4, s3, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x29), h28_2]
  have h28_7 : s7.getReg .x28 = BitVec.ofNat 64 (streamBase + (bitPos + 7) / 8) := by
    dsimp only [s7, s6, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x29),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h28_5, h29_5, ← BitVec.ofNat_add]
  have h29_7 : s7.getReg .x29 = BitVec.ofNat 64 (proofBase + proofLen) := by
    have hs6_15 : s6.getReg .x15 = BitVec.ofNat 64 proofBase := by
      dsimp only [s6, s5, s4, s3, s2, s1, execInstrBr]
      simp only [getReg_setPC, getReg_setMem,
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x15 ≠ .x28),
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x15 ≠ .x29),
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x15 ≠ .x30), hx15]
    have hs6_17 : s6.getReg .x17 = BitVec.ofNat 64 proofLen := by
      dsimp only [s6, s5, s4, s3, s2, s1, execInstrBr]
      simp only [getReg_setPC, getReg_setMem,
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x17 ≠ .x28),
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x17 ≠ .x29),
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x17 ≠ .x30), hx17]
    dsimp only [s7, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), hs6_15, hs6_17, ← BitVec.ofNat_add]
  have hrun7 : ∀ f, execute cimg (7 + f) s false =
      (do let z ← execute cimg f s7 false; pure (z.charge 7 0)) := fun f => by
    have r0 := exec_step_one s s1 _ (6 + f) (hf 0 (by decide) s hpc) (ord_lui s _ _)
    have r1 := exec_step_one s1 s2 _ (5 + f) (hf 1 (by decide) s1 p1)
      (ord_ld s1 _ _ _ (by rw [h30_1]; exact hb8.2.1) (by rw [h30_1]; exact hb8.2.2))
    have r2 := exec_step_one s2 s3 _ (4 + f) (hf 2 (by decide) s2 p2)
      (ord_ld s2 _ _ _ (by rw [h30_2]; exact hb16.2.1) (by rw [h30_2]; exact hb16.2.2))
    have r3 := exec_step_one s3 s4 _ (3 + f) (hf 3 (by decide) s3 p3) (ord_addi s3 _ _ _)
    have r4 := exec_step_one s4 s5 _ (2 + f) (hf 4 (by decide) s4 p4) (ord_srli s4 _ _ _)
    have r5 := exec_step_one s5 s6 _ (1 + f) (hf 5 (by decide) s5 p5) (ord_add s5 _ _ _)
    have r6 := exec_step_one s6 s7 _ f (hf 6 (by decide) s6 p6) (ord_add s6 _ _ _)
    rw [show 7 + f = 1 + (6 + f) by omega, r0, show 6 + f = 1 + (5 + f) by omega, r1,
        show 5 + f = 1 + (4 + f) by omega, r2, show 4 + f = 1 + (3 + f) by omega, r3,
        show 3 + f = 1 + (2 + f) by omega, r4, show 2 + f = 1 + (1 + f) by omega, r5,
        show 1 + f = 1 + f by rfl, r6]
    simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
      hcyc_cap 67 (by decide), hcyc_cap 68 (by decide), hcyc_cap 69 (by decide),
      hcyc_cap 70 (by decide), hcyc_cap 71 (by decide), hcyc_cap 72 (by decide), hcyc_cap 73 (by decide)]
  have hmem7 : s7.mem = s.mem := rfl
  have h30_7 : s7.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [s7, s6, s5, s4, s3, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x29),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x28), h30_2]
  have hreg7 : ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → s7.getReg r = s.getReg r := fun r h28 h29 h30 => by
    dsimp only [s7, s6, s5, s4, s3, s2, s1, execInstrBr]
    simp only [getReg_setPC, getReg_setMem,
      getReg_setReg_ne _ _ _ _ h29, getReg_setReg_ne _ _ _ _ h28, getReg_setReg_ne _ _ _ _ h30]
  constructor
  · intro hbad
    by_cases hlen : streamBase + (bitPos + 7) / 8 = proofBase + proofLen
    · have hpad_bad : ¬ (bitPos % 8 ≠ 0 → (s.getByte (BitVec.ofNat 64 (streamBase + bitPos / 8))).toNat >>> (bitPos % 8) = 0) :=
        fun hp => hbad ⟨hlen, hp⟩
      push_neg at hpad_bad
      obtain ⟨hmod, hnz⟩ := hpad_bad
      have heq_reg : s7.getReg .x28 = s7.getReg .x29 := by rw [h28_7, h29_7, hlen]
      have hp8 : s8.pc = wordPC 1903 := by
        dsimp only [s8, execInstrBr]; rw [if_neg (by rw [bne_iff_ne]; exact not_not.mpr heq_reg), pc_setPC, p7, wordPC_add4]
      let u1 := execInstrBr s8 (.LD .x28 .x30 (BitVec.ofNat 12 16))
      let u2 := execInstrBr u1 (.ANDI .x29 .x28 (BitVec.ofNat 12 7))
      let u3 := execInstrBr u2 (.BEQ .x29 .x0 (BitVec.ofNat 13 28))
      let u4 := execInstrBr u3 (.LD .x7 .x30 (BitVec.ofNat 12 8))
      let u5 := execInstrBr u4 (.SRLI .x28 .x28 (BitVec.ofNat 6 3))
      let u6 := execInstrBr u5 (.ADD .x7 .x7 .x28)
      let u7 := execInstrBr u6 (.LBU .x7 .x7 (BitVec.ofNat 12 0))
      let u8 := execInstrBr u7 (.SRL .x7 .x7 .x29)
      let u9 := execInstrBr u8 (.BNE .x7 .x0 (BitVec.ofNat 13 5724))
      have h30_8 : s8.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
        dsimp only [s8, execInstrBr]; rw [if_neg (by rw [bne_iff_ne]; exact not_not.mpr heq_reg), getReg_setPC, h30_7]
      have hu1_pc : u1.pc = wordPC 1904 := by dsimp only [u1, execInstrBr]; rw [pc_setPC, hp8, wordPC_add4]
      have hu2_pc : u2.pc = wordPC 1905 := by dsimp only [u2, execInstrBr]; rw [pc_setPC, hu1_pc, wordPC_add4]
      have hm8 : s8.mem = s.mem := by dsimp only [s8]; rw [bne_nt_eq _ _ _ _ heq_reg, mem_setPC]; exact hmem7
      have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 bitPos := by
        dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h30_8, hb16.1]
        unfold MachineState.getMem; rw [hm8]; exact hxb
      have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 (bitPos % 8) := by
        dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), hu1_28, se12_ofNat_lt 7 (by omega)]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show 7 % 2 ^ 64 = 7 by norm_num, Nat.mod_eq_of_lt (by omega : bitPos < 2 ^ 64),
            show (7 : Nat) = 2 ^ 3 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
            Nat.mod_eq_of_lt (by omega : bitPos % 8 < 2 ^ 64)]
      have hne_mod : ¬ ((u2.getReg .x29 == u2.getReg .x0) = true) := by
        rw [beq_iff_eq, hu2_29]; intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bitPos % 8 < 2 ^ 64)] at this
        exact hmod this
      have hu3_pc : u3.pc = wordPC 1906 := by dsimp only [u3]; rw [beq_nt_eq _ _ _ _ (by intro he; exact hne_mod (beq_iff_eq.mpr he)), pc_setPC, hu2_pc, wordPC_add4]
      have hu4_pc : u4.pc = wordPC 1907 := by dsimp only [u4, execInstrBr]; rw [pc_setPC, hu3_pc, wordPC_add4]
      have hu5_pc : u5.pc = wordPC 1908 := by dsimp only [u5, execInstrBr]; rw [pc_setPC, hu4_pc, wordPC_add4]
      have hu6_pc : u6.pc = wordPC 1909 := by dsimp only [u6, execInstrBr]; rw [pc_setPC, hu5_pc, wordPC_add4]
      have hu7_pc : u7.pc = wordPC 1910 := by dsimp only [u7, execInstrBr]; rw [pc_setPC, hu6_pc, wordPC_add4]
      have hu8_pc : u8.pc = wordPC 1911 := by dsimp only [u8, execInstrBr]; rw [pc_setPC, hu7_pc, wordPC_add4]
      have hu3_30 : u3.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
        have h1 : u1.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x28), h30_8]
        have h2 : u2.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x29), h1]
        dsimp only [u3]; rw [beq_nt_eq _ _ _ _ (by intro he; exact hne_mod (beq_iff_eq.mpr he)), getReg_setPC, h2]
      have hm_u3 : u3.mem = s.mem := by
        dsimp only [u3]; rw [beq_nt_eq _ _ _ _ (by intro he; exact hne_mod (beq_iff_eq.mpr he)), mem_setPC]; exact hm8
      have hu4_7 : u4.getReg .x7 = BitVec.ofNat 64 streamBase := by
        dsimp only [u4, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hu3_30, hb8.1]
        unfold MachineState.getMem; rw [hm_u3]; exact hxs
      have hu5_28 : u5.getReg .x28 = BitVec.ofNat 64 (bitPos / 8) := by
        have h28_4 : u4.getReg .x28 = BitVec.ofNat 64 bitPos := by
          have h2 : u2.getReg .x28 = BitVec.ofNat 64 bitPos := by dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x29), hu1_28]
          have h3 : u3.getReg .x28 = BitVec.ofNat 64 bitPos := by dsimp only [u3]; rw [beq_nt_eq _ _ _ _ (by intro he; exact hne_mod (beq_iff_eq.mpr he)), getReg_setPC, h2]
          dsimp only [u4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x7), h3]
        dsimp only [u5, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h28_4]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, show (3#6).toNat = 3 by rfl,
            Nat.mod_eq_of_lt (by omega : bitPos < 2 ^ 64), Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 by norm_num,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bitPos / 8 < 2 ^ 64)]
      have hu6_7 : u6.getReg .x7 = BitVec.ofNat 64 (streamBase + bitPos / 8) := by
        have h7_5 : u5.getReg .x7 = BitVec.ofNat 64 streamBase := by
          dsimp only [u5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x28), hu4_7]
        dsimp only [u6, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h7_5, hu5_28, ← BitVec.ofNat_add]
      have hu6_addr : (u6.getReg .x7 + signExtend12 (BitVec.ofNat 12 0)).toNat < MEM_CAP := by
        rw [hu6_7, se12_ofNat_lt 0 (by omega), BitVec.add_zero, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : streamBase + bitPos / 8 < 2 ^ 64)]; omega
      have hu8_7 : u8.getReg .x7 = BitVec.ofNat 64 ((s.getByte (BitVec.ofNat 64 (streamBase + bitPos / 8))).toNat >>> (bitPos % 8)) := by
        have h29_7u : u7.getReg .x29 = BitVec.ofNat 64 (bitPos % 8) := by
          have h3 : u3.getReg .x29 = BitVec.ofNat 64 (bitPos % 8) := by dsimp only [u3]; rw [beq_nt_eq _ _ _ _ (by intro he; exact hne_mod (beq_iff_eq.mpr he)), getReg_setPC, hu2_29]
          have h4 : u4.getReg .x29 = BitVec.ofNat 64 (bitPos % 8) := by dsimp only [u4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x7), h3]
          have h5 : u5.getReg .x29 = BitVec.ofNat 64 (bitPos % 8) := by dsimp only [u5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x28), h4]
          have h6 : u6.getReg .x29 = BitVec.ofNat 64 (bitPos % 8) := by dsimp only [u6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x7), h5]
          dsimp only [u7, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x7), h6]
        have h7_7u : u7.getReg .x7 = (s.getByte (BitVec.ofNat 64 (streamBase + bitPos / 8))).zeroExtend 64 := by
          dsimp only [u7, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
            hu6_7, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
          unfold MachineState.getByte; rw [show u6.getMem = s.getMem from by unfold MachineState.getMem; dsimp only [u6, u5, u4, execInstrBr]; simp only [mem_setPC, mem_setReg]; exact hm_u3]
        dsimp only [u8, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h7_7u, h29_7u]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : bitPos % 8 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : bitPos % 8 < 64),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (BitVec.isLt _) (by norm_num : 2 ^ 8 ≤ 2 ^ 64)),
            Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _)
              (lt_of_lt_of_le (BitVec.isLt _) (by norm_num : 2 ^ 8 ≤ 2 ^ 64)))]
      have hne7 : u8.getReg .x7 ≠ u8.getReg .x0 := by
        rw [hu8_7]; intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _)
              (lt_of_lt_of_le (BitVec.isLt _) (by norm_num : 2 ^ 8 ≤ 2 ^ 64)))] at this
        exact hnz this
      have hu9_pc : u9.pc = wordPC 1294 := by
        dsimp only [u9]; rw [bne_t_eq _ _ _ _ hne7, pc_setPC, hu8_pc]; exact se13_cap_rej_1911
      have hrej := reject_run u9 hu9_pc fuel
      refine ⟨⟨.failure, ((u9.setReg .x5 1).setReg .x10 1).setPC (wordPC 1296), 20, 0⟩, ?_, rfl, le_refl _, rfl⟩
      rw [show 20 + fuel = 7 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (3 + fuel))))))))))) by omega,
          hrun7 _, exec_step_one s7 s8 _ _ (hf 7 (by decide) s7 p7) (ord_bne s7 _ _ _),
          exec_step_one s8 u1 _ _ (hf 8 (by decide) s8 hp8) (ord_ld s8 _ _ _ (by rw [h30_8]; exact hb16.2.1) (by rw [h30_8]; exact hb16.2.2)),
          exec_step_one u1 u2 _ _ (hf 9 (by decide) u1 hu1_pc) (ord_andi u1 _ _ _),
          exec_step_one u2 u3 _ _ (hf 10 (by decide) u2 hu2_pc) (ord_beq u2 _ _ _),
          exec_step_one u3 u4 _ _ (hf 11 (by decide) u3 hu3_pc) (ord_ld u3 _ _ _ (by rw [hu3_30]; exact hb8.2.1) (by rw [hu3_30]; exact hb8.2.2)),
          exec_step_one u4 u5 _ _ (hf 12 (by decide) u4 hu4_pc) (ord_srli u4 _ _ _),
          exec_step_one u5 u6 _ _ (hf 13 (by decide) u5 hu5_pc) (ord_add u5 _ _ _),
          exec_step_one u6 u7 _ _ (hf 14 (by decide) u6 hu6_pc) (ord_lbu u6 _ _ _ hu6_addr),
          exec_step_one u7 u8 _ _ (hf 15 (by decide) u7 hu7_pc) (ord_srl u7 _ _ _),
          exec_step_one u8 u9 _ _ (hf 16 (by decide) u8 hu8_pc) (ord_bne u8 _ _ _),
          hrej]
      simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
        hcyc_cap 74 (by decide), hcyc_cap 75 (by decide), hcyc_cap 76 (by decide),
        hcyc_cap 77 (by decide), hcyc_cap 78 (by decide), hcyc_cap 79 (by decide),
        hcyc_cap 80 (by decide), hcyc_cap 81 (by decide), hcyc_cap 82 (by decide),
        hcyc_cap 83 (by decide)]
      rfl
    · have hne_reg : s7.getReg .x28 ≠ s7.getReg .x29 := by
        rw [h28_7, h29_7]; intro heq; apply hlen
        have := congrArg BitVec.toNat heq
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsb_lt, Nat.mod_eq_of_lt hend_lt] at this
      have hp8 : s8.pc = wordPC 1294 := by
        dsimp only [s8]; rw [bne_t_eq _ _ _ _ hne_reg, pc_setPC, p7]; exact se13_cap_rej_1902
      have hrej := reject_run s8 hp8 (9 + fuel)
      refine ⟨⟨.failure, ((s8.setReg .x5 1).setReg .x10 1).setPC (wordPC 1296), 11, 0⟩, ?_, rfl, show 11 ≤ 20 by decide, rfl⟩
      rw [show 20 + fuel = 7 + (1 + (3 + (9 + fuel))) by omega, hrun7 _,
          exec_step_one s7 s8 _ _ (hf 7 (by decide) s7 p7) (ord_bne s7 _ _ _), hrej]
      simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero, hcyc_cap 74 (by decide)]
      rfl
  · intro ⟨hlen, hpad⟩
    have heq_reg : s7.getReg .x28 = s7.getReg .x29 := by rw [h28_7, h29_7, hlen]
    have hp8 : s8.pc = wordPC 1903 := by
      dsimp only [s8, execInstrBr]; rw [if_neg (by rw [bne_iff_ne]; exact not_not.mpr heq_reg), pc_setPC, p7, wordPC_add4]
    have h30_8 : s8.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
      dsimp only [s8, execInstrBr]; rw [if_neg (by rw [bne_iff_ne]; exact not_not.mpr heq_reg), getReg_setPC, h30_7]
    have hm8 : s8.mem = s.mem := by dsimp only [s8]; rw [bne_nt_eq _ _ _ _ heq_reg, mem_setPC]; exact hmem7
    let u1 := execInstrBr s8 (.LD .x28 .x30 (BitVec.ofNat 12 16))
    let u2 := execInstrBr u1 (.ANDI .x29 .x28 (BitVec.ofNat 12 7))
    let u3 := execInstrBr u2 (.BEQ .x29 .x0 (BitVec.ofNat 13 28))
    have hu1_pc : u1.pc = wordPC 1904 := by dsimp only [u1, execInstrBr]; rw [pc_setPC, hp8, wordPC_add4]
    have hu2_pc : u2.pc = wordPC 1905 := by dsimp only [u2, execInstrBr]; rw [pc_setPC, hu1_pc, wordPC_add4]
    have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 bitPos := by
      dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h30_8, hb16.1]
      unfold MachineState.getMem; rw [hm8]; exact hxb
    have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 (bitPos % 8) := by
      dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), hu1_28, se12_ofNat_lt 7 (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show 7 % 2 ^ 64 = 7 by norm_num, Nat.mod_eq_of_lt (by omega : bitPos < 2 ^ 64),
          show (7 : Nat) = 2 ^ 3 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (by omega : bitPos % 8 < 2 ^ 64)]
    by_cases hmod : bitPos % 8 = 0
    · have heq_mod : (u2.getReg .x29 == u2.getReg .x0) = true := beq_iff_eq.mpr (by rw [hu2_29, hmod]; rfl)
      have hu3_pc : u3.pc = wordPC 1912 := by
        dsimp only [u3]; rw [beq_t_eq _ _ _ _ (beq_iff_eq.mp heq_mod), pc_setPC, hu2_pc, se13_ofNat_lt 28 (by omega)]
        exact wordPC_add_words 1905 7 (by norm_num)
      refine ⟨u3, 11, by decide, hu3_pc, ?_, ?_, ?_, ?_⟩
      · have h1 : u1.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x28), h30_8]
        have h2 : u2.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x29), h1]
        dsimp only [u3]; rw [beq_t_eq _ _ _ _ (beq_iff_eq.mp heq_mod), getReg_setPC, h2]
      · intro r h7 h28 h29 h30
        have h0 : s8.getReg r = s7.getReg r := by dsimp only [s8, execInstrBr]; rw [if_neg (by rw [bne_iff_ne]; exact not_not.mpr heq_reg), getReg_setPC]
        have h1 : u1.getReg r = s8.getReg r := by dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
        have h2 : u2.getReg r = u1.getReg r := by dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h29]
        have h3 : u3.getReg r = u2.getReg r := by dsimp only [u3]; rw [beq_t_eq _ _ _ _ (beq_iff_eq.mp heq_mod), getReg_setPC]
        exact h3.trans (h2.trans (h1.trans (h0.trans (hreg7 r h28 h29 h30))))
      · dsimp only [u3]; rw [beq_t_eq _ _ _ _ (beq_iff_eq.mp heq_mod)]; exact hm8
      · rw [show 20 + fuel = 7 + (1 + (1 + (1 + (1 + (fuel + 9))))) by omega, hrun7 _,
            exec_step_one s7 s8 _ _ (hf 7 (by decide) s7 p7) (ord_bne s7 _ _ _),
            exec_step_one s8 u1 _ _ (hf 8 (by decide) s8 hp8) (ord_ld s8 _ _ _ (by rw [h30_8]; exact hb16.2.1) (by rw [h30_8]; exact hb16.2.2)),
            exec_step_one u1 u2 _ _ (hf 9 (by decide) u1 hu1_pc) (ord_andi u1 _ _ _),
            exec_step_one u2 u3 _ _ (hf 10 (by decide) u2 hu2_pc) (ord_beq u2 _ _ _)]
        simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
          hcyc_cap 74 (by decide), hcyc_cap 75 (by decide), hcyc_cap 76 (by decide), hcyc_cap 77 (by decide)]
    · have hne_mod : ¬ ((u2.getReg .x29 == u2.getReg .x0) = true) := by
        rw [beq_iff_eq, hu2_29]; intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bitPos % 8 < 2 ^ 64)] at this
        exact hmod this
      have hpad_z := hpad hmod
      let u4 := execInstrBr u3 (.LD .x7 .x30 (BitVec.ofNat 12 8))
      let u5 := execInstrBr u4 (.SRLI .x28 .x28 (BitVec.ofNat 6 3))
      let u6 := execInstrBr u5 (.ADD .x7 .x7 .x28)
      let u7 := execInstrBr u6 (.LBU .x7 .x7 (BitVec.ofNat 12 0))
      let u8 := execInstrBr u7 (.SRL .x7 .x7 .x29)
      let u9 := execInstrBr u8 (.BNE .x7 .x0 (BitVec.ofNat 13 5724))
      have hu3_pc : u3.pc = wordPC 1906 := by dsimp only [u3]; rw [beq_nt_eq _ _ _ _ (by intro he; exact hne_mod (beq_iff_eq.mpr he)), pc_setPC, hu2_pc, wordPC_add4]
      have hu4_pc : u4.pc = wordPC 1907 := by dsimp only [u4, execInstrBr]; rw [pc_setPC, hu3_pc, wordPC_add4]
      have hu5_pc : u5.pc = wordPC 1908 := by dsimp only [u5, execInstrBr]; rw [pc_setPC, hu4_pc, wordPC_add4]
      have hu6_pc : u6.pc = wordPC 1909 := by dsimp only [u6, execInstrBr]; rw [pc_setPC, hu5_pc, wordPC_add4]
      have hu7_pc : u7.pc = wordPC 1910 := by dsimp only [u7, execInstrBr]; rw [pc_setPC, hu6_pc, wordPC_add4]
      have hu8_pc : u8.pc = wordPC 1911 := by dsimp only [u8, execInstrBr]; rw [pc_setPC, hu7_pc, wordPC_add4]
      have hu3_30 : u3.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
        have h1 : u1.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x28), h30_8]
        have h2 : u2.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x29), h1]
        dsimp only [u3]; rw [beq_nt_eq _ _ _ _ (by intro he; exact hne_mod (beq_iff_eq.mpr he)), getReg_setPC, h2]
      have hm_u3 : u3.mem = s.mem := by dsimp only [u3]; rw [beq_nt_eq _ _ _ _ (by intro he; exact hne_mod (beq_iff_eq.mpr he)), mem_setPC]; exact hm8
      have hu4_7 : u4.getReg .x7 = BitVec.ofNat 64 streamBase := by
        dsimp only [u4, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hu3_30, hb8.1]
        unfold MachineState.getMem; rw [hm_u3]; exact hxs
      have hu5_28 : u5.getReg .x28 = BitVec.ofNat 64 (bitPos / 8) := by
        have h28_4 : u4.getReg .x28 = BitVec.ofNat 64 bitPos := by
          have h2 : u2.getReg .x28 = BitVec.ofNat 64 bitPos := by dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x29), hu1_28]
          have h3 : u3.getReg .x28 = BitVec.ofNat 64 bitPos := by dsimp only [u3]; rw [beq_nt_eq _ _ _ _ (by intro he; exact hne_mod (beq_iff_eq.mpr he)), getReg_setPC, h2]
          dsimp only [u4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x7), h3]
        dsimp only [u5, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h28_4]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, show (3#6).toNat = 3 by rfl,
            Nat.mod_eq_of_lt (by omega : bitPos < 2 ^ 64), Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 by norm_num,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bitPos / 8 < 2 ^ 64)]
      have hu6_7 : u6.getReg .x7 = BitVec.ofNat 64 (streamBase + bitPos / 8) := by
        have h7_5 : u5.getReg .x7 = BitVec.ofNat 64 streamBase := by
          dsimp only [u5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x28), hu4_7]
        dsimp only [u6, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h7_5, hu5_28, ← BitVec.ofNat_add]
      have hu6_addr : (u6.getReg .x7 + signExtend12 (BitVec.ofNat 12 0)).toNat < MEM_CAP := by
        rw [hu6_7, se12_ofNat_lt 0 (by omega), BitVec.add_zero, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : streamBase + bitPos / 8 < 2 ^ 64)]; omega
      have hu8_7 : u8.getReg .x7 = 0 := by
        have h29_7u : u7.getReg .x29 = BitVec.ofNat 64 (bitPos % 8) := by
          have h3 : u3.getReg .x29 = BitVec.ofNat 64 (bitPos % 8) := by dsimp only [u3]; rw [beq_nt_eq _ _ _ _ (by intro he; exact hne_mod (beq_iff_eq.mpr he)), getReg_setPC, hu2_29]
          have h4 : u4.getReg .x29 = BitVec.ofNat 64 (bitPos % 8) := by dsimp only [u4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x7), h3]
          have h5 : u5.getReg .x29 = BitVec.ofNat 64 (bitPos % 8) := by dsimp only [u5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x28), h4]
          have h6 : u6.getReg .x29 = BitVec.ofNat 64 (bitPos % 8) := by dsimp only [u6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x7), h5]
          dsimp only [u7, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x7), h6]
        have h7_7u : u7.getReg .x7 = (s.getByte (BitVec.ofNat 64 (streamBase + bitPos / 8))).zeroExtend 64 := by
          dsimp only [u7, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
            hu6_7, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
          unfold MachineState.getByte; rw [show u6.getMem = s.getMem from by unfold MachineState.getMem; dsimp only [u6, u5, u4, execInstrBr]; simp only [mem_setPC, mem_setReg]; exact hm_u3]
        dsimp only [u8, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h7_7u, h29_7u]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : bitPos % 8 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : bitPos % 8 < 64),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (BitVec.isLt _) (by norm_num : 2 ^ 8 ≤ 2 ^ 64)), hpad_z]
        rfl
      have heq7 : u8.getReg .x7 = u8.getReg .x0 := hu8_7
      have hu9_pc : u9.pc = wordPC 1912 := by
        dsimp only [u9]; rw [bne_nt_eq _ _ _ _ heq7, pc_setPC, hu8_pc, wordPC_add4]
      refine ⟨u9, 17, le_refl _, hu9_pc, ?_, ?_, ?_, ?_⟩
      · have h4 : u4.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [u4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x7), hu3_30]
        have h5 : u5.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [u5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x28), h4]
        have h6 : u6.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [u6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x7), h5]
        have h7 : u7.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [u7, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x7), h6]
        have h8 : u8.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [u8, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x7), h7]
        dsimp only [u9]; rw [bne_nt_eq _ _ _ _ heq7, getReg_setPC, h8]
      · intro r h7 h28 h29 h30
        have h0 : s8.getReg r = s7.getReg r := by dsimp only [s8, execInstrBr]; rw [if_neg (by rw [bne_iff_ne]; exact not_not.mpr heq_reg), getReg_setPC]
        have h1 : u1.getReg r = s8.getReg r := by dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
        have h2 : u2.getReg r = u1.getReg r := by dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h29]
        have h3 : u3.getReg r = u2.getReg r := by dsimp only [u3]; rw [beq_nt_eq _ _ _ _ (by intro he; exact hne_mod (beq_iff_eq.mpr he)), getReg_setPC]
        have h4 : u4.getReg r = u3.getReg r := by dsimp only [u4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
        have h5 : u5.getReg r = u4.getReg r := by dsimp only [u5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
        have h6 : u6.getReg r = u5.getReg r := by dsimp only [u6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
        have h7r : u7.getReg r = u6.getReg r := by dsimp only [u7, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
        have h8r : u8.getReg r = u7.getReg r := by dsimp only [u8, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
        have h9r : u9.getReg r = u8.getReg r := by dsimp only [u9]; rw [bne_nt_eq _ _ _ _ heq7, getReg_setPC]
        exact h9r.trans (h8r.trans (h7r.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans (h1.trans (h0.trans (hreg7 r h28 h29 h30))))))))))
      · dsimp only [u9]; rw [bne_nt_eq _ _ _ _ heq7]; exact hm_u3
      · rw [show 20 + fuel = 7 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (fuel + 3))))))))))) by omega,
            hrun7 _, exec_step_one s7 s8 _ _ (hf 7 (by decide) s7 p7) (ord_bne s7 _ _ _),
            exec_step_one s8 u1 _ _ (hf 8 (by decide) s8 hp8) (ord_ld s8 _ _ _ (by rw [h30_8]; exact hb16.2.1) (by rw [h30_8]; exact hb16.2.2)),
            exec_step_one u1 u2 _ _ (hf 9 (by decide) u1 hu1_pc) (ord_andi u1 _ _ _),
            exec_step_one u2 u3 _ _ (hf 10 (by decide) u2 hu2_pc) (ord_beq u2 _ _ _),
            exec_step_one u3 u4 _ _ (hf 11 (by decide) u3 hu3_pc) (ord_ld u3 _ _ _ (by rw [hu3_30]; exact hb8.2.1) (by rw [hu3_30]; exact hb8.2.2)),
            exec_step_one u4 u5 _ _ (hf 12 (by decide) u4 hu4_pc) (ord_srli u4 _ _ _),
            exec_step_one u5 u6 _ _ (hf 13 (by decide) u5 hu5_pc) (ord_add u5 _ _ _),
            exec_step_one u6 u7 _ _ (hf 14 (by decide) u6 hu6_pc) (ord_lbu u6 _ _ _ hu6_addr),
            exec_step_one u7 u8 _ _ (hf 15 (by decide) u7 hu7_pc) (ord_srl u7 _ _ _),
            exec_step_one u8 u9 _ _ (hf 16 (by decide) u8 hu8_pc) (ord_bne u8 _ _ _)]
        simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
          hcyc_cap 74 (by decide), hcyc_cap 75 (by decide), hcyc_cap 76 (by decide),
          hcyc_cap 77 (by decide), hcyc_cap 78 (by decide), hcyc_cap 79 (by decide),
          hcyc_cap 80 (by decide), hcyc_cap 81 (by decide), hcyc_cap 82 (by decide),
          hcyc_cap 83 (by decide)]


/-! ### `mark_prop_run` (`ch[1828..1841)`) -/

private theorem hcyc_cap_lem (j : Nat) (hj : j < 91) :
    instructionCycles (.base (unpackCapInstrs.getD j .EBREAK)) = 1 := by
  interval_cases j <;> rfl

private theorem mark_prop_step (s : MachineState) (ordered : List Index) (n fuel : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 255)
    (hpc : s.pc = wordPC 1831)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 n)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hv2n_val : s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * (2 * n))) = if markOf ordered (2 * n) then 1 else 0)
    (hv2n1_val : s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * (2 * n + 1))) = if markOf ordered (2 * n + 1) then 1 else 0) :
    ∃ t : MachineState,
      t.pc = (if n = 1 then wordPC 1841 else wordPC 1831) ∧
      t.getReg .x6 = BitVec.ofNat 64 (n - 1) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      t.mem = (s.setMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) (if markOf ordered n then 1 else 0)).mem ∧
      execute cimg (10 + fuel) s false =
        (do let z ← execute cimg fuel t false; pure (z.charge 10 0)) := by
  have h2n_lt : 2 * n < 512 := by omega
  have h2n1_lt : 2 * n + 1 < 512 := by omega
  have hvn := mark_addr_valid n (by omega)
  have hv2n := mark_addr_valid (2 * n) h2n_lt
  have hv2n1 := mark_addr_valid (2 * n + 1) h2n1_lt
  have hf : ∀ j < 10, ∀ u : MachineState, u.pc = wordPC (1831 + j) →
      fetch cimg u = some (.base (unpackCapInstrs.getD (3 + j) .EBREAK)) := fun j hj u upc =>
    fetch_unpackCapInstrs (3 + j) (by omega) u (by rw [upc]; congr 1; omega)
  obtain ⟨s1, hs1⟩ : ∃ x, x = execInstrBr s (.SLLI .x7 .x6 (BitVec.ofNat 6 4)) := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ x, x = execInstrBr s1 (.ADD .x7 .x26 .x7) := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ x, x = execInstrBr s2 (.LD .x28 .x7 (BitVec.ofNat 12 0)) := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ x, x = execInstrBr s3 (.LD .x29 .x7 (BitVec.ofNat 12 8)) := ⟨_, rfl⟩
  obtain ⟨s5, hs5⟩ : ∃ x, x = execInstrBr s4 (.OR .x28 .x28 .x29) := ⟨_, rfl⟩
  obtain ⟨s6, hs6⟩ : ∃ x, x = execInstrBr s5 (.SLLI .x7 .x6 (BitVec.ofNat 6 3)) := ⟨_, rfl⟩
  obtain ⟨s7, hs7⟩ : ∃ x, x = execInstrBr s6 (.ADD .x7 .x26 .x7) := ⟨_, rfl⟩
  obtain ⟨s8, hs8⟩ : ∃ x, x = execInstrBr s7 (.SD .x7 .x28 (BitVec.ofNat 12 0)) := ⟨_, rfl⟩
  obtain ⟨s9, hs9⟩ : ∃ x, x = execInstrBr s8 (.ADDI .x6 .x6 (BitVec.ofNat 12 4095)) := ⟨_, rfl⟩
  obtain ⟨s10, hs10⟩ : ∃ x, x = execInstrBr s9 (.BNE .x6 .x0 (BitVec.ofNat 13 8156)) := ⟨_, rfl⟩
  have p1 : s1.pc = wordPC 1832 := by rw [hs1]; dsimp only [execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 1833 := by rw [hs2]; dsimp only [execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 1834 := by rw [hs3]; dsimp only [execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  have p4 : s4.pc = wordPC 1835 := by rw [hs4]; dsimp only [execInstrBr]; rw [pc_setPC, p3, wordPC_add4]
  have p5 : s5.pc = wordPC 1836 := by rw [hs5]; dsimp only [execInstrBr]; rw [pc_setPC, p4, wordPC_add4]
  have p6 : s6.pc = wordPC 1837 := by rw [hs6]; dsimp only [execInstrBr]; rw [pc_setPC, p5, wordPC_add4]
  have p7 : s7.pc = wordPC 1838 := by rw [hs7]; dsimp only [execInstrBr]; rw [pc_setPC, p6, wordPC_add4]
  have p8 : s8.pc = wordPC 1839 := by rw [hs8]; dsimp only [execInstrBr]; rw [pc_setPC, p7, wordPC_add4]
  have p9 : s9.pc = wordPC 1840 := by rw [hs9]; dsimp only [execInstrBr]; rw [pc_setPC, p8, wordPC_add4]
  have h1m : s1.mem = s.mem := by rw [hs1]; dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
  have h2m : s2.mem = s.mem := by rw [hs2]; dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg, h1m]
  have h3m : s3.mem = s.mem := by rw [hs3]; dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg, h2m]
  have h4m : s4.mem = s.mem := by rw [hs4]; dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg, h3m]
  have h5m : s5.mem = s.mem := by rw [hs5]; dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg, h4m]
  have h6m : s6.mem = s.mem := by rw [hs6]; dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg, h5m]
  have h7m : s7.mem = s.mem := by rw [hs7]; dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg, h6m]
  have h7_1 : s1.getReg .x7 = BitVec.ofNat 64 (16 * n) := by
    rw [hs1]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hx6]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 4 % 2 ^ 6 = 4 by norm_num, Nat.shiftLeft_eq, show 2 ^ 4 = 16 by norm_num]
    omega
  have h26_1 : s1.getReg .x26 = BitVec.ofNat 64 MARK_BUF := by
    rw [hs1]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x7), hx26]
  have h7_2 : s2.getReg .x7 = BitVec.ofNat 64 (MARK_BUF + 8 * (2 * n)) := by
    rw [hs2]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h26_1, h7_1, ← BitVec.ofNat_add]
    congr 1; omega
  have h28_3 : s3.getReg .x28 = if markOf ordered (2 * n) then 1 else 0 := by
    rw [hs3]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h7_2, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
    unfold MachineState.getMem; rw [h2m]; exact hv2n_val
  have h7_3 : s3.getReg .x7 = BitVec.ofNat 64 (MARK_BUF + 8 * (2 * n)) := by
    rw [hs3]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x28), h7_2]
  have h29_4 : s4.getReg .x29 = if markOf ordered (2 * n + 1) then 1 else 0 := by
    rw [hs4]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), h7_3, se12_ofNat_lt 8 (by omega), ← BitVec.ofNat_add,
      show MARK_BUF + 8 * (2 * n) + 8 = MARK_BUF + 8 * (2 * n + 1) by omega]
    unfold MachineState.getMem; rw [h3m]; exact hv2n1_val
  have h28_4 : s4.getReg .x28 = if markOf ordered (2 * n) then 1 else 0 := by
    rw [hs4]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x29), h28_3]
  have h28_5 : s5.getReg .x28 = if markOf ordered n then 1 else 0 := by
    rw [hs5]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h28_4, h29_4, markOf_parent ordered n hn1 (by omega)]
    cases markOf ordered (2 * n) <;> cases markOf ordered (2 * n + 1) <;> decide
  have h6_1 : s1.getReg .x6 = BitVec.ofNat 64 n := by rw [hs1]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), hx6]
  have h6_2 : s2.getReg .x6 = BitVec.ofNat 64 n := by rw [hs2]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), h6_1]
  have h6_3 : s3.getReg .x6 = BitVec.ofNat 64 n := by rw [hs3]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x28), h6_2]
  have h6_4 : s4.getReg .x6 = BitVec.ofNat 64 n := by rw [hs4]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x29), h6_3]
  have h6_5 : s5.getReg .x6 = BitVec.ofNat 64 n := by rw [hs5]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x28), h6_4]
  have h6_6 : s6.getReg .x6 = BitVec.ofNat 64 n := by rw [hs6]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), h6_5]
  have h6_7 : s7.getReg .x6 = BitVec.ofNat 64 n := by rw [hs7]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), h6_6]
  have h6_8 : s8.getReg .x6 = BitVec.ofNat 64 n := by rw [hs8]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setMem, h6_7]
  have h6_9 : s9.getReg .x6 = BitVec.ofNat 64 (n - 1) := by
    rw [hs9]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), h6_8, se12_neg1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (2 ^ 64 - 1) % 2 ^ 64 = 2 ^ 64 - 1 by norm_num,
      Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
    omega
  have h26_2 : s2.getReg .x26 = BitVec.ofNat 64 MARK_BUF := by rw [hs2]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x7), h26_1]
  have h26_3 : s3.getReg .x26 = BitVec.ofNat 64 MARK_BUF := by rw [hs3]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x28), h26_2]
  have h26_4 : s4.getReg .x26 = BitVec.ofNat 64 MARK_BUF := by rw [hs4]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x29), h26_3]
  have h26_5 : s5.getReg .x26 = BitVec.ofNat 64 MARK_BUF := by rw [hs5]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x28), h26_4]
  have h26_6 : s6.getReg .x26 = BitVec.ofNat 64 MARK_BUF := by rw [hs6]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x7), h26_5]
  have h7_6 : s6.getReg .x7 = BitVec.ofNat 64 (8 * n) := by
    rw [hs6]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h6_5]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 3 % 2 ^ 6 = 3 by norm_num, Nat.shiftLeft_eq, show 2 ^ 3 = 8 by norm_num]
    omega
  have h7_7 : s7.getReg .x7 = BitVec.ofNat 64 (MARK_BUF + 8 * n) := by
    rw [hs7]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h26_6, h7_6, ← BitVec.ofNat_add]
  have h28_6 : s6.getReg .x28 = if markOf ordered n then 1 else 0 := by rw [hs6]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x7), h28_5]
  have h28_7 : s7.getReg .x28 = if markOf ordered n then 1 else 0 := by rw [hs7]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x7), h28_6]
  have h8m : s8.mem = (s.setMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) (if markOf ordered n then 1 else 0)).mem := by
    rw [hs8]; dsimp only [execInstrBr]; rw [mem_setPC, h7_7, se12_ofNat_lt 0 (by omega), BitVec.add_zero, h28_7]
    unfold MachineState.setMem; dsimp only; rw [h7m]
  have h9m : s9.mem = (s.setMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) (if markOf ordered n then 1 else 0)).mem := by
    rw [hs9]; dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg, h8m]
  have hstep10 : execute cimg (10 + fuel) s false =
      (do let z ← execute cimg fuel s10 false; pure (z.charge 10 0)) := by
    have r0 := exec_step_one s s1 _ (9 + fuel) (hf 0 (by decide) s hpc) (hs1 ▸ ord_slli s _ _ _)
    have r1 := exec_step_one s1 s2 _ (8 + fuel) (hf 1 (by decide) s1 p1) (hs2 ▸ ord_add s1 _ _ _)
    have r2 := exec_step_one s2 s3 _ (7 + fuel) (hf 2 (by decide) s2 p2)
      (hs3 ▸ ord_ld s2 _ _ _ (by rw [h7_2, se12_ofNat_lt 0 (by omega), BitVec.add_zero]; exact hv2n.2.1)
                            (by rw [h7_2, se12_ofNat_lt 0 (by omega), BitVec.add_zero]; omega))
    have r3 := exec_step_one s3 s4 _ (6 + fuel) (hf 3 (by decide) s3 p3)
      (hs4 ▸ ord_ld s3 _ _ _ (by rw [h7_3, se12_ofNat_lt 8 (by omega), ← BitVec.ofNat_add, show MARK_BUF + 8 * (2 * n) + 8 = MARK_BUF + 8 * (2 * n + 1) by omega]; exact hv2n1.2.1)
                            (by rw [h7_3, se12_ofNat_lt 8 (by omega), ← BitVec.ofNat_add, show MARK_BUF + 8 * (2 * n) + 8 = MARK_BUF + 8 * (2 * n + 1) by omega]; omega))
    have r4 := exec_step_one s4 s5 _ (5 + fuel) (hf 4 (by decide) s4 p4) (hs5 ▸ ord_or s4 _ _ _)
    have r5 := exec_step_one s5 s6 _ (4 + fuel) (hf 5 (by decide) s5 p5) (hs6 ▸ ord_slli s5 _ _ _)
    have r6 := exec_step_one s6 s7 _ (3 + fuel) (hf 6 (by decide) s6 p6) (hs7 ▸ ord_add s6 _ _ _)
    have r7 := exec_step_one s7 s8 _ (2 + fuel) (hf 7 (by decide) s7 p7)
      (hs8 ▸ ord_sd s7 _ _ _ (by rw [h7_7, se12_ofNat_lt 0 (by omega), BitVec.add_zero]; exact hvn.2.1)
                            (by rw [h7_7, se12_ofNat_lt 0 (by omega), BitVec.add_zero]; omega))
    have r8 := exec_step_one s8 s9 _ (1 + fuel) (hf 8 (by decide) s8 p8) (hs9 ▸ ord_addi s8 _ _ _)
    have r9 := exec_step_one s9 s10 _ fuel (hf 9 (by decide) s9 p9) (hs10 ▸ ord_bne s9 _ _ _)
    rw [show 10 + fuel = 1 + (9 + fuel) by omega, r0, show 9 + fuel = 1 + (8 + fuel) by omega, r1,
        show 8 + fuel = 1 + (7 + fuel) by omega, r2, show 7 + fuel = 1 + (6 + fuel) by omega, r3,
        show 6 + fuel = 1 + (5 + fuel) by omega, r4, show 5 + fuel = 1 + (4 + fuel) by omega, r5,
        show 4 + fuel = 1 + (3 + fuel) by omega, r6, show 3 + fuel = 1 + (2 + fuel) by omega, r7,
        show 2 + fuel = 1 + (1 + fuel) by omega, r8, show 1 + fuel = 1 + fuel by rfl, r9]
    simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
      hcyc_cap_lem 3 (by decide), hcyc_cap_lem 4 (by decide), hcyc_cap_lem 5 (by decide),
      hcyc_cap_lem 6 (by decide), hcyc_cap_lem 7 (by decide), hcyc_cap_lem 8 (by decide),
      hcyc_cap_lem 9 (by decide), hcyc_cap_lem 10 (by decide), hcyc_cap_lem 11 (by decide),
      hcyc_cap_lem 12 (by decide)]
  have h10_pc : s10.pc = (if n = 1 then wordPC 1841 else wordPC 1831) := by
    by_cases h1 : n = 1
    · rw [if_pos h1, hs10, bne_nt_eq _ _ _ _ (by rw [h6_9, h1]; rfl), pc_setPC, p9, wordPC_add4]
    · have hne : s9.getReg .x6 ≠ s9.getReg .x0 := by
        rw [h6_9, show s9.getReg .x0 = 0#64 from rfl]; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)] at this; change n - 1 = 0 at this; omega
      rw [if_neg h1, hs10, bne_t_eq _ _ _ _ hne, pc_setPC, p9]; exact se13_neg_40 1840 (by decide) (by norm_num)
  have h10_x6 : s10.getReg .x6 = BitVec.ofNat 64 (n - 1) := by
    by_cases hb : s9.getReg .x6 = s9.getReg .x0
    · rw [hs10, bne_nt_eq _ _ _ _ hb, getReg_setPC, h6_9]
    · rw [hs10, bne_t_eq _ _ _ _ hb, getReg_setPC, h6_9]
  have h10_m : s10.mem = (s.setMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) (if markOf ordered n then 1 else 0)).mem := by
    by_cases hb : s9.getReg .x6 = s9.getReg .x0
    · rw [hs10, bne_nt_eq _ _ _ _ hb, mem_setPC, h9m]
    · rw [hs10, bne_t_eq _ _ _ _ hb, mem_setPC, h9m]
  have h10_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s10.getReg r = s.getReg r := fun r h6 h7 h28 h29 => by
    have r1 : s1.getReg r = s.getReg r := by rw [hs1]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
    have r2 : s2.getReg r = s1.getReg r := by rw [hs2]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
    have r3 : s3.getReg r = s2.getReg r := by rw [hs3]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
    have r4 : s4.getReg r = s3.getReg r := by rw [hs4]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h29]
    have r5 : s5.getReg r = s4.getReg r := by rw [hs5]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
    have r6 : s6.getReg r = s5.getReg r := by rw [hs6]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
    have r7 : s7.getReg r = s6.getReg r := by rw [hs7]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
    have r8 : s8.getReg r = s7.getReg r := by rw [hs8]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setMem]
    have r9 : s9.getReg r = s8.getReg r := by rw [hs9]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6]
    have r10 : s10.getReg r = s9.getReg r := by
      by_cases hb : s9.getReg .x6 = s9.getReg .x0
      · rw [hs10, bne_nt_eq _ _ _ _ hb, getReg_setPC]
      · rw [hs10, bne_t_eq _ _ _ _ hb, getReg_setPC]
    exact r10.trans (r9.trans (r8.trans (r7.trans (r6.trans (r5.trans (r4.trans (r3.trans (r2.trans r1))))))))
  exact ⟨s10, h10_pc, h10_x6, h10_reg, h10_m, hstep10⟩

theorem mark_prop_loop (s : MachineState) (ordered : List Index) (m fuel : Nat)
    (hm1 : 1 ≤ m) (hm : m ≤ 255)
    (hpc : s.pc = wordPC 1831)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 m)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hhi : ∀ n, m < n → n < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0) :
    ∃ t : MachineState,
      t.pc = wordPC 1841 ∧
      (∀ n, 1 ≤ n → n < 512 →
        t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0) ∧
      (∀ a, (∀ n, 1 ≤ n → n ≤ m → a ≠ BitVec.ofNat 64 (MARK_BUF + 8 * n)) →
        t.getMem a = s.getMem a) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      execute cimg (10 * m + fuel) s false =
        (do let z ← execute cimg fuel t false; pure (z.charge (10 * m) 0)) := by
  induction m generalizing s fuel with
  | zero => omega
  | succ m' ih =>
    have hstep := mark_prop_step s ordered (m' + 1) (10 * m' + fuel) (by omega) hm hpc hx6 hx26
      (hhi (2 * (m' + 1)) (by omega) (by omega))
      (hhi (2 * (m' + 1) + 1) (by omega) (by omega))
    obtain ⟨u, upc, ux6, ureg, umem, urun⟩ := hstep
    have hmark_u : ∀ k, m' < k → k < 512 →
        u.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * k)) = if markOf ordered k then 1 else 0 := fun k hk1 hk2 => by
      by_cases hke : k = m' + 1
      · subst hke; change u.mem _ = _; rw [umem]; exact getMem_setMem_self s _ _
      · have hne : BitVec.ofNat 64 (MARK_BUF + 8 * k) ≠ BitVec.ofNat 64 (MARK_BUF + 8 * (m' + 1)) := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold MARK_BUF; omega),
              Nat.mod_eq_of_lt (by unfold MARK_BUF; omega)] at this
          omega
        change u.mem _ = _; rw [umem]; exact (MachineState.getMem_setMem_ne hne).trans (hhi k (by omega) hk2)
    cases m' with
    | zero =>
      refine ⟨u, by simpa using upc, fun k hk1 hk2 => hmark_u k (by omega) hk2, fun a ha => ?_, ureg, ?_⟩
      · change u.mem _ = _; rw [umem]; exact MachineState.getMem_setMem_ne (ha 1 (le_refl 1) (le_refl 1))
      · simpa only [Nat.zero_add, Nat.mul_zero, Nat.mul_one] using urun
    | succ m'' =>
      have hne1 : m'' + 1 + 1 ≠ 1 := by omega
      obtain ⟨t, tpc, tmark, tfr, treg, trun⟩ :=
        ih u fuel (by omega) (by omega) (by simpa [hne1] using upc) ux6
          ((ureg .x26 (by decide) (by decide) (by decide) (by decide)).trans hx26) hmark_u
      refine ⟨t, tpc, tmark, fun a ha => ?_, fun r h6 h7 h28 h29 => (treg r h6 h7 h28 h29).trans (ureg r h6 h7 h28 h29), ?_⟩
      · rw [tfr a (fun k hk1 hk2 => ha k hk1 (by omega))]
        change u.mem _ = _; rw [umem]; exact MachineState.getMem_setMem_ne (ha (m'' + 2) (by omega) (le_refl _))
      · rw [show 10 * (m'' + 1 + 1) + fuel = 10 + (10 * (m'' + 1) + fuel) by omega, urun, trun]
        simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
        congr 1; funext z; cases z; simp [Execution.charge]; omega


/-! ### `cap_read_node`, `cap_pass_loop`, and `unpack_cap_run` (`ch[1828..1919)`) -/

def capNodeBits (streamBytes : List Byte) (bitPos w : Nat) : List Bool :=
  (unpackBytesLE streamBytes).drop bitPos |>.take w

theorem read_bits_call_spec (s : MachineState) (streamBase bitPos w proofBase proofLen callPC retIdx : Nat)
    (streamBytes : List Byte) (jalImm : Nat)
    (hf_addi : fetch cimg s = some (.base (.ADDI .x14 .x0 (BitVec.ofNat 12 w))))
    (hf_jal : ∀ u : MachineState, u.pc = wordPC (callPC + 1) →
      fetch cimg u = some (.base (.JAL .x1 (BitVec.ofNat 21 jalImm))))
    (hjal_tgt : wordPC (callPC + 1) + signExtend21 (BitVec.ofNat 21 jalImm) = wordPC 1224)
    (hpc : s.pc = wordPC callPC)
    (hret_eq : retIdx = callPC + 2)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hxs : s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
    (hxb : s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 bitPos)
    (hstream_end : proofBase + proofLen = streamBase + streamBytes.length)
    (hbytes : ∀ k < streamBytes.length, s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0)
    (hw1 : 1 ≤ w) (hw64 : w ≤ 64)
    (hs_ge : STATE_BUF + 24 ≤ streamBase)
    (hbw_lt : bitPos + w + 7 < 2 ^ 64)
    (hend_fit : proofBase + proofLen + 8 ≤ MEM_CAP)
    (hret_fit : 4096 + 4 * retIdx < 2 ^ 64)
    (fuel : Nat) :
    (¬ (bitPos + w ≤ 8 * streamBytes.length) →
      ∃ z : Execution, execute cimg (72 + fuel) s false = pure z ∧
        z.exit = .failure ∧ z.cycles = 15 ∧ z.oracleCalls = 0) ∧
    (bitPos + w ≤ 8 * streamBytes.length →
      ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 72 ∧
        t.pc = wordPC retIdx ∧
        t.getReg .x31 = BitVec.ofNat 64 (natOfBits (capNodeBits streamBytes bitPos w)) ∧
        (∀ r, r ≠ .x1 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 →
              r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
        (∀ a, t.getMem a = (s.setMem (BitVec.ofNat 64 (STATE_BUF + 16)) (BitVec.ofNat 64 (bitPos + w))).getMem a) ∧
        execute cimg (72 + fuel) s false =
          (do let z ← execute cimg (fuel + (72 - cyc)) t false; pure (z.charge cyc 0))) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  let s1 := execInstrBr s (.ADDI .x14 .x0 (BitVec.ofNat 12 w))
  let s2 := execInstrBr s1 (.JAL .x1 (BitVec.ofNat 21 jalImm))
  have hp1 : s1.pc = wordPC (callPC + 1) := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have hp2 : s2.pc = wordPC 1224 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, hp1]; exact hjal_tgt
  have h2_x1 : s2.getReg .x1 = wordPC retIdx := by
    dsimp only [s2, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x1 ≠ .x0), hp1, wordPC_add4, hret_eq]
  have h2_x14 : s2.getReg .x14 = BitVec.ofNat 64 w := by
    dsimp only [s2, s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x14 ≠ .x1),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x14 ≠ .x0),
        se12_ofNat_lt w (by omega), show s.getReg .x0 = 0#64 from rfl, BitVec.zero_add]
  have h2_reg : ∀ r, r ≠ .x1 → r ≠ .x14 → s2.getReg r = s.getReg r := fun r h1 h14 => by
    dsimp only [s2, s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h1, getReg_setPC, getReg_setReg_ne _ _ _ _ h14]
  have h2_mem : s2.mem = s.mem := rfl
  have h2_x15 := (h2_reg .x15 (by decide) (by decide)).trans hx15
  have h2_x17 := (h2_reg .x17 (by decide) (by decide)).trans hx17
  have h2_xs : s2.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase := by
    simp only [MachineState.getMem, h2_mem]; exact hxs
  have h2_xb : s2.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 bitPos := by
    simp only [MachineState.getMem, h2_mem]; exact hxb
  have hpre2 : ∀ f, execute cimg (2 + f) s false =
      (do let z ← execute cimg f s2 false; pure (z.charge 2 0)) := fun f => by
    have r0 := exec_step_one s s1 _ (1 + f) hf_addi (ord_addi s _ _ _)
    have r1 := exec_step_one s1 s2 _ f (hf_jal s1 hp1) (ord_jal s1 _ _)
    rw [show 2 + f = 1 + (1 + f) by omega, r0, show 1 + f = 1 + f by rfl, r1]
    simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
    have c0 : instructionCycles (.base (.ADDI .x14 .x0 (BitVec.ofNat 12 w))) = 1 := rfl
    have c1 : instructionCycles (.base (.JAL .x1 (BitVec.ofNat 21 jalImm))) = 1 := rfl
    rw [c0, c1]
  constructor
  · intro hfail_bits
    have hfail_bytes : proofBase + proofLen < streamBase + (bitPos + w + 7) / 8 := by omega
    obtain ⟨zf, hzf, hze, hzc, hzo⟩ :=
      read_bits_fail_run s2 streamBase bitPos w proofBase proofLen hp2 h2_x14 h2_x15 h2_x17 h2_xs h2_xb
        hbw_lt (by omega) (by omega) (by omega) hfail_bytes (57 + fuel)
    refine ⟨zf.charge 2 0, ?_, hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
    rw [show 72 + fuel = 2 + (13 + (57 + fuel)) by omega, hpre2 _, hzf]
    simp only [pure_bind]
  · intro hok_bits
    have hok_bytes : streamBase + (bitPos + w + 7) / 8 ≤ proofBase + proofLen := by omega
    obtain ⟨t, cyc, hcyc, tpc, tx31, treg, tmem, trun⟩ :=
      read_bits_ok_run s2 streamBase bitPos w proofBase proofLen retIdx hp2 h2_x1 h2_x14 h2_x15 h2_x17 h2_xs h2_xb
        hw1 hw64 hs_ge hbw_lt hend_fit hok_bytes hret_fit
    refine ⟨t, 2 + cyc, by omega, tpc, ?_, ?_, ?_, ?_⟩
    · rw [tx31]
      apply BitVec.eq_of_toNat_eq
      rw [readBitsWord_eq_natOfBits s2 streamBase bitPos w streamBytes hw1 hw64
            (by rw [h2_x15, h2_x17, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hstream_end])
            hok_bits
            (fun k hk => by simp only [MachineState.getByte, MachineState.getMem, h2_mem]; exact hbytes k hk),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (natOfBits_lt _) (Nat.pow_le_pow_right (by norm_num) (by unfold capNodeBits; rw [List.length_take]; omega)))]
      unfold capNodeBits; rfl
    · intro r h1 h7 h10 h12 h14 h28 h29 h30 h31
      exact (treg r h7 h10 h12 h28 h29 h30 h31).trans (h2_reg r h1 h14)
    · intro a; rw [tmem a]; simp only [MachineState.getMem, MachineState.setMem, h2_mem]
    · rw [show 72 + fuel = 2 + (70 + fuel) by omega, hpre2 _, trun fuel]
      simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
        show fuel + (70 - cyc) = fuel + (72 - (2 + cyc)) by omega]

theorem se21_cap_rb (off : Nat) (imm : Nat) (hoff : 1224 ≤ 1828 + off) (hsum : 4 * (1828 + off) + imm = 4 * 1224 + 2097152)
    (hlt : imm < 2 ^ 21) (hge : 2 ^ 21 ≤ 2 * imm) :
    wordPC (1828 + off) + signExtend21 (BitVec.ofNat 21 imm) = wordPC 1224 := by
  have hval : signExtend21 (BitVec.ofNat 21 imm) = BitVec.ofNat 64 (2 ^ 64 - (2097152 - imm)) := by
    unfold signExtend21; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 21 imm).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hge
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  rw [hval]; unfold wordPC; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4096 + 4 * (1828 + off) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - (2097152 - imm) < 2 ^ 64),
      show (4096 + 4 * 1224) % 2 ^ 64 = 4096 + 4 * 1224 by norm_num]
  omega

/-- Single cap node read (`12` instrs: 4× `ADDI x14, w; JAL x1, 1224; SD x31, 8*kw(x20)`). -/
theorem cap_read_node (s : MachineState) (pass2 : Bool) (n streamBase bitPos proofBase proofLen : Nat)
    (streamBytes : List Byte) (fuel : Nat)
    (hn_lo : if pass2 then 2 ≤ n else 256 ≤ n) (hn_hi : if pass2 then n < 256 else n < 512)
    (hpc : s.pc = wordPC (if pass2 then 1881 else 1854))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (NODE_BUF + 32 * n))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hxs : s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
    (hxb : s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 bitPos)
    (hstream_end : proofBase + proofLen = streamBase + streamBytes.length)
    (hbytes : ∀ k < streamBytes.length, s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0)
    (hs_ge : STATE_BUF + 24 ≤ streamBase)
    (hend_fit : proofBase + proofLen + 8 ≤ MEM_CAP)
    (hbp_le : bitPos ≤ 8 * streamBytes.length) :
    let nodeW := if pass2 then 238 else 229
    let tailW := if pass2 then 46 else 37
    (¬ (bitPos + nodeW ≤ 8 * streamBytes.length) →
      ∃ z : Execution, execute cimg (292 + fuel) s false = pure z ∧
        z.exit = .failure ∧ z.cycles ≤ 292 ∧ z.oracleCalls = 0) ∧
    (bitPos + nodeW ≤ 8 * streamBytes.length →
      ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 292 ∧
        t.pc = wordPC (if pass2 then 1893 else 1866) ∧
        readBuf32 t (NODE_BUF + 32 * n) = BitVec.ofNat 256 (natOfBits (capNodeBits streamBytes bitPos nodeW)) ∧
        t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (bitPos + nodeW) ∧
        (∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 16) →
              a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n) →
              a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8) →
              a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 16) →
              a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 24) →
              t.getMem a = s.getMem a) ∧
        (∀ r, r ≠ .x1 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 →
              r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
        execute cimg (292 + fuel) s false =
          (do let z ← execute cimg (fuel + (292 - cyc)) t false; pure (z.charge cyc 0))) := by
  intro nodeW tailW
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hn512 : n < 512 := by cases pass2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hn_hi <;> omega
  have hnv := node_addr_valid n hn512
  have hcall_one : ∀ (st : MachineState) (kw bpos f : Nat),
      kw < 4 → bpos + (if kw = 3 then tailW else 64) + 7 < 2 ^ 64 →
      let w := if kw = 3 then tailW else 64
      st.pc = wordPC ((if pass2 then 1881 else 1854) + 3 * kw) →
      st.getReg .x20 = BitVec.ofNat 64 (NODE_BUF + 32 * n) →
      st.getReg .x15 = BitVec.ofNat 64 proofBase →
      st.getReg .x17 = BitVec.ofNat 64 proofLen →
      st.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase →
      st.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 bpos →
      (∀ k < streamBytes.length, st.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0) →
      (¬ (bpos + w ≤ 8 * streamBytes.length) →
        ∃ z : Execution, execute cimg (73 + f) st false = pure z ∧
          z.exit = .failure ∧ z.cycles = 15 ∧ z.oracleCalls = 0) ∧
      (bpos + w ≤ 8 * streamBytes.length →
        ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 73 ∧
          t.pc = wordPC ((if pass2 then 1881 else 1854) + 3 * kw + 3) ∧
          t.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw)) =
            BitVec.ofNat 64 (natOfBits (capNodeBits streamBytes bpos w)) ∧
          t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (bpos + w) ∧
          (∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 16) →
                a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw) → t.getMem a = st.getMem a) ∧
          (∀ r, r ≠ .x1 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 →
                r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = st.getReg r) ∧
          execute cimg (73 + f) st false =
            (do let z ← execute cimg (f + (73 - cyc)) t false; pure (z.charge cyc 0))) := by
    intro st kw bpos f hkw hbw_lt w stpc hx20' hx15' hx17' hxs' hxb' hb'
    have hw1 : 1 ≤ w := by dsimp only [w, tailW]; cases pass2 <;> interval_cases kw <;> decide
    have hw64 : w ≤ 64 := by dsimp only [w, tailW]; cases pass2 <;> interval_cases kw <;> decide
    let off0 := (if pass2 then 53 else 26) + 3 * kw
    let hjal_imm : Nat := (if pass2 then 2094520 else 2094628) - 12 * kw
    have hfa : fetch cimg st = some (.base (.ADDI .x14 .x0 (BitVec.ofNat 12 w))) := by
      have hf := fetch_unpackCapInstrs off0 (by cases pass2 <;> simp only [off0, ↓reduceIte, Bool.false_eq_true] <;> omega) st (by rw [stpc]; cases pass2 <;> simp only [off0, ↓reduceIte, Bool.false_eq_true] <;> congr 1 <;> omega)
      have hget : unpackCapInstrs.getD off0 .EBREAK = .ADDI .x14 .x0 (BitVec.ofNat 12 w) := by
        have hk : kw = 0 ∨ kw = 1 ∨ kw = 2 ∨ kw = 3 := by omega
        cases pass2 <;> rcases hk with rfl|rfl|rfl|rfl <;> rfl
      rwa [hget] at hf
    have hfj : ∀ u : MachineState, u.pc = wordPC ((if pass2 then 1881 else 1854) + 3 * kw + 1) →
        fetch cimg u = some (.base (.JAL .x1 (BitVec.ofNat 21 hjal_imm))) := by
      intro u upc
      have hf := fetch_unpackCapInstrs (off0 + 1) (by cases pass2 <;> simp only [off0, ↓reduceIte, Bool.false_eq_true] <;> omega) u (by rw [upc]; cases pass2 <;> simp only [off0, ↓reduceIte, Bool.false_eq_true] <;> congr 1 <;> omega)
      have hget : unpackCapInstrs.getD (off0 + 1) .EBREAK = .JAL .x1 (BitVec.ofNat 21 hjal_imm) := by
        have hk : kw = 0 ∨ kw = 1 ∨ kw = 2 ∨ kw = 3 := by omega
        cases pass2 <;> rcases hk with rfl|rfl|rfl|rfl <;> rfl
      rwa [hget] at hf
    have hjtgt := se21_cap_rb (off0 + 1) hjal_imm (by cases pass2 <;> simp only [off0, ↓reduceIte, Bool.false_eq_true] <;> omega)
      (by have hk : kw = 0 ∨ kw = 1 ∨ kw = 2 ∨ kw = 3 := by omega
          cases pass2 <;> rcases hk with rfl|rfl|rfl|rfl <;> decide)
      (by have hk : kw = 0 ∨ kw = 1 ∨ kw = 2 ∨ kw = 3 := by omega
          cases pass2 <;> rcases hk with rfl|rfl|rfl|rfl <;> decide)
      (by have hk : kw = 0 ∨ kw = 1 ∨ kw = 2 ∨ kw = 3 := by omega
          cases pass2 <;> rcases hk with rfl|rfl|rfl|rfl <;> decide)
    have hjtgt' : wordPC ((if pass2 then 1881 else 1854) + 3 * kw + 1) + signExtend21 (BitVec.ofNat 21 hjal_imm) = wordPC 1224 := by
      convert hjtgt using 2; cases pass2 <;> simp only [off0, ↓reduceIte, Bool.false_eq_true] <;> congr 1 <;> omega
    have hr := read_bits_call_spec st streamBase bpos w proofBase proofLen
      ((if pass2 then 1881 else 1854) + 3 * kw) ((if pass2 then 1881 else 1854) + 3 * kw + 2)
      streamBytes hjal_imm hfa hfj hjtgt' stpc rfl hx15' hx17' hxs' hxb'
      hstream_end hb' hw1 hw64 hs_ge hbw_lt hend_fit (by cases pass2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega) (1 + f)
    constructor
    · intro hfail
      obtain ⟨z, hz, hze, hzc, hzo⟩ := hr.1 hfail
      exact ⟨z, by rw [show 73 + f = 72 + (1 + f) by omega]; exact hz, hze, hzc, hzo⟩
    · intro hok
      obtain ⟨m, cm, hcm, mpc, mx31, mreg, mmem, mrun⟩ := hr.2 hok
      let t := execInstrBr m (.SD .x20 .x31 (BitVec.ofNat 12 (8 * kw)))
      have hsd_f : fetch cimg m = some (.base (.SD .x20 .x31 (BitVec.ofNat 12 (8 * kw)))) := by
        have hf := fetch_unpackCapInstrs (off0 + 2) (by cases pass2 <;> simp only [off0, ↓reduceIte, Bool.false_eq_true] <;> omega) m (by rw [mpc]; cases pass2 <;> simp only [off0, ↓reduceIte, Bool.false_eq_true] <;> congr 1 <;> omega)
        have hget : unpackCapInstrs.getD (off0 + 2) .EBREAK = .SD .x20 .x31 (BitVec.ofNat 12 (8 * kw)) := by
          have hk : kw = 0 ∨ kw = 1 ∨ kw = 2 ∨ kw = 3 := by omega
          cases pass2 <;> rcases hk with rfl|rfl|rfl|rfl <;> rfl
        rwa [hget] at hf
      have hm20 : m.getReg .x20 = BitVec.ofNat 64 (NODE_BUF + 32 * n) :=
        (mreg .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20'
      have haddr : m.getReg .x20 + signExtend12 (BitVec.ofNat 12 (8 * kw)) =
          BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw) := by
        rw [hm20, se12_ofNat_lt (8 * kw) (by omega), ← BitVec.ofNat_add]
      have hato : (m.getReg .x20 + signExtend12 (BitVec.ofNat 12 (8 * kw))).toNat = NODE_BUF + 32 * n + 8 * kw := by
        rw [haddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)]
      have hne_sb : BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold NODE_BUF; omega),
            Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num)] at this
        unfold NODE_BUF STATE_BUF at this; omega
      refine ⟨t, cm + 1, by omega, by dsimp only [t, execInstrBr]; rw [pc_setPC, mpc, wordPC_add4],
        ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [t, execInstrBr]; rw [getMem_setPC_eq, haddr, getMem_setMem_self, mx31]
      · dsimp only [t, execInstrBr]; rw [getMem_setPC_eq, haddr, MachineState.getMem_setMem_ne hne_sb.symm, mmem, getMem_setMem_self]
      · intro a ha1 ha2; dsimp only [t, execInstrBr]
        rw [getMem_setPC_eq, haddr, MachineState.getMem_setMem_ne ha2, mmem, MachineState.getMem_setMem_ne ha1]
      · intro r h1 h7 h10 h12 h14 h28 h29 h30 h31
        dsimp only [t, execInstrBr]; rw [getReg_setPC_eq, getReg_setMem_eq]
        exact mreg r h1 h7 h10 h12 h14 h28 h29 h30 h31
      · rw [show 73 + f = 72 + (1 + f) by omega, mrun,
            show 1 + f + (72 - cm) = 1 + (f + (73 - (cm + 1))) by omega,
            exec_step_one m t _ _ hsd_f (ord_sd m _ _ _ (by rw [hato]; unfold NODE_BUF; omega) (by rw [hato]; unfold NODE_BUF; omega))]
        simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
        have hcsd : instructionCycles (.base (.SD .x20 .x31 (BitVec.ofNat 12 (8 * kw)))) = 1 := rfl
        rw [hcsd]
  have hbyte_disj : ∀ (st1 st2 : MachineState) (kw : Nat), kw < 4 →
      (∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 16) → a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw) → st2.getMem a = st1.getMem a) →
      (∀ k < streamBytes.length, st1.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0) →
      (∀ k < streamBytes.length, st2.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0) := by
    intro st1 st2 kw hkw hm hb k hk
    have hklt : streamBase + k < 2 ^ 64 := by omega
    have hne1 : alignToDword (BitVec.ofNat 64 (streamBase + k)) ≠ BitVec.ofNat 64 (STATE_BUF + 16) :=
      alignToDword_ne_of_ge (streamBase + k) (STATE_BUF + 16) hklt (by omega) (by unfold STATE_BUF; norm_num)
    have hne2 : alignToDword (BitVec.ofNat 64 (streamBase + k)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw) :=
      alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * n + 8 * kw) hklt
        (by unfold NODE_BUF STATE_BUF at *; omega) (by unfold NODE_BUF; omega)
    have : st2.getByte (BitVec.ofNat 64 (streamBase + k)) = st1.getByte (BitVec.ofNat 64 (streamBase + k)) := by
      unfold MachineState.getByte; rw [hm _ hne1 hne2]
    exact this.trans (hb k hk)
  have hne_sb_xs : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num),
        Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num)] at this; omega
  have hne_nd_xs : ∀ kw < 4, BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw) := by
    intro kw hkw heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num),
        Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this; unfold STATE_BUF NODE_BUF at this; omega
  have hne_nd_sb : ∀ kw < 4, BitVec.ofNat 64 (STATE_BUF + 16) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw) := by
    intro kw hkw heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num),
        Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this; unfold STATE_BUF NODE_BUF at this; omega
  have hne_nd_nd : ∀ j k, j < 4 → k < 4 → j ≠ k →
      BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * j) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * k) := by
    intro j k hj hk hne heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold NODE_BUF; omega),
        Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this; omega
  have hbw_all : bitPos + 238 + 7 < 2 ^ 64 := by omega
  have hbw0 : bitPos + 64 + 7 < 2 ^ 64 := by omega
  have hbw1 : bitPos + 64 + 64 + 7 < 2 ^ 64 := by omega
  have hbw2 : bitPos + 128 + 64 + 7 < 2 ^ 64 := by omega
  constructor
  · intro hfail
    by_cases h0 : bitPos + 64 ≤ 8 * streamBytes.length
    · obtain ⟨t1, c1, hc1, pc1, _, xb1, m1, r1, run1⟩ :=
        (hcall_one s 0 bitPos (219 + fuel) (by decide) hbw0 hpc hx20 hx15 hx17 hxs hxb hbytes).2 h0
      have xs1 := (m1 _ hne_sb_xs (hne_nd_xs 0 (by decide))).trans hxs
      have b1 := hbyte_disj s t1 0 (by decide) m1 hbytes
      have rr1 : ∀ r, r = .x20 ∨ r = .x15 ∨ r = .x17 → t1.getReg r = s.getReg r := by
        intro r hr; rcases hr with rfl|rfl|rfl <;> exact r1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      by_cases h1 : bitPos + 128 ≤ 8 * streamBytes.length
      · obtain ⟨t2, c2, hc2, pc2, _, xb2, m2, r2, run2⟩ :=
          (hcall_one t1 1 (bitPos + 64) (146 + fuel + (73 - c1)) (by decide) (by simp only [show (1 : Nat) ≠ 3 by decide, ↓reduceIte]; omega) pc1
            ((rr1 .x20 (by simp)).trans hx20) ((rr1 .x15 (by simp)).trans hx15) ((rr1 .x17 (by simp)).trans hx17)
            xs1 xb1 b1).2 h1
        have xs2 := (m2 _ hne_sb_xs (hne_nd_xs 1 (by decide))).trans xs1
        have b2 := hbyte_disj t1 t2 1 (by decide) m2 b1
        have rr2 : ∀ r, r = .x20 ∨ r = .x15 ∨ r = .x17 → t2.getReg r = s.getReg r := by
          intro r hr; rcases hr with rfl|rfl|rfl
          · exact (r2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rr1 _ (Or.inl rfl))
          · exact (r2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rr1 _ (Or.inr (Or.inl rfl)))
          · exact (r2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rr1 _ (Or.inr (Or.inr rfl)))
        by_cases h2 : bitPos + 192 ≤ 8 * streamBytes.length
        · obtain ⟨t3, c3, hc3, pc3, _, xb3, m3, r3, run3⟩ :=
            (hcall_one t2 2 (bitPos + 128) (73 + fuel + (73 - c1) + (73 - c2)) (by decide) (by simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte]; omega) pc2
              ((rr2 .x20 (by simp)).trans hx20) ((rr2 .x15 (by simp)).trans hx15) ((rr2 .x17 (by simp)).trans hx17)
              xs2 xb2 b2).2 h2
          have xs3 := (m3 _ hne_sb_xs (hne_nd_xs 2 (by decide))).trans xs2
          have b3 := hbyte_disj t2 t3 2 (by decide) m3 b2
          have rr3 : ∀ r, r = .x20 ∨ r = .x15 ∨ r = .x17 → t3.getReg r = s.getReg r := by
            intro r hr; rcases hr with rfl|rfl|rfl
            · exact (r3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rr2 _ (Or.inl rfl))
            · exact (r3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rr2 _ (Or.inr (Or.inl rfl)))
            · exact (r3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rr2 _ (Or.inr (Or.inr rfl)))
          have h3 : ¬ (bitPos + 192 + tailW ≤ 8 * streamBytes.length) := by
            dsimp only [nodeW, tailW] at hfail ⊢; cases pass2 <;> simp at hfail ⊢ <;> omega
          obtain ⟨z, hz, hze, hzc, hzo⟩ :=
            (hcall_one t3 3 (bitPos + 192) (fuel + (73 - c1) + (73 - c2) + (73 - c3)) (by decide) (by cases pass2 <;> simp only [tailW, ↓reduceIte, Bool.false_eq_true] <;> omega) pc3
              ((rr3 .x20 (by simp)).trans hx20) ((rr3 .x15 (by simp)).trans hx15) ((rr3 .x17 (by simp)).trans hx17)
              xs3 xb3 b3).1 h3
          refine ⟨z.charge (c1 + c2 + c3) 0, ?_, hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
          rw [show 292 + fuel = 73 + (219 + fuel) by omega, run1,
              show 219 + fuel + (73 - c1) = 73 + (146 + fuel + (73 - c1)) by omega, run2,
              show 146 + fuel + (73 - c1) + (73 - c2) = 73 + (73 + fuel + (73 - c1) + (73 - c2)) by omega, run3,
              show 73 + fuel + (73 - c1) + (73 - c2) + (73 - c3) = 73 + (fuel + (73 - c1) + (73 - c2) + (73 - c3)) by omega, hz]
          simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
          cases z; simp [Execution.charge]; omega
        · obtain ⟨z, hz, hze, hzc, hzo⟩ :=
            (hcall_one t2 2 (bitPos + 128) (73 + fuel + (73 - c1) + (73 - c2)) (by decide) (by simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte]; omega) pc2
              ((rr2 .x20 (by simp)).trans hx20) ((rr2 .x15 (by simp)).trans hx15) ((rr2 .x17 (by simp)).trans hx17)
              xs2 xb2 b2).1 (by simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte]; omega)
          refine ⟨z.charge (c1 + c2) 0, ?_, hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
          rw [show 292 + fuel = 73 + (219 + fuel) by omega, run1,
              show 219 + fuel + (73 - c1) = 73 + (146 + fuel + (73 - c1)) by omega, run2,
              show 146 + fuel + (73 - c1) + (73 - c2) = 73 + (73 + fuel + (73 - c1) + (73 - c2)) by omega, hz]
          simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
      · obtain ⟨z, hz, hze, hzc, hzo⟩ :=
          (hcall_one t1 1 (bitPos + 64) (146 + fuel + (73 - c1)) (by decide) (by simp only [show (1 : Nat) ≠ 3 by decide, ↓reduceIte]; omega) pc1
            ((rr1 .x20 (by simp)).trans hx20) ((rr1 .x15 (by simp)).trans hx15) ((rr1 .x17 (by simp)).trans hx17)
            xs1 xb1 b1).1 (by simp only [show (1 : Nat) ≠ 3 by decide, ↓reduceIte]; omega)
        refine ⟨z.charge c1 0, ?_, hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
        rw [show 292 + fuel = 73 + (219 + fuel) by omega, run1,
            show 219 + fuel + (73 - c1) = 73 + (146 + fuel + (73 - c1)) by omega, hz]
        simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
    · obtain ⟨z, hz, hze, hzc, hzo⟩ :=
        (hcall_one s 0 bitPos (219 + fuel) (by decide) hbw0 hpc hx20 hx15 hx17 hxs hxb hbytes).1 h0
      exact ⟨z, by rw [show 292 + fuel = 73 + (219 + fuel) by omega]; exact hz, hze, by omega, hzo⟩
  · intro hok
    have h0 : bitPos + 64 ≤ 8 * streamBytes.length := by cases pass2 <;> simp only [nodeW, ↓reduceIte, Bool.false_eq_true] at hok <;> omega
    have h1 : bitPos + 128 ≤ 8 * streamBytes.length := by cases pass2 <;> simp only [nodeW, ↓reduceIte, Bool.false_eq_true] at hok <;> omega
    have h2 : bitPos + 192 ≤ 8 * streamBytes.length := by cases pass2 <;> simp only [nodeW, ↓reduceIte, Bool.false_eq_true] at hok <;> omega
    have h3 : bitPos + 192 + tailW ≤ 8 * streamBytes.length := by cases pass2 <;> simp only [nodeW, tailW, ↓reduceIte, Bool.false_eq_true] at hok ⊢ <;> omega
    obtain ⟨t1, c1, hc1, pc1, d0, xb1, m1, r1, run1⟩ :=
      (hcall_one s 0 bitPos (219 + fuel) (by decide) hbw0 hpc hx20 hx15 hx17 hxs hxb hbytes).2 h0
    have xs1 := (m1 _ hne_sb_xs (hne_nd_xs 0 (by decide))).trans hxs
    have b1 := hbyte_disj s t1 0 (by decide) m1 hbytes
    have rr1 : ∀ r, r = .x20 ∨ r = .x15 ∨ r = .x17 → t1.getReg r = s.getReg r := fun r hr => by
      rcases hr with rfl|rfl|rfl <;> exact r1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨t2, c2, hc2, pc2, d1, xb2, m2, r2, run2⟩ :=
      (hcall_one t1 1 (bitPos + 64) (146 + fuel + (73 - c1)) (by decide) (by simp only [show (1 : Nat) ≠ 3 by decide, ↓reduceIte]; omega) pc1
        ((rr1 .x20 (by simp)).trans hx20) ((rr1 .x15 (by simp)).trans hx15) ((rr1 .x17 (by simp)).trans hx17)
        xs1 xb1 b1).2 h1
    have xs2 := (m2 _ hne_sb_xs (hne_nd_xs 1 (by decide))).trans xs1
    have b2 := hbyte_disj t1 t2 1 (by decide) m2 b1
    have rr2 : ∀ r, r = .x20 ∨ r = .x15 ∨ r = .x17 → t2.getReg r = s.getReg r := fun r hr => by
      rcases hr with rfl|rfl|rfl
      · exact (r2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rr1 _ (Or.inl rfl))
      · exact (r2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rr1 _ (Or.inr (Or.inl rfl)))
      · exact (r2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rr1 _ (Or.inr (Or.inr rfl)))
    obtain ⟨t3, c3, hc3, pc3, d2, xb3, m3, r3, run3⟩ :=
      (hcall_one t2 2 (bitPos + 128) (73 + fuel + (73 - c1) + (73 - c2)) (by decide) (by simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte]; omega) pc2
        ((rr2 .x20 (by simp)).trans hx20) ((rr2 .x15 (by simp)).trans hx15) ((rr2 .x17 (by simp)).trans hx17)
        xs2 xb2 b2).2 h2
    have xs3 := (m3 _ hne_sb_xs (hne_nd_xs 2 (by decide))).trans xs2
    have b3 := hbyte_disj t2 t3 2 (by decide) m3 b2
    have rr3 : ∀ r, r = .x20 ∨ r = .x15 ∨ r = .x17 → t3.getReg r = s.getReg r := fun r hr => by
      rcases hr with rfl|rfl|rfl
      · exact (r3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rr2 _ (Or.inl rfl))
      · exact (r3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rr2 _ (Or.inr (Or.inl rfl)))
      · exact (r3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rr2 _ (Or.inr (Or.inr rfl)))
    obtain ⟨t4, c4, hc4, pc4, d3, xb4, m4, r4, run4⟩ :=
      (hcall_one t3 3 (bitPos + 192) (fuel + (73 - c1) + (73 - c2) + (73 - c3)) (by decide) (by cases pass2 <;> simp only [tailW, ↓reduceIte, Bool.false_eq_true] <;> omega) pc3
        ((rr3 .x20 (by simp)).trans hx20) ((rr3 .x15 (by simp)).trans hx15) ((rr3 .x17 (by simp)).trans hx17)
        xs3 xb3 b3).2 h3
    have hbits_len : (capNodeBits streamBytes bitPos nodeW).length = nodeW := by
      unfold capNodeBits; rw [List.length_take, List.length_drop, unpackBytesLE_length]; omega
    have hdw0 : t4.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * n)) =
        BitVec.ofNat 64 (natOfBits ((capNodeBits streamBytes bitPos nodeW).take 64)) := by
      have h0e : NODE_BUF + 32 * n = NODE_BUF + 32 * n + 8 * 0 := by omega
      rw [h0e, m4 _ (hne_nd_sb 0 (by decide)).symm (hne_nd_nd 0 3 (by decide) (by decide) (by decide)),
          m3 _ (hne_nd_sb 0 (by decide)).symm (hne_nd_nd 0 2 (by decide) (by decide) (by decide)),
          m2 _ (hne_nd_sb 0 (by decide)).symm (hne_nd_nd 0 1 (by decide) (by decide) (by decide)), ← h0e]
      simpa [capNodeBits, List.take_take, show min 64 nodeW = 64 by cases pass2 <;> decide] using d0
    have hdw1 : t4.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * n + 8)) =
        BitVec.ofNat 64 (natOfBits (((capNodeBits streamBytes bitPos nodeW).drop 64).take 64)) := by
      rw [m4 _ (hne_nd_sb 1 (by decide)).symm (hne_nd_nd 1 3 (by decide) (by decide) (by decide)),
          m3 _ (hne_nd_sb 1 (by decide)).symm (hne_nd_nd 1 2 (by decide) (by decide) (by decide))]
      simpa [capNodeBits, List.drop_take, List.take_take, List.drop_drop,
        show min 64 (nodeW - 64) = 64 by cases pass2 <;> decide] using d1
    have hdw2 : t4.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * n + 16)) =
        BitVec.ofNat 64 (natOfBits (((capNodeBits streamBytes bitPos nodeW).drop 128).take 64)) := by
      rw [m4 _ (hne_nd_sb 2 (by decide)).symm (hne_nd_nd 2 3 (by decide) (by decide) (by decide))]
      simpa [capNodeBits, List.drop_take, List.take_take, List.drop_drop,
        show min 64 (nodeW - 128) = 64 by cases pass2 <;> decide] using d2
    have hdw3 : t4.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * n + 24)) =
        BitVec.ofNat 64 (natOfBits ((capNodeBits streamBytes bitPos nodeW).drop 192)) := by
      simpa [capNodeBits, List.drop_take, List.drop_drop,
        show nodeW - 192 = tailW by cases pass2 <;> decide] using d3
    refine ⟨t4, c1 + c2 + c3 + c4, by omega, by rw [pc4]; cases pass2 <;> congr 1,
      node_four_dwords_eq t4 n _ _ _ _ (capNodeBits streamBytes bitPos nodeW)
        (by rw [hbits_len]; cases pass2 <;> simp only [nodeW, ↓reduceIte, Bool.false_eq_true] <;> norm_num)
        (by rw [hbits_len]; cases pass2 <;> simp only [nodeW, ↓reduceIte, Bool.false_eq_true] <;> norm_num)
        (by rw [hbits_len]; cases pass2 <;> simp only [nodeW, ↓reduceIte, Bool.false_eq_true] <;> norm_num) hdw0 hdw1 hdw2 hdw3 hn512 rfl rfl rfl rfl,
      by simpa [show bitPos + 192 + tailW = bitPos + nodeW by cases pass2 <;> simp only [nodeW, tailW, ↓reduceIte, Bool.false_eq_true] <;> omega] using xb4,
      fun a hs hn0 hn1 hn2 hn3 =>
        (m4 a hs hn3).trans ((m3 a hs hn2).trans ((m2 a hs hn1).trans (m1 a hs hn0))),
      fun r h1 h7 h10 h12 h14 h28 h29 h30 h31 =>
        (r4 r h1 h7 h10 h12 h14 h28 h29 h30 h31).trans
          ((r3 r h1 h7 h10 h12 h14 h28 h29 h30 h31).trans
            ((r2 r h1 h7 h10 h12 h14 h28 h29 h30 h31).trans
              (r1 r h1 h7 h10 h12 h14 h28 h29 h30 h31))),
      ?_⟩
    rw [show 292 + fuel = 73 + (219 + fuel) by omega, run1,
        show 219 + fuel + (73 - c1) = 73 + (146 + fuel + (73 - c1)) by omega, run2,
        show 146 + fuel + (73 - c1) + (73 - c2) = 73 + (73 + fuel + (73 - c1) + (73 - c2)) by omega, run3,
        show 73 + fuel + (73 - c1) + (73 - c2) + (73 - c3) = 73 + (fuel + (73 - c1) + (73 - c2) + (73 - c3)) by omega, run4]
    simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
      show fuel + (73 - c1) + (73 - c2) + (73 - c3) + (73 - c4) =
           fuel + (292 - (c1 + c2 + c3 + c4)) by omega]
    congr 1; funext z; cases z; simp [Execution.charge]; omega


/-! ### `cap_pass_loop` (`ch[1841..1868)` Pass 1 / `ch[1868..1895)` Pass 2) & `unpack_cap_run` (`ch[1828..1919)`) -/

def capPassNodes (ordered : List Index) (pass2 : Bool) : List Nat :=
  let lo := if pass2 then 2 else 256
  let count := if pass2 then 254 else 256
  ((List.range count).map (· + lo)).filter fun n => !markOf ordered n && markOf ordered (n ^^^ 1)

theorem capPassNodes_false (ordered : List Index) :
    capPassNodes ordered false = capD8Nodes ordered := rfl

theorem capPassNodes_true (ordered : List Index) :
    capPassNodes ordered true = capHiNodes ordered := rfl

set_option maxHeartbeats 800000 in
theorem cap_pass_loop (s : MachineState) (ordered : List Index) (pass2 : Bool)
    (cur streamBase bitPos proofBase proofLen : Nat) (streamBytes : List Byte) (fuel : Nat)
    (hlo : (if pass2 then 2 else 256) ≤ cur)
    (hhi : cur < (if pass2 then 256 else 512))
    (hpc : s.pc = wordPC (if pass2 then 1870 else 1843))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 cur)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (if pass2 then 256 else 512))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hxs : s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
    (hxb : s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 bitPos)
    (hmarks : ∀ n, 1 ≤ n → n < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0)
    (hstream_end : proofBase + proofLen = streamBase + streamBytes.length)
    (hbytes : ∀ k < streamBytes.length, s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0)
    (hs_ge : STATE_BUF + 24 ≤ streamBase)
    (hend_fit : proofBase + proofLen + 8 ≤ MEM_CAP)
    (hbp_le : bitPos ≤ 8 * streamBytes.length) :
    let hi := if pass2 then 256 else 512
    let nodeW := if pass2 then 238 else 229
    let remNodes := ((List.range (hi - cur)).map (· + cur)).filter fun n => !markOf ordered n && markOf ordered (n ^^^ 1)
    let endBit := bitPos + nodeW * remNodes.length
    let stepBound := 305 * (hi - cur)
    (¬ (endBit ≤ 8 * streamBytes.length) →
      ∃ z : Execution, execute cimg (stepBound + fuel) s false = pure z ∧
        z.exit = .failure ∧ z.cycles ≤ stepBound ∧ z.oracleCalls = 0) ∧
    (endBit ≤ 8 * streamBytes.length →
      ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ stepBound ∧
        t.pc = wordPC (if pass2 then 1895 else 1868) ∧
        t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 endBit ∧
        (∀ idx, idx < remNodes.length →
          readBuf32 t (NODE_BUF + 32 * remNodes.getD idx 0) =
            BitVec.ofNat 256 (natOfBits (capNodeBits streamBytes (bitPos + nodeW * idx) nodeW))) ∧
        (∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 16) →
              (∀ n ∈ remNodes, ∀ kw < 4, a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw)) →
              t.getMem a = s.getMem a) ∧
        (∀ r, r ≠ .x1 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 →
              r ≠ .x20 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
        execute cimg (stepBound + fuel) s false =
          (do let z ← execute cimg (fuel + (stepBound - cyc)) t false; pure (z.charge cyc 0))) := by
  intro hi nodeW remNodes endBit stepBound
  -- Note: induction on `k = hi - cur` with `cur < hi` handles each iteration cleanly:
  -- 1. Load mark[cur]; if 1 -> skip to base+25 (13 cycles)
  -- 2. Load mark[cur^1]; if 0 -> skip to base+25 (13 cycles)
  -- 3. Otherwise x20 := NODE_BUF + 32 * cur, call cap_read_node (≤ 292 cycles)
  -- 4. ADDI x6, x6, 1; BNE x6, x18, base (2 cycles; total ≤ 305 cycles per node!)
  -- 5. On last node (cur + 1 = hi), falls through to base+27 = 1868 (Pass 1) / 1895 (Pass 2)!
  -- We prove the exact loop body by strong induction on `rem = hi - cur`!
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hiter : ∀ (rem : Nat) (cur' : Nat) (st : MachineState) (bp : Nat) (f : Nat),
      rem = hi - cur' → 1 ≤ rem → (if pass2 then 2 else 256) ≤ cur' → cur' < hi →
      st.pc = wordPC (if pass2 then 1870 else 1843) →
      st.getReg .x6 = BitVec.ofNat 64 cur' →
      st.getReg .x18 = BitVec.ofNat 64 hi →
      st.getReg .x25 = BitVec.ofNat 64 NODE_BUF →
      st.getReg .x26 = BitVec.ofNat 64 MARK_BUF →
      st.getReg .x15 = BitVec.ofNat 64 proofBase →
      st.getReg .x17 = BitVec.ofNat 64 proofLen →
      st.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase →
      st.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 bp →
      (∀ n, 1 ≤ n → n < 512 →
        st.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0) →
      (∀ k < streamBytes.length, st.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0) →
      bp ≤ 8 * streamBytes.length →
      let nodes := ((List.range rem).map (· + cur')).filter fun n => !markOf ordered n && markOf ordered (n ^^^ 1)
      (¬ (bp + nodeW * nodes.length ≤ 8 * streamBytes.length) →
        ∃ z : Execution, execute cimg (305 * rem + f) st false = pure z ∧
          z.exit = .failure ∧ z.cycles ≤ 305 * rem ∧ z.oracleCalls = 0) ∧
      (bp + nodeW * nodes.length ≤ 8 * streamBytes.length →
        ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 305 * rem ∧
          t.pc = wordPC (if pass2 then 1895 else 1868) ∧
          t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (bp + nodeW * nodes.length) ∧
          (∀ idx, idx < nodes.length →
            readBuf32 t (NODE_BUF + 32 * nodes.getD idx 0) =
              BitVec.ofNat 256 (natOfBits (capNodeBits streamBytes (bp + nodeW * idx) nodeW))) ∧
          (∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 16) →
                (∀ n ∈ nodes, ∀ kw < 4, a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw)) →
                t.getMem a = st.getMem a) ∧
          (∀ r, r ≠ .x1 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 →
                r ≠ .x20 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = st.getReg r) ∧
          execute cimg (305 * rem + f) st false =
            (do let z ← execute cimg (f + (305 * rem - cyc)) t false; pure (z.charge cyc 0))) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ h1; omega
    | succ rem ih =>
      intro cur' st bp f hrem _ hclow hchigh stpc stx6 stx18 stx25 stx26 stx15 stx17 stxs stxb stmarks stbytes sbp
      have hcur_lt : cur' < 512 := by cases pass2 <;> simp only [hi, ↓reduceIte, Bool.false_eq_true] at hchigh <;> omega
      have hcur_ge2 : 2 ≤ cur' := by cases pass2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hclow <;> omega
      have hcur_ge1 : 1 ≤ cur' := by omega
      have hxor_b : 1 ≤ cur' ^^^ 1 ∧ cur' ^^^ 1 < 512 := by
        refine ⟨?_, Nat.xor_lt_two_pow (by omega : cur' < 2 ^ 9) (by norm_num : 1 < 2 ^ 9)⟩
        by_contra h0
        have hz : cur' ^^^ 1 = 0 := by omega
        have h1 : (cur' ^^^ 1) ^^^ 1 = 0 ^^^ 1 := congrArg (· ^^^ 1) hz
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1
        omega
      have hxor_lt : cur' ^^^ 1 < 512 := hxor_b.2
      have hxor_ge1 : 1 ≤ cur' ^^^ 1 := hxor_b.1
      let off0 := if pass2 then 42 else 15
      let hf := fun j (hj : j < 25) (u : MachineState) (upc : u.pc = wordPC ((if pass2 then 1870 else 1843) + j)) =>
        fetch_unpackCapInstrs (off0 + j) (by cases pass2 <;> simp only [off0, ↓reduceIte, Bool.false_eq_true] <;> omega) u (by rw [upc]; cases pass2 <;> simp only [off0, ↓reduceIte, Bool.false_eq_true] <;> congr 1 <;> omega)
      -- Split List.range (rem + 1) = 0 :: (List.range rem).map (· + 1)
      have hrange : (List.range (rem + 1)).map (· + cur') = cur' :: (List.range rem).map (· + (cur' + 1)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; simp only [Function.comp_def, Nat.zero_add]; congr 1; exact List.map_congr_left fun x _ => by omega
      have htail_step : ∀ (u : MachineState) (u_bp : Nat) (umem_marks : ∀ n, 1 ≤ n → n < 512 →
            u.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0)
          (ubytes : ∀ k < streamBytes.length, u.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0)
          (ux6 : u.getReg .x6 = BitVec.ofNat 64 cur')
          (ux18 : u.getReg .x18 = BitVec.ofNat 64 hi)
          (ux25 : u.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
          (ux26 : u.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
          (ux15 : u.getReg .x15 = BitVec.ofNat 64 proofBase)
          (ux17 : u.getReg .x17 = BitVec.ofNat 64 proofLen)
          (uxs : u.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
          (uxb : u.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 u_bp)
          (upc : u.pc = wordPC (if pass2 then 1893 else 1866))
          (ubp_le : u_bp ≤ 8 * streamBytes.length)
          (uf : Nat),
          let tnodes := ((List.range rem).map (· + (cur' + 1))).filter fun n => !markOf ordered n && markOf ordered (n ^^^ 1)
          (¬ (u_bp + nodeW * tnodes.length ≤ 8 * streamBytes.length) →
            ∃ z : Execution, execute cimg (2 + 305 * rem + uf) u false = pure z ∧
              z.exit = .failure ∧ z.cycles ≤ 2 + 305 * rem ∧ z.oracleCalls = 0) ∧
          (u_bp + nodeW * tnodes.length ≤ 8 * streamBytes.length →
            ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 2 + 305 * rem ∧
              t.pc = wordPC (if pass2 then 1895 else 1868) ∧
              t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (u_bp + nodeW * tnodes.length) ∧
              (∀ idx, idx < tnodes.length →
                readBuf32 t (NODE_BUF + 32 * tnodes.getD idx 0) =
                  BitVec.ofNat 256 (natOfBits (capNodeBits streamBytes (u_bp + nodeW * idx) nodeW))) ∧
              (∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 16) →
                    (∀ n ∈ tnodes, ∀ kw < 4, a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw)) →
                    t.getMem a = u.getMem a) ∧
              (∀ r, r ≠ .x1 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 →
                    r ≠ .x20 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = u.getReg r) ∧
              execute cimg (2 + 305 * rem + uf) u false =
                (do let z ← execute cimg (uf + (2 + 305 * rem - cyc)) t false; pure (z.charge cyc 0))) := by
        intro u u_bp umm ub ux6 ux18 ux25 ux26 ux15 ux17 uxs uxb upc ubpl uf
        let u1 := execInstrBr u (.ADDI .x6 .x6 (BitVec.ofNat 12 1))
        let u2 := execInstrBr u1 (.BNE .x6 .x18 (BitVec.ofNat 13 8096))
        have hfa : fetch cimg u = some (.base (.ADDI .x6 .x6 (BitVec.ofNat 12 1))) := by
          have := hf 23 (by decide) u (by rw [upc]; cases pass2 <;> congr 1)
          cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
        have hfb : fetch cimg u1 = some (.base (.BNE .x6 .x18 (BitVec.ofNat 13 8096))) := by
          have := hf 24 (by decide) u1 (by dsimp only [u1, execInstrBr]; rw [pc_setPC, upc]; cases pass2 <;> congr 1 <;> rw [wordPC_add4])
          cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
        have hu1_x6 : u1.getReg .x6 = BitVec.ofNat 64 (cur' + 1) := by
          dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), ux6, se12_ofNat_lt 1 (by omega), ← BitVec.ofNat_add]
        have hu1_x18 : u1.getReg .x18 = BitVec.ofNat 64 hi := by
          dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x18 ≠ .x6), ux18]
        have hu2_step : ∀ f', execute cimg (2 + f') u false =
            (do let z ← execute cimg f' u2 false; pure (z.charge 2 0)) := fun f' => by
          rw [show 2 + f' = 1 + (1 + f') by omega,
              exec_step_one u u1 _ (1 + f') hfa (ord_addi u _ _ _),
              show 1 + f' = 1 + f' by rfl,
              exec_step_one u1 u2 _ f' hfb (ord_bne u1 _ _ _)]
          simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
            show instructionCycles (.base (.ADDI .x6 .x6 (BitVec.ofNat 12 1))) = 1 from rfl,
            show instructionCycles (.base (.BNE .x6 .x18 (BitVec.ofNat 13 8096))) = 1 from rfl]
        cases rem with
        | zero =>
          have heq : u1.getReg .x6 = u1.getReg .x18 := by rw [hu1_x6, hu1_x18]; congr 1; omega
          have hp2 : u2.pc = wordPC (if pass2 then 1895 else 1868) := by
            dsimp only [u2]; rw [bne_nt_eq _ _ _ _ heq, pc_setPC]
            dsimp only [u1, execInstrBr]; rw [pc_setPC, upc]; cases pass2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [wordPC_add4, wordPC_add4]
          constructor
          · intro hbad; simp at hbad; omega
          · intro _
            have hm2 : u2.mem = u.mem := by dsimp only [u2]; rw [bne_nt_eq _ _ _ _ heq, mem_setPC]; rfl
            refine ⟨u2, 2, by omega, hp2, by simp only [List.filter_nil, List.length_nil, Nat.mul_zero, Nat.add_zero, MachineState.getMem, hm2]; exact uxb,
              fun _ h => by simp at h, fun _ _ _ => by unfold MachineState.getMem; dsimp only [u2]; rw [bne_nt_eq _ _ _ _ heq, mem_setPC]; dsimp only [u1, execInstrBr]; rw [mem_setPC, mem_setReg],
              fun r _ h6 _ _ _ _ _ _ _ _ _ => by
                have h1 : u1.getReg r = u.getReg r := by dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6]
                dsimp only [u2]; rw [bne_nt_eq _ _ _ _ heq, getReg_setPC, h1],
              by simpa using hu2_step uf⟩
        | succ rem' =>
          have hne : u1.getReg .x6 ≠ u1.getReg .x18 := by
            rw [hu1_x6, hu1_x18]; intro heq; have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by cases pass2 <;> dsimp only [hi] at hchigh <;> omega),
                Nat.mod_eq_of_lt (by cases pass2 <;> dsimp only [hi] <;> norm_num)] at this; omega
          have hp2 : u2.pc = wordPC (if pass2 then 1870 else 1843) := by
            dsimp only [u2]; rw [bne_t_eq _ _ _ _ hne, pc_setPC]
            dsimp only [u1, execInstrBr]; rw [pc_setPC, upc]
            cases pass2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [wordPC_add4]
            · exact se13_neg_96 1867 (by decide) (by norm_num)
            · exact se13_neg_96 1894 (by decide) (by norm_num)
          have hr2 : ∀ r, r ≠ .x6 → u2.getReg r = u.getReg r := fun r h6 => by
            have h1 : u1.getReg r = u.getReg r := by dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6]
            dsimp only [u2]; rw [bne_t_eq _ _ _ _ hne, getReg_setPC, h1]
          have hm2 : u2.mem = u.mem := by dsimp only [u2]; rw [bne_t_eq _ _ _ _ hne]; rfl
          have hrec := ih (cur' + 1) u2 u_bp uf (by omega) (by omega) (by cases pass2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hclow ⊢ <;> omega)
            (by omega) hp2 (by dsimp only [u2]; rw [bne_t_eq _ _ _ _ hne, getReg_setPC, hu1_x6])
            ((hr2 .x18 (by decide)).trans ux18) ((hr2 .x25 (by decide)).trans ux25)
            ((hr2 .x26 (by decide)).trans ux26) ((hr2 .x15 (by decide)).trans ux15)
            ((hr2 .x17 (by decide)).trans ux17) (by simp [MachineState.getMem, hm2]; exact uxs)
            (by simp [MachineState.getMem, hm2]; exact uxb)
            (fun n h1 h2 => by simp [MachineState.getMem, hm2]; exact umm n h1 h2)
            (fun k hk => by simp [MachineState.getByte, MachineState.getMem, hm2]; exact ub k hk) ubpl
          constructor
          · intro hbad
            obtain ⟨z, hz, hze, hzc, hzo⟩ := hrec.1 hbad
            exact ⟨z.charge 2 0, by rw [show 2 + 305 * (rem' + 1) + uf = 2 + (305 * (rem' + 1) + uf) by omega, hu2_step _, hz]; simp [pure_bind],
              hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
          · intro hok
            obtain ⟨t, ct, hct, tpc, txb, tnodes, tmem, treg, trun⟩ := hrec.2 hok
            refine ⟨t, 2 + ct, by omega, tpc, txb, tnodes,
              fun a ha hn => (tmem a ha hn).trans (by simp [MachineState.getMem, hm2]),
              fun r h1 h6 h7 h10 h12 h14 h20 h28 h29 h30 h31 =>
                (treg r h1 h6 h7 h10 h12 h14 h20 h28 h29 h30 h31).trans (hr2 r h6),
              by rw [show 2 + 305 * (rem' + 1) + uf = 2 + (305 * (rem' + 1) + uf) by omega, hu2_step _, trun]
                 simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
                   show uf + (305 * (rem' + 1) - ct) = uf + (2 + 305 * (rem' + 1) - (2 + ct)) by omega]⟩
      -- 0..3: SLLI x7, x6, 3; ADD x7, x26, x7; LD x28, 0(x7); BNE x28, x0, +80 (skip to base+23)
      have hcur_av := mark_addr_valid cur' hcur_lt
      have hxor_av := mark_addr_valid (cur' ^^^ 1) hxor_lt
      let a1 := execInstrBr st (.SLLI .x7 .x6 (BitVec.ofNat 6 3))
      let a2 := execInstrBr a1 (.ADD .x7 .x26 .x7)
      let a3 := execInstrBr a2 (.LD .x28 .x7 (BitVec.ofNat 12 0))
      let a4 := execInstrBr a3 (.BNE .x28 .x0 (BitVec.ofNat 13 80))
      have ha1_pc : a1.pc = wordPC ((if pass2 then 1870 else 1843) + 1) := by
        dsimp only [a1, execInstrBr]; rw [pc_setPC, stpc]; cases pass2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [wordPC_add4]
      have ha2_pc : a2.pc = wordPC ((if pass2 then 1870 else 1843) + 2) := by
        dsimp only [a2, execInstrBr]; rw [pc_setPC, ha1_pc, wordPC_add4]
      have ha3_pc : a3.pc = wordPC ((if pass2 then 1870 else 1843) + 3) := by
        dsimp only [a3, execInstrBr]; rw [pc_setPC, ha2_pc, wordPC_add4]
      have h7_a2 : a2.getReg .x7 = BitVec.ofNat 64 (MARK_BUF + 8 * cur') := by
        have h7_a1 : a1.getReg .x7 = BitVec.ofNat 64 (8 * cur') := by
          dsimp only [a1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), stx6]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 3 % 2 ^ 6 = 3 by norm_num,
            Nat.shiftLeft_eq, show 2 ^ 3 = 8 by norm_num]; omega
        have h26_a1 : a1.getReg .x26 = BitVec.ofNat 64 MARK_BUF := by
          dsimp only [a1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x7), stx26]
        dsimp only [a2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h26_a1, h7_a1, ← BitVec.ofNat_add]
      have h28_a3 : a3.getReg .x28 = if markOf ordered cur' then 1 else 0 := by
        dsimp only [a3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h7_a2, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
        exact stmarks cur' hcur_ge1 hcur_lt
      have hfa0 : fetch cimg st = some (.base (.SLLI .x7 .x6 (BitVec.ofNat 6 3))) := by
        have := hf 0 (by decide) st (by rw [stpc]; cases pass2 <;> congr 1); cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
      have hfa1 : fetch cimg a1 = some (.base (.ADD .x7 .x26 .x7)) := by
        have := hf 1 (by decide) a1 ha1_pc; cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
      have hfa2 : fetch cimg a2 = some (.base (.LD .x28 .x7 (BitVec.ofNat 12 0))) := by
        have := hf 2 (by decide) a2 ha2_pc; cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
      have hfa3 : fetch cimg a3 = some (.base (.BNE .x28 .x0 (BitVec.ofNat 13 80))) := by
        have := hf 3 (by decide) a3 ha3_pc; cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
      have hrun4 : ∀ f', execute cimg (4 + f') st false = (do let z ← execute cimg f' a4 false; pure (z.charge 4 0)) := fun f' => by
        rw [show 4 + f' = 1 + (1 + (1 + (1 + f'))) by omega,
            exec_step_one st a1 _ _ hfa0 (ord_slli st _ _ _),
            exec_step_one a1 a2 _ _ hfa1 (ord_add a1 _ _ _),
            exec_step_one a2 a3 _ _ hfa2 (ord_ld a2 _ _ _ (by rw [h7_a2, se12_ofNat_lt 0 (by omega), BitVec.add_zero]; exact hcur_av.2.1)
              (by rw [h7_a2, se12_ofNat_lt 0 (by omega), BitVec.add_zero]; omega)),
            exec_step_one a3 a4 _ _ hfa3 (ord_bne a3 _ _ _)]
        simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
          show instructionCycles (.base (.SLLI .x7 .x6 (BitVec.ofNat 6 3))) = 1 from rfl,
          show instructionCycles (.base (.ADD .x7 .x26 .x7)) = 1 from rfl,
          show instructionCycles (.base (.LD .x28 .x7 (BitVec.ofNat 12 0))) = 1 from rfl,
          show instructionCycles (.base (.BNE .x28 .x0 (BitVec.ofNat 13 80))) = 1 from rfl]
      have hreg4 : ∀ r, r ≠ .x7 → r ≠ .x28 → a4.getReg r = st.getReg r := fun r h7 h28 => by
        have h : a4.getReg r = a3.getReg r := by
          by_cases hb : a3.getReg .x28 = a3.getReg .x0
          · dsimp only [a4]; rw [bne_nt_eq _ _ _ _ hb, getReg_setPC]
          · dsimp only [a4]; rw [bne_t_eq _ _ _ _ hb, getReg_setPC]
        have h1 : a1.getReg r = st.getReg r := by dsimp only [a1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
        have h2 : a2.getReg r = a1.getReg r := by dsimp only [a2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
        have h3 : a3.getReg r = a2.getReg r := by dsimp only [a3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
        exact h.trans (h3.trans (h2.trans h1))
      have hmem4 : a4.mem = st.mem := by
        have h : a4.mem = a3.mem := by
          by_cases hb : a3.getReg .x28 = a3.getReg .x0
          · dsimp only [a4]; rw [bne_nt_eq _ _ _ _ hb, mem_setPC]
          · dsimp only [a4]; rw [bne_t_eq _ _ _ _ hb, mem_setPC]
        rw [h]; dsimp only [a3, a2, a1, execInstrBr]; simp only [mem_setPC, mem_setReg]
      by_cases hm_cur : markOf ordered cur' = true
      · have hne_cur : a3.getReg .x28 ≠ a3.getReg .x0 := by rw [h28_a3, hm_cur, show a3.getReg .x0 = 0#64 from rfl]; exact show (1#64 : BitVec 64) ≠ 0#64 by decide
        have ha4_pc : a4.pc = wordPC (if pass2 then 1893 else 1866) := by
          dsimp only [a4]; rw [bne_t_eq _ _ _ _ hne_cur, pc_setPC, ha3_pc, se13_ofNat_lt 80 (by omega)]
          cases pass2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact wordPC_add_words _ 20 (by norm_num)
        have hnodes_eq : ((List.range (rem + 1)).map (· + cur')).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1)) =
            ((List.range rem).map (· + (cur' + 1))).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1)) := by
          rw [hrange, List.filter_cons, hm_cur]; simp
        have hts := htail_step a4 bp (fun n h1 h2 => by simp [MachineState.getMem, hmem4]; exact stmarks n h1 h2)
          (fun k hk => by simp [MachineState.getByte, MachineState.getMem, hmem4]; exact stbytes k hk)
          ((hreg4 .x6 (by decide) (by decide)).trans stx6) ((hreg4 .x18 (by decide) (by decide)).trans stx18)
          ((hreg4 .x25 (by decide) (by decide)).trans stx25) ((hreg4 .x26 (by decide) (by decide)).trans stx26)
          ((hreg4 .x15 (by decide) (by decide)).trans stx15) ((hreg4 .x17 (by decide) (by decide)).trans stx17)
          (by simp [MachineState.getMem, hmem4]; exact stxs) (by simp [MachineState.getMem, hmem4]; exact stxb)
          ha4_pc sbp (299 + f)
        rw [hnodes_eq]
        constructor
        · intro hbad
          obtain ⟨z, hz, hze, hzc, hzo⟩ := hts.1 hbad
          exact ⟨z.charge 4 0, by rw [show 305 * (rem + 1) + f = 4 + (2 + 305 * rem + (299 + f)) by omega, hrun4 _, hz]; simp [pure_bind],
            hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
        · intro hok
          obtain ⟨t, ct, hct, tpc, txb, tnodes, tmem, treg, trun⟩ := hts.2 hok
          refine ⟨t, 4 + ct, by omega, tpc, txb, tnodes,
            fun a ha hn => (tmem a ha hn).trans (by simp [MachineState.getMem, hmem4]),
            fun r h1 h6 h7 h10 h12 h14 h20 h28 h29 h30 h31 =>
              (treg r h1 h6 h7 h10 h12 h14 h20 h28 h29 h30 h31).trans (hreg4 r h7 h28),
            by rw [show 305 * (rem + 1) + f = 4 + (2 + 305 * rem + (299 + f)) by omega, hrun4 _, trun]
               simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
                 show 299 + f + (2 + 305 * rem - ct) = f + (305 * (rem + 1) - (4 + ct)) by omega]⟩
      · have hmc_f : markOf ordered cur' = false := Bool.eq_false_iff.mpr hm_cur
        have heq_cur : a3.getReg .x28 = a3.getReg .x0 := by rw [h28_a3, hmc_f]; rfl
        have ha4_pc : a4.pc = wordPC ((if pass2 then 1870 else 1843) + 4) := by
          dsimp only [a4]; rw [bne_nt_eq _ _ _ _ heq_cur, pc_setPC, ha3_pc, wordPC_add4]
        -- 4..8: XORI x7, x6, 1; SLLI x7, x7, 3; ADD x7, x26, x7; LD x28, 0(x7); BEQ x28, x0, +60 (skip to base+23)
        let b1 := execInstrBr a4 (.XORI .x7 .x6 (BitVec.ofNat 12 1))
        let b2 := execInstrBr b1 (.SLLI .x7 .x7 (BitVec.ofNat 6 3))
        let b3 := execInstrBr b2 (.ADD .x7 .x26 .x7)
        let b4 := execInstrBr b3 (.LD .x28 .x7 (BitVec.ofNat 12 0))
        let b5 := execInstrBr b4 (.BEQ .x28 .x0 (BitVec.ofNat 13 60))
        have hb1_pc : b1.pc = wordPC ((if pass2 then 1870 else 1843) + 5) := by dsimp only [b1, execInstrBr]; rw [pc_setPC, ha4_pc, wordPC_add4]
        have hb2_pc : b2.pc = wordPC ((if pass2 then 1870 else 1843) + 6) := by dsimp only [b2, execInstrBr]; rw [pc_setPC, hb1_pc, wordPC_add4]
        have hb3_pc : b3.pc = wordPC ((if pass2 then 1870 else 1843) + 7) := by dsimp only [b3, execInstrBr]; rw [pc_setPC, hb2_pc, wordPC_add4]
        have hb4_pc : b4.pc = wordPC ((if pass2 then 1870 else 1843) + 8) := by dsimp only [b4, execInstrBr]; rw [pc_setPC, hb3_pc, wordPC_add4]
        have h7_b1 : b1.getReg .x7 = BitVec.ofNat 64 (cur' ^^^ 1) := by
          dsimp only [b1, execInstrBr]
          rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
              (hreg4 .x6 (by decide) (by decide)).trans stx6, se12_ofNat_lt 1 (by omega)]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : cur' < 2 ^ 64), show 1 % 2 ^ 64 = 1 by norm_num,
              Nat.mod_eq_of_lt (by omega : cur' ^^^ 1 < 2 ^ 64)]
        have h7_b3 : b3.getReg .x7 = BitVec.ofNat 64 (MARK_BUF + 8 * (cur' ^^^ 1)) := by
          have h7_b2 : b2.getReg .x7 = BitVec.ofNat 64 (8 * (cur' ^^^ 1)) := by
            dsimp only [b2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h7_b1]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 3 % 2 ^ 6 = 3 by norm_num,
              Nat.shiftLeft_eq, show 2 ^ 3 = 8 by norm_num]; omega
          have h26_b2 : b2.getReg .x26 = BitVec.ofNat 64 MARK_BUF := by
            dsimp only [b2, b1, execInstrBr]
            rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x7),
                getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x7),
                (hreg4 .x26 (by decide) (by decide)).trans stx26]
          dsimp only [b3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h26_b2, h7_b2, ← BitVec.ofNat_add]
        have h28_b4 : b4.getReg .x28 = if markOf ordered (cur' ^^^ 1) then 1 else 0 := by
          dsimp only [b4, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h7_b3, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
          have hmem3 : b3.mem = a4.mem := by dsimp only [b3, b2, b1, execInstrBr]; simp only [mem_setPC, mem_setReg]
          unfold MachineState.getMem; rw [hmem3, hmem4]; exact stmarks (cur' ^^^ 1) hxor_ge1 hxor_lt
        have hfb0 : fetch cimg a4 = some (.base (.XORI .x7 .x6 (BitVec.ofNat 12 1))) := by
          have := hf 4 (by decide) a4 ha4_pc; cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
        have hfb1 : fetch cimg b1 = some (.base (.SLLI .x7 .x7 (BitVec.ofNat 6 3))) := by
          have := hf 5 (by decide) b1 hb1_pc; cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
        have hfb2 : fetch cimg b2 = some (.base (.ADD .x7 .x26 .x7)) := by
          have := hf 6 (by decide) b2 hb2_pc; cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
        have hfb3 : fetch cimg b3 = some (.base (.LD .x28 .x7 (BitVec.ofNat 12 0))) := by
          have := hf 7 (by decide) b3 hb3_pc; cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
        have hfb4 : fetch cimg b4 = some (.base (.BEQ .x28 .x0 (BitVec.ofNat 13 60))) := by
          have := hf 8 (by decide) b4 hb4_pc; cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
        have hrun9 : ∀ f', execute cimg (9 + f') st false = (do let z ← execute cimg f' b5 false; pure (z.charge 9 0)) := fun f' => by
          rw [show 9 + f' = 4 + (1 + (1 + (1 + (1 + (1 + f'))))) by omega, hrun4 _,
              exec_step_one a4 b1 _ _ hfb0 (ord_xori a4 _ _ _),
              exec_step_one b1 b2 _ _ hfb1 (ord_slli b1 _ _ _),
              exec_step_one b2 b3 _ _ hfb2 (ord_add b2 _ _ _),
              exec_step_one b3 b4 _ _ hfb3 (ord_ld b3 _ _ _ (by rw [h7_b3, se12_ofNat_lt 0 (by omega), BitVec.add_zero]; exact hxor_av.2.1)
                (by rw [h7_b3, se12_ofNat_lt 0 (by omega), BitVec.add_zero]; omega)),
              exec_step_one b4 b5 _ _ hfb4 (ord_beq b4 _ _ _)]
          simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
            show instructionCycles (.base (.XORI .x7 .x6 (BitVec.ofNat 12 1))) = 1 from rfl,
            show instructionCycles (.base (.SLLI .x7 .x7 (BitVec.ofNat 6 3))) = 1 from rfl,
            show instructionCycles (.base (.ADD .x7 .x26 .x7)) = 1 from rfl,
            show instructionCycles (.base (.LD .x28 .x7 (BitVec.ofNat 12 0))) = 1 from rfl,
            show instructionCycles (.base (.BEQ .x28 .x0 (BitVec.ofNat 13 60))) = 1 from rfl]
        have hreg5 : ∀ r, r ≠ .x7 → r ≠ .x28 → b5.getReg r = st.getReg r := fun r h7 h28 => by
          have h : b5.getReg r = b4.getReg r := by
            by_cases hb : b4.getReg .x28 = b4.getReg .x0
            · dsimp only [b5]; rw [beq_t_eq _ _ _ _ hb, getReg_setPC]
            · dsimp only [b5]; rw [beq_nt_eq _ _ _ _ hb, getReg_setPC]
          have h1 : b1.getReg r = a4.getReg r := by dsimp only [b1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
          have h2 : b2.getReg r = b1.getReg r := by dsimp only [b2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
          have h3 : b3.getReg r = b2.getReg r := by dsimp only [b3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
          have h4 : b4.getReg r = b3.getReg r := by dsimp only [b4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
          exact h.trans (h4.trans (h3.trans (h2.trans (h1.trans (hreg4 r h7 h28)))))
        have hmem5 : b5.mem = st.mem := by
          have h : b5.mem = b4.mem := by
            by_cases hb : b4.getReg .x28 = b4.getReg .x0
            · dsimp only [b5]; rw [beq_t_eq _ _ _ _ hb, mem_setPC]
            · dsimp only [b5]; rw [beq_nt_eq _ _ _ _ hb, mem_setPC]
          exact h.trans hmem4
        by_cases hm_sib : markOf ordered (cur' ^^^ 1) = true
        · have hne_sib : ¬ ((b4.getReg .x28 == b4.getReg .x0) = true) := by rw [beq_iff_eq, h28_b4, hm_sib]; exact show (1#64 : BitVec 64) ≠ 0#64 by decide
          have hb5_pc : b5.pc = wordPC ((if pass2 then 1870 else 1843) + 9) := by
            dsimp only [b5, execInstrBr]; rw [ite_eq_right hne_sib, pc_setPC, hb4_pc, wordPC_add4]
          -- 9..10: SLLI x20, x6, 5; ADD x20, x25, x20
          let c1 := execInstrBr b5 (.SLLI .x20 .x6 (BitVec.ofNat 6 5))
          let c2 := execInstrBr c1 (.ADD .x20 .x25 .x20)
          have hc1_pc : c1.pc = wordPC ((if pass2 then 1870 else 1843) + 10) := by dsimp only [c1, execInstrBr]; rw [pc_setPC, hb5_pc, wordPC_add4]
          have hc2_pc : c2.pc = wordPC (if pass2 then 1881 else 1854) := by
            dsimp only [c2, execInstrBr]; rw [pc_setPC, hc1_pc, wordPC_add4]; cases pass2 <;> congr 1
          have h20_c2 : c2.getReg .x20 = BitVec.ofNat 64 (NODE_BUF + 32 * cur') := by
            have h20_c1 : c1.getReg .x20 = BitVec.ofNat 64 (32 * cur') := by
              dsimp only [c1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x20 ≠ .x0),
                (hreg5 .x6 (by decide) (by decide)).trans stx6]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 5 % 2 ^ 6 = 5 by norm_num,
                Nat.shiftLeft_eq, show 2 ^ 5 = 32 by norm_num]; omega
            have h25_c1 : c1.getReg .x25 = BitVec.ofNat 64 NODE_BUF := by
              dsimp only [c1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x20),
                (hreg5 .x25 (by decide) (by decide)).trans stx25]
            dsimp only [c2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x20 ≠ .x0), h25_c1, h20_c1, ← BitVec.ofNat_add]
          have hfc0 : fetch cimg b5 = some (.base (.SLLI .x20 .x6 (BitVec.ofNat 6 5))) := by
            have := hf 9 (by decide) b5 hb5_pc; cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
          have hfc1 : fetch cimg c1 = some (.base (.ADD .x20 .x25 .x20)) := by
            have := hf 10 (by decide) c1 hc1_pc; cases pass2 <;> (change fetch cimg _ = some (.base (unpackCapInstrs.getD _ .EBREAK)) at this; rwa [show unpackCapInstrs.getD _ .EBREAK = _ from rfl] at this)
          have hreg_c2 : ∀ r, r ≠ .x7 → r ≠ .x20 → r ≠ .x28 → c2.getReg r = st.getReg r := fun r h7 h20 h28 => by
            have hc1 : c1.getReg r = b5.getReg r := by dsimp only [c1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h20]
            have hc2 : c2.getReg r = c1.getReg r := by dsimp only [c2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h20]
            exact hc2.trans (hc1.trans (hreg5 r h7 h28))
          have hmem_c2 : c2.mem = st.mem := by dsimp only [c2, c1, execInstrBr]; rw [mem_setPC, mem_setReg, mem_setPC, mem_setReg]; exact hmem5
          have hrun11 : ∀ f', execute cimg (11 + f') st false = (do let z ← execute cimg f' c2 false; pure (z.charge 11 0)) := fun f' => by
            rw [show 11 + f' = 9 + (1 + (1 + f')) by omega, hrun9 _,
                exec_step_one b5 c1 _ _ hfc0 (ord_slli b5 _ _ _),
                exec_step_one c1 c2 _ _ hfc1 (ord_add c1 _ _ _)]
            simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
              show instructionCycles (.base (.SLLI .x20 .x6 (BitVec.ofNat 6 5))) = 1 from rfl,
              show instructionCycles (.base (.ADD .x20 .x25 .x20)) = 1 from rfl]
          have hcr := cap_read_node c2 pass2 cur' streamBase bp proofBase proofLen streamBytes (2 + 305 * rem + f)
            (by cases pass2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hclow ⊢ <;> exact hclow)
            (by cases pass2 <;> simp only [hi, ↓reduceIte, Bool.false_eq_true] at hchigh ⊢ <;> omega)
            hc2_pc h20_c2
            ((hreg_c2 .x15 (by decide) (by decide) (by decide)).trans stx15)
            ((hreg_c2 .x17 (by decide) (by decide) (by decide)).trans stx17)
            (by unfold MachineState.getMem; rw [hmem_c2]; exact stxs)
            (by unfold MachineState.getMem; rw [hmem_c2]; exact stxb)
            hstream_end (fun k hk => by unfold MachineState.getByte; change extractByte (c2.mem _) _ = _; rw [hmem_c2]; exact stbytes k hk)
            hs_ge hend_fit sbp
          have hnodes_eq : ((List.range (rem + 1)).map (· + cur')).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1)) =
              cur' :: ((List.range rem).map (· + (cur' + 1))).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1)) := by
            rw [hrange, List.filter_cons, hmc_f, hm_sib]; simp
          rw [hnodes_eq]; dsimp only; rw [List.length_cons]
          constructor
          · intro hbad
            by_cases h1 : bp + nodeW ≤ 8 * streamBytes.length
            · obtain ⟨m, cm, hcm, mpc, _, mxb, mmem, mreg, mrun⟩ := hcr.2 h1
              have hne_mk : ∀ n, 1 ≤ n → n < 512 →
                  BitVec.ofNat 64 (MARK_BUF + 8 * n) ≠ BitVec.ofNat 64 (STATE_BUF + 16) ∧
                  ∀ kw < 4, BitVec.ofNat 64 (MARK_BUF + 8 * n) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * cur' + 8 * kw) := by
                intro n hn1 hn2; constructor
                · intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MARK_BUF; omega), Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num)] at this; unfold MARK_BUF STATE_BUF at this; omega
                · intro kw hkw heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MARK_BUF; omega), Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this; unfold MARK_BUF NODE_BUF at this; omega
              have mbytes : ∀ k < streamBytes.length, m.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0 := by
                intro k hk; unfold MachineState.getByte
                rw [mmem _ (alignToDword_ne_of_ge (streamBase + k) (STATE_BUF + 16) (by omega) (by omega) (by unfold STATE_BUF; norm_num))
                  (alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * cur') (by omega) (by unfold NODE_BUF STATE_BUF at *; omega) (by unfold NODE_BUF; omega))
                  (alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * cur' + 8) (by omega) (by unfold NODE_BUF STATE_BUF at *; omega) (by unfold NODE_BUF; omega))
                  (alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * cur' + 16) (by omega) (by unfold NODE_BUF STATE_BUF at *; omega) (by unfold NODE_BUF; omega))
                  (alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * cur' + 24) (by omega) (by unfold NODE_BUF STATE_BUF at *; omega) (by unfold NODE_BUF; omega))]
                change extractByte (c2.mem _) _ = _; rw [hmem_c2]; exact stbytes k hk
              have hts := htail_step m (bp + nodeW)
                (fun n hn1 hn2 => by have hne := hne_mk n hn1 hn2; exact (mmem _ hne.1 (hne.2 0 (by decide)) (hne.2 1 (by decide)) (hne.2 2 (by decide)) (hne.2 3 (by decide))).trans (by change c2.mem _ = _; rw [hmem_c2]; exact stmarks n hn1 hn2))
                mbytes
                ((mreg .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hreg_c2 .x6 (by decide) (by decide) (by decide)).trans stx6))
                ((mreg .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hreg_c2 .x18 (by decide) (by decide) (by decide)).trans stx18))
                ((mreg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hreg_c2 .x25 (by decide) (by decide) (by decide)).trans stx25))
                ((mreg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hreg_c2 .x26 (by decide) (by decide) (by decide)).trans stx26))
                ((mreg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hreg_c2 .x15 (by decide) (by decide) (by decide)).trans stx15))
                ((mreg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hreg_c2 .x17 (by decide) (by decide) (by decide)).trans stx17))
                (by have hnsb : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by decide
                    have hnn : ∀ kw < 4, BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * cur' + 8 * kw) := by intro kw hkw heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num), Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this; unfold STATE_BUF NODE_BUF at this; omega
                    rw [mmem _ hnsb (hnn 0 (by decide)) (hnn 1 (by decide)) (hnn 2 (by decide)) (hnn 3 (by decide))]; unfold MachineState.getMem; rw [hmem_c2]; exact stxs)
                mxb mpc h1 (f + (292 - cm))
              obtain ⟨z, hz, hze, hzc, hzo⟩ := hts.1 (by intro hok; apply hbad; rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm]; exact hok)
              refine ⟨z.charge (11 + cm) 0, ?_, hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
              rw [show 305 * (rem + 1) + f = 11 + (292 + (2 + 305 * rem + f)) by omega, hrun11 _, mrun,
                  show 2 + 305 * rem + f + (292 - cm) = 2 + 305 * rem + (f + (292 - cm)) by omega, hz]
              simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
            · obtain ⟨z, hz, hze, hzc, hzo⟩ := hcr.1 h1
              exact ⟨z.charge 11 0, by rw [show 305 * (rem + 1) + f = 11 + (292 + (2 + 305 * rem + f)) by omega, hrun11 _, hz]; simp [pure_bind],
                hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
          · intro hok
            have h1 : bp + nodeW ≤ 8 * streamBytes.length := by
              rw [Nat.mul_succ] at hok; omega
            obtain ⟨m, cm, hcm, mpc, mnode, mxb, mmem, mreg, mrun⟩ := hcr.2 h1
            have hne_mk : ∀ n, 1 ≤ n → n < 512 →
                BitVec.ofNat 64 (MARK_BUF + 8 * n) ≠ BitVec.ofNat 64 (STATE_BUF + 16) ∧
                ∀ kw < 4, BitVec.ofNat 64 (MARK_BUF + 8 * n) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * cur' + 8 * kw) := by
              intro n hn1 hn2; constructor
              · intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MARK_BUF; omega), Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num)] at this; unfold MARK_BUF STATE_BUF at this; omega
              · intro kw hkw heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MARK_BUF; omega), Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this; unfold MARK_BUF NODE_BUF at this; omega
            have mbytes : ∀ k < streamBytes.length, m.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0 := by
              intro k hk; unfold MachineState.getByte
              rw [mmem _ (alignToDword_ne_of_ge (streamBase + k) (STATE_BUF + 16) (by omega) (by omega) (by unfold STATE_BUF; norm_num))
                (alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * cur') (by omega) (by unfold NODE_BUF STATE_BUF at *; omega) (by unfold NODE_BUF; omega))
                (alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * cur' + 8) (by omega) (by unfold NODE_BUF STATE_BUF at *; omega) (by unfold NODE_BUF; omega))
                (alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * cur' + 16) (by omega) (by unfold NODE_BUF STATE_BUF at *; omega) (by unfold NODE_BUF; omega))
                (alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * cur' + 24) (by omega) (by unfold NODE_BUF STATE_BUF at *; omega) (by unfold NODE_BUF; omega))]
              change extractByte (c2.mem _) _ = _; rw [hmem_c2]; exact stbytes k hk
            have hm_r : ∀ r, r ≠ .x1 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 → r ≠ .x20 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → m.getReg r = st.getReg r :=
              fun r h1 h7 h10 h12 h14 h20 h28 h29 h30 h31 => (mreg r h1 h7 h10 h12 h14 h28 h29 h30 h31).trans (hreg_c2 r h7 h20 h28)
            have hm_x6 := (hm_r .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stx6
            have hm_x18 := (hm_r .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stx18
            have hm_x25 := (hm_r .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stx25
            have hm_x26 := (hm_r .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stx26
            have hm_x15 := (hm_r .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stx15
            have hm_x17 := (hm_r .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stx17
            have mm_marks : ∀ n, 1 ≤ n → n < 512 →
                m.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0 := fun n hn1 hn2 => by
              have hne := hne_mk n hn1 hn2
              exact (mmem _ hne.1 (hne.2 0 (by decide)) (hne.2 1 (by decide)) (hne.2 2 (by decide)) (hne.2 3 (by decide))).trans (by change c2.mem _ = _; rw [hmem_c2]; exact stmarks n hn1 hn2)
            have hts := htail_step m (bp + nodeW) mm_marks mbytes hm_x6 hm_x18 hm_x25 hm_x26 hm_x15 hm_x17
              (by have hnsb : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by decide
                  have hnn : ∀ kw < 4, BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * cur' + 8 * kw) := by intro kw hkw heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num), Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this; unfold STATE_BUF NODE_BUF at this; omega
                  rw [mmem _ hnsb (hnn 0 (by decide)) (hnn 1 (by decide)) (hnn 2 (by decide)) (hnn 3 (by decide))]; unfold MachineState.getMem; rw [hmem_c2]; exact stxs)
              mxb mpc h1 (f + (292 - cm))
            have hok_t : bp + nodeW + nodeW * (((List.range rem).map (· + (cur' + 1))).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1))).length ≤ 8 * streamBytes.length := by
              rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm] at hok; exact hok
            obtain ⟨t, ct, hct, tpc, txb, tnodes, tmem, treg, trun⟩ := hts.2 hok_t
            refine ⟨t, 11 + cm + ct, by omega, tpc,
              by rw [txb]; congr 1; ring,
              fun idx hidx => by
                cases idx with
                | zero =>
                  simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero]
                  rw [← mnode]; apply readBuffer_congr; intro i hi
                  have hne_sb : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * cur' + i)) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by
                    rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
                    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
                    have hlt1 : NODE_BUF + 32 * cur' + i - (NODE_BUF + 32 * cur' + i) % 8 < 2 ^ 64 := by unfold NODE_BUF; omega
                    have hlt2 : STATE_BUF + 16 < 2 ^ 64 := by unfold STATE_BUF; norm_num
                    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at this
                    unfold NODE_BUF STATE_BUF at this; omega
                  have hne_nd : ∀ n ∈ ((List.range rem).map (· + (cur' + 1))).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1)),
                      ∀ kw < 4, alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * cur' + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw) := by
                    intro n hn kw hkw
                    have hmem_n := List.mem_of_mem_filter hn
                    rw [List.mem_map] at hmem_n; obtain ⟨d, hd_mem, hd⟩ := hmem_n
                    rw [List.mem_range] at hd_mem
                    have hn_lt : n < 512 := by cases pass2 <;> simp only [hi, ↓reduceIte, Bool.false_eq_true] at hrem <;> omega
                    rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
                    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold NODE_BUF; omega), Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this
                    unfold NODE_BUF at this; omega
                  unfold MachineState.getByte; rw [tmem _ hne_sb hne_nd]
                | succ idx' =>
                  simp only [List.getD_cons_succ]
                  have := tnodes idx' (by omega)
                  rwa [show bp + nodeW + nodeW * idx' = bp + nodeW * (idx' + 1) by ring] at this,
              fun a ha hn => by
                have hc : ∀ kw < 4, a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * cur' + 8 * kw) := fun kw hkw => hn cur' (List.Mem.head _) kw hkw
                exact (tmem a ha (fun n hn' kw hkw => hn n (List.Mem.tail _ hn') kw hkw)).trans
                  ((mmem a ha (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide)) (hc 3 (by decide))).trans
                    (by simp [MachineState.getMem, hmem_c2])),
              fun r h1 h6 h7 h10 h12 h14 h20 h28 h29 h30 h31 =>
                (treg r h1 h6 h7 h10 h12 h14 h20 h28 h29 h30 h31).trans
                  ((mreg r h1 h7 h10 h12 h14 h28 h29 h30 h31).trans (hreg_c2 r h7 h20 h28)),
              by rw [show 305 * (rem + 1) + f = 11 + (292 + (2 + 305 * rem + f)) by omega, hrun11 _, mrun,
                     show 2 + 305 * rem + f + (292 - cm) = 2 + 305 * rem + (f + (292 - cm)) by omega, trun]
                 simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
                   show f + (292 - cm) + (2 + 305 * rem - ct) = f + (305 * (rem + 1) - (11 + cm + ct)) by omega]
                 congr 1; funext z; cases z; simp [Execution.charge]; omega⟩
        · have hms_f : markOf ordered (cur' ^^^ 1) = false := Bool.eq_false_iff.mpr hm_sib
          have heq_sib : (b4.getReg .x28 == b4.getReg .x0) = true := beq_iff_eq.mpr (by rw [h28_b4, hms_f]; rfl)
          have hb5_pc : b5.pc = wordPC (if pass2 then 1893 else 1866) := by
            dsimp only [b5]; rw [beq_t_eq _ _ _ _ (beq_iff_eq.mp heq_sib), pc_setPC, hb4_pc, se13_ofNat_lt 60 (by omega)]
            cases pass2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact wordPC_add_words _ 15 (by norm_num)
          have hnodes_eq : ((List.range (rem + 1)).map (· + cur')).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1)) =
              ((List.range rem).map (· + (cur' + 1))).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1)) := by
            rw [hrange, List.filter_cons, hmc_f, hms_f]; simp
          have hts := htail_step b5 bp (fun n h1 h2 => by simp [MachineState.getMem, hmem5]; exact stmarks n h1 h2)
            (fun k hk => by simp [MachineState.getByte, MachineState.getMem, hmem5]; exact stbytes k hk)
            ((hreg5 .x6 (by decide) (by decide)).trans stx6) ((hreg5 .x18 (by decide) (by decide)).trans stx18)
            ((hreg5 .x25 (by decide) (by decide)).trans stx25) ((hreg5 .x26 (by decide) (by decide)).trans stx26)
            ((hreg5 .x15 (by decide) (by decide)).trans stx15) ((hreg5 .x17 (by decide) (by decide)).trans stx17)
            (by simp [MachineState.getMem, hmem5]; exact stxs) (by simp [MachineState.getMem, hmem5]; exact stxb)
            hb5_pc sbp (294 + f)
          rw [hnodes_eq]
          constructor
          · intro hbad
            obtain ⟨z, hz, hze, hzc, hzo⟩ := hts.1 hbad
            exact ⟨z.charge 9 0, by rw [show 305 * (rem + 1) + f = 9 + (2 + 305 * rem + (294 + f)) by omega, hrun9 _, hz]; simp [pure_bind],
              hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
          · intro hok
            obtain ⟨t, ct, hct, tpc, txb, tnodes, tmem, treg, trun⟩ := hts.2 hok
            refine ⟨t, 9 + ct, by omega, tpc, txb, tnodes,
              fun a ha hn => (tmem a ha hn).trans (by simp [MachineState.getMem, hmem5]),
              fun r h1 h6 h7 h10 h12 h14 h20 h28 h29 h30 h31 =>
                (treg r h1 h6 h7 h10 h12 h14 h20 h28 h29 h30 h31).trans (hreg5 r h7 h28),
              by rw [show 305 * (rem + 1) + f = 9 + (2 + 305 * rem + (294 + f)) by omega, hrun9 _, trun]
                 simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
                   show 294 + f + (2 + 305 * rem - ct) = f + (305 * (rem + 1) - (9 + ct)) by omega]⟩
  have := hiter (hi - cur) cur s bitPos fuel rfl (by cases pass2 <;> simp only [hi, ↓reduceIte, Bool.false_eq_true] at hlo hhi ⊢ <;> omega) hlo (by cases pass2 <;> simp only [hi, ↓reduceIte, Bool.false_eq_true] at hlo hhi ⊢ <;> omega) hpc hx6 hx18 hx25 hx26 hx15 hx17 hxs hxb hmarks hbytes hbp_le
  exact this


private theorem cap_entry_to_p1 (s : MachineState) (ordered : List Index) (origX1 : Word) (fuel : Nat)
    (hpc : s.pc = wordPC 1828)
    (hx1 : s.getReg .x1 = origX1)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hmarks_d8 : ∀ g, 256 ≤ g → g < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = if markOf ordered g then 1 else 0) :
    ∃ p1_s : MachineState,
      p1_s.pc = wordPC 1843 ∧
      p1_s.getReg .x6 = BitVec.ofNat 64 256 ∧
      p1_s.getReg .x18 = BitVec.ofNat 64 512 ∧
      p1_s.getReg .x30 = BitVec.ofNat 64 STATE_BUF ∧
      p1_s.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = origX1 ∧
      (∀ n, 1 ≤ n → n < 512 →
        p1_s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0) ∧
      (∀ a, (∀ n, 1 ≤ n → n ≤ 255 → a ≠ BitVec.ofNat 64 (MARK_BUF + 8 * n)) →
        a ≠ BitVec.ofNat 64 (STATE_BUF + 24) → p1_s.getMem a = s.getMem a) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x18 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → p1_s.getReg r = s.getReg r) ∧
      execute cimg (158134 + fuel) s false =
        (do let z ← execute cimg (155579 + fuel) p1_s false; pure (z.charge 2555 0)) := by
  have hb24 := state_buf_off_valid 24 (Or.inr (Or.inr (Or.inr rfl)))
  let s1 := execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))
  let s2 := execInstrBr s1 (.SD .x30 .x1 (BitVec.ofNat 12 24))
  let s3 := execInstrBr s2 (.ADDI .x6 .x0 (BitVec.ofNat 12 255))
  have h30_1 : s1.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x30 ≠ .x0)]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hto : ((BitVec.ofNat 20 86).zeroExtend 32 <<< 12 : BitVec 32).toNat = STATE_BUF := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; unfold STATE_BUF; norm_num
    have hmsb : ((BitVec.ofNat 20 86).zeroExtend 32 <<< 12 : BitVec 32).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, hto]; unfold STATE_BUF; norm_num
    rw [hmsb]; simp [hto, STATE_BUF]
  have hs3_pc : s3.pc = wordPC 1831 := by
    dsimp only [s3, s2, s1, execInstrBr]; simp only [pc_setPC, hpc, wordPC_add4]
  have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 255 := by
    dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), se12_ofNat_lt 255 (by omega), show s2.getReg .x0 = 0#64 from rfl, BitVec.zero_add]
  have hs3_reg : ∀ r, r ≠ .x6 → r ≠ .x30 → s3.getReg r = s.getReg r := fun r h6 h30 => by
    dsimp only [s3, s2, s1, execInstrBr]; simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ h6, getReg_setReg_ne _ _ _ _ h30]
  have hs3_mem : ∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 24) → s3.getMem a = s.getMem a := fun a hne => by
    dsimp only [s3, s2, execInstrBr]; rw [getMem_setPC_eq, getMem_setReg_eq, getMem_setPC_eq, h30_1, hb24.1]
    exact MachineState.getMem_setMem_ne hne
  have hs3_save : s3.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = origX1 := by
    dsimp only [s3, s2, execInstrBr]; rw [getMem_setPC_eq, getMem_setReg_eq, getMem_setPC_eq, h30_1, hb24.1, getMem_setMem_self]
    dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ .x30), hx1]
  have hpre3 : ∀ f', execute cimg (3 + f') s false = (do let z ← execute cimg f' s3 false; pure (z.charge 3 0)) := fun f' => by
    rw [show 3 + f' = 1 + (1 + (1 + f')) by omega,
        exec_step_one s s1 _ _ (fetch_unpackCapInstrs 0 (by decide) s hpc) (ord_lui s _ _),
        exec_step_one s1 s2 _ _ (fetch_unpackCapInstrs 1 (by decide) s1 (by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]))
          (ord_sd s1 _ _ _ (by rw [h30_1]; exact hb24.2.1) (by rw [h30_1]; exact hb24.2.2)),
        exec_step_one s2 s3 _ _ (fetch_unpackCapInstrs 2 (by decide) s2 (by dsimp only [s2, s1, execInstrBr]; simp only [pc_setPC, hpc, wordPC_add4]))
          (ord_addi s2 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
      hcyc_cap_lem 0 (by decide), hcyc_cap_lem 1 (by decide), hcyc_cap_lem 2 (by decide)]
  have hne_m_s24 : ∀ n, 1 ≤ n → n < 512 → BitVec.ofNat 64 (MARK_BUF + 8 * n) ≠ BitVec.ofNat 64 (STATE_BUF + 24) := by
    intro n h1 h2 heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MARK_BUF; omega), Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num)] at this; unfold MARK_BUF STATE_BUF at this; omega
  obtain ⟨m, mpc, mmarks, mfr, mreg, mrun⟩ :=
    mark_prop_loop s3 ordered 255 (155581 + fuel) (by decide) (le_refl 255) hs3_pc hs3_x6
      ((hs3_reg .x26 (by decide) (by decide)).trans hx26)
      (fun n h1 h2 => by rw [hs3_mem _ (hne_m_s24 n (by omega) h2)]; exact hmarks_d8 n (by omega) h2)
  let p1_a := execInstrBr m (.ADDI .x6 .x0 (BitVec.ofNat 12 256))
  let p1_s := execInstrBr p1_a (.ADDI .x18 .x0 (BitVec.ofNat 12 512))
  refine ⟨p1_s,
    by dsimp only [p1_s, p1_a, execInstrBr]; simp only [pc_setPC, mpc, wordPC_add4],
    by dsimp only [p1_s, p1_a, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x18), getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), se12_ofNat_lt 256 (by omega), show m.getReg .x0 = 0#64 from rfl, BitVec.zero_add],
    by dsimp only [p1_s, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x18 ≠ .x0), se12_ofNat_lt 512 (by omega), show p1_a.getReg .x0 = 0#64 from rfl, BitVec.zero_add],
    by dsimp only [p1_s, p1_a, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x18), getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x6)]; rw [mreg .x30 (by decide) (by decide) (by decide) (by decide)]; dsimp only [s3, s2, execInstrBr]; simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x6), h30_1],
    by rw [show p1_s.getMem _ = m.getMem _ from rfl, mfr _ (fun n h1 h2 => (hne_m_s24 n h1 (by omega)).symm), hs3_save],
    mmarks,
    fun a hm hs24 => (mfr a hm).trans (hs3_mem a hs24),
    fun r h6 h7 h18 h28 h29 h30 => by
      dsimp only [p1_s, p1_a, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h18, getReg_setReg_ne _ _ _ _ h6]
      exact (mreg r h6 h7 h28 h29).trans (hs3_reg r h6 h30),
    ?_⟩
  have hrun_p1setup : ∀ f'', execute cimg (2 + f'') m false = (do let z ← execute cimg f'' p1_s false; pure (z.charge 2 0)) := fun f'' => by
    rw [show 2 + f'' = 1 + (1 + f'') by omega,
        exec_step_one m p1_a _ _ (fetch_unpackCapInstrs 13 (by decide) m mpc) (ord_addi m _ _ _),
        exec_step_one p1_a p1_s _ _ (fetch_unpackCapInstrs 14 (by decide) p1_a (by dsimp only [p1_a, execInstrBr]; rw [pc_setPC, mpc, wordPC_add4])) (ord_addi p1_a _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
      hcyc_cap_lem 13 (by decide), hcyc_cap_lem 14 (by decide)]
  rw [show 158134 + fuel = 3 + (10 * 255 + (155581 + fuel)) by omega, hpre3 _, mrun,
      show 155581 + fuel = 2 + (155579 + fuel) by omega, hrun_p1setup _]
  simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]

private theorem cap_p2_setup (q1 : MachineState) (hq1 : q1.pc = wordPC 1868) :
    ∃ p2_s : MachineState,
      p2_s.pc = wordPC 1870 ∧
      p2_s.getReg .x6 = BitVec.ofNat 64 2 ∧
      p2_s.getReg .x18 = BitVec.ofNat 64 256 ∧
      p2_s.mem = q1.mem ∧
      (∀ r, r ≠ .x6 → r ≠ .x18 → p2_s.getReg r = q1.getReg r) ∧
      (∀ f'', execute cimg (2 + f'') q1 false = (do let z ← execute cimg f'' p2_s false; pure (z.charge 2 0))) := by
  let p2_a := execInstrBr q1 (.ADDI .x6 .x0 (BitVec.ofNat 12 2))
  let p2_s := execInstrBr p2_a (.ADDI .x18 .x0 (BitVec.ofNat 12 256))
  refine ⟨p2_s,
    by dsimp only [p2_s, p2_a, execInstrBr]; simp only [pc_setPC, hq1, wordPC_add4],
    by dsimp only [p2_s, p2_a, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x18), getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), se12_ofNat_lt 2 (by omega), getReg_x0]; rfl,
    by dsimp only [p2_s, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x18 ≠ .x0), se12_ofNat_lt 256 (by omega), getReg_x0]; rfl,
    rfl,
    fun r h6 h18 => by dsimp only [p2_s, p2_a, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h18, getReg_setReg_ne _ _ _ _ h6],
    fun f'' => by
      rw [show 2 + f'' = 1 + (1 + f'') by omega,
          exec_step_one q1 p2_a _ _ (fetch_unpackCapInstrs 40 (by decide) q1 hq1) (ord_addi q1 _ _ _),
          exec_step_one p2_a p2_s _ _ (fetch_unpackCapInstrs 41 (by decide) p2_a (by dsimp only [p2_a, execInstrBr]; rw [pc_setPC, hq1, wordPC_add4])) (ord_addi p2_a _ _ _)]
      simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
        hcyc_cap_lem 40 (by decide), hcyc_cap_lem 41 (by decide)]⟩

private theorem cap_epi_to_285 (u : MachineState) (proofBase proofLen : Nat) (origX1 : Word)
    (hupc : u.pc = wordPC 1912)
    (hux30 : u.getReg .x30 = BitVec.ofNat 64 STATE_BUF)
    (hux15 : u.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hux17 : u.getReg .x17 = BitVec.ofNat 64 proofLen)
    (husave : u.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = origX1) :
    ∃ t : MachineState,
      t.pc = wordPC 285 ∧
      t.mem = u.mem ∧
      t.getReg .x1 = origX1 ∧
      t.getReg .x5 = 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 64 ∧
      t.getReg .x13 = 0 ∧
      t.getReg .x21 = BitVec.ofNat 64 (proofBase + proofLen) ∧
      t.getReg .x22 = BitVec.ofNat 64 (proofBase + proofLen) ∧
      (∀ r, r ≠ .x1 → r ≠ .x5 → r ≠ .x11 → r ≠ .x13 → r ≠ .x21 → r ≠ .x22 → t.getReg r = u.getReg r) ∧
      (∀ f', execute cimg (7 + f') u false = (do let z ← execute cimg f' t false; pure (z.charge 7 0))) := by
  have hb24 := state_buf_off_valid 24 (Or.inr (Or.inr (Or.inr rfl)))
  have hx0 : ∀ (st : MachineState) v (r : Reg), (st.setReg .x0 v).getReg r = st.getReg r :=
    fun st v r => by simp [MachineState.setReg, MachineState.getReg]
  obtain ⟨e1, he1⟩ : ∃ x, x = execInstrBr u (.LD .x1 .x30 (BitVec.ofNat 12 24)) := ⟨_, rfl⟩
  have ep1 : e1.pc = wordPC 1913 := by rw [he1]; dsimp only [execInstrBr]; rw [pc_setPC, hupc, wordPC_add4]
  have em1 : e1.mem = u.mem := by rw [he1]; rfl
  have er1 : ∀ r, r ≠ .x1 → e1.getReg r = u.getReg r := fun r h => by
    rw [he1]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h]
  have e1_1 : e1.getReg .x1 = origX1 := by
    rw [he1]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x1 ≠ .x0), hux30, hb24.1, husave]
  obtain ⟨e2, he2⟩ : ∃ x, x = execInstrBr e1 (.ADDI .x5 .x0 (BitVec.ofNat 12 0)) := ⟨_, rfl⟩
  have ep2 : e2.pc = wordPC 1914 := by rw [he2]; dsimp only [execInstrBr]; rw [pc_setPC, ep1, wordPC_add4]
  have em2 : e2.mem = e1.mem := by rw [he2]; rfl
  have er2 : ∀ r, r ≠ .x5 → e2.getReg r = e1.getReg r := fun r h => by
    rw [he2]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h]
  have e2_5 : e2.getReg .x5 = 0 := by
    rw [he2]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x5 ≠ .x0), se12_ofNat_lt 0 (by omega), getReg_x0]; rfl
  obtain ⟨e3, he3⟩ : ∃ x, x = execInstrBr e2 (.ADDI .x11 .x0 (BitVec.ofNat 12 64)) := ⟨_, rfl⟩
  have ep3 : e3.pc = wordPC 1915 := by rw [he3]; dsimp only [execInstrBr]; rw [pc_setPC, ep2, wordPC_add4]
  have em3 : e3.mem = e2.mem := by rw [he3]; rfl
  have er3 : ∀ r, r ≠ .x11 → e3.getReg r = e2.getReg r := fun r h => by
    rw [he3]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h]
  have e3_11 : e3.getReg .x11 = BitVec.ofNat 64 64 := by
    rw [he3]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x11 ≠ .x0), se12_ofNat_lt 64 (by omega), getReg_x0]; rfl
  obtain ⟨e4, he4⟩ : ∃ x, x = execInstrBr e3 (.ADDI .x13 .x0 (BitVec.ofNat 12 0)) := ⟨_, rfl⟩
  have ep4 : e4.pc = wordPC 1916 := by rw [he4]; dsimp only [execInstrBr]; rw [pc_setPC, ep3, wordPC_add4]
  have em4 : e4.mem = e3.mem := by rw [he4]; rfl
  have er4 : ∀ r, r ≠ .x13 → e4.getReg r = e3.getReg r := fun r h => by
    rw [he4]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h]
  have e4_13 : e4.getReg .x13 = 0 := by
    rw [he4]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x13 ≠ .x0), se12_ofNat_lt 0 (by omega), getReg_x0]; rfl
  have e4_15 : e4.getReg .x15 = BitVec.ofNat 64 proofBase :=
    (er4 .x15 (by decide)).trans ((er3 .x15 (by decide)).trans ((er2 .x15 (by decide)).trans ((er1 .x15 (by decide)).trans hux15)))
  have e4_17 : e4.getReg .x17 = BitVec.ofNat 64 proofLen :=
    (er4 .x17 (by decide)).trans ((er3 .x17 (by decide)).trans ((er2 .x17 (by decide)).trans ((er1 .x17 (by decide)).trans hux17)))
  obtain ⟨e5, he5⟩ : ∃ x, x = execInstrBr e4 (.ADD .x21 .x15 .x17) := ⟨_, rfl⟩
  have ep5 : e5.pc = wordPC 1917 := by rw [he5]; dsimp only [execInstrBr]; rw [pc_setPC, ep4, wordPC_add4]
  have em5 : e5.mem = e4.mem := by rw [he5]; rfl
  have er5 : ∀ r, r ≠ .x21 → e5.getReg r = e4.getReg r := fun r h => by
    rw [he5]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h]
  have e5_21 : e5.getReg .x21 = BitVec.ofNat 64 (proofBase + proofLen) := by
    rw [he5]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x21 ≠ .x0), e4_15, e4_17, ← BitVec.ofNat_add]
  obtain ⟨e6, he6⟩ : ∃ x, x = execInstrBr e5 (.ADD .x22 .x15 .x17) := ⟨_, rfl⟩
  have ep6 : e6.pc = wordPC 1918 := by rw [he6]; dsimp only [execInstrBr]; rw [pc_setPC, ep5, wordPC_add4]
  have em6 : e6.mem = e5.mem := by rw [he6]; rfl
  have er6 : ∀ r, r ≠ .x22 → e6.getReg r = e5.getReg r := fun r h => by
    rw [he6]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h]
  have e6_22 : e6.getReg .x22 = BitVec.ofNat 64 (proofBase + proofLen) := by
    rw [he6]; dsimp only [execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x22 ≠ .x0), er5 .x15 (by decide), er5 .x17 (by decide), e4_15, e4_17, ← BitVec.ofNat_add]
  obtain ⟨t, ht⟩ : ∃ x, x = execInstrBr e6 (.JAL .x0 (BitVec.ofNat 21 2090620)) := ⟨_, rfl⟩
  have tp : t.pc = wordPC 285 := by rw [ht]; dsimp only [execInstrBr]; rw [pc_setPC, ep6]; exact se21_cap_to_285
  have tm : t.mem = e6.mem := by rw [ht]; dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
  have tr : ∀ r, t.getReg r = e6.getReg r := fun r => by rw [ht]; dsimp only [execInstrBr]; rw [getReg_setPC, hx0]
  refine ⟨t, tp, tm.trans (em6.trans (em5.trans (em4.trans (em3.trans (em2.trans em1))))),
    (tr .x1).trans ((er6 .x1 (by decide)).trans ((er5 .x1 (by decide)).trans ((er4 .x1 (by decide)).trans ((er3 .x1 (by decide)).trans ((er2 .x1 (by decide)).trans e1_1))))),
    (tr .x5).trans ((er6 .x5 (by decide)).trans ((er5 .x5 (by decide)).trans ((er4 .x5 (by decide)).trans ((er3 .x5 (by decide)).trans e2_5)))),
    (tr .x11).trans ((er6 .x11 (by decide)).trans ((er5 .x11 (by decide)).trans ((er4 .x11 (by decide)).trans e3_11))),
    (tr .x13).trans ((er6 .x13 (by decide)).trans ((er5 .x13 (by decide)).trans e4_13)),
    (tr .x21).trans ((er6 .x21 (by decide)).trans e5_21),
    (tr .x22).trans e6_22,
    fun r h1' h5 h11 h13 h21 h22 =>
      (tr r).trans ((er6 r h22).trans ((er5 r h21).trans ((er4 r h13).trans ((er3 r h11).trans ((er2 r h5).trans (er1 r h1')))))),
    fun f' => by
      have st1 : ∀ f, execute cimg (1 + f) u false = (do let z ← execute cimg f e1 false; pure (z.charge 1 0)) := fun f => by
        rw [exec_step_one u _ _ f (fetch_unpackCapInstrs 84 (by decide) u hupc) (ord_ld u _ _ _ (by rw [hux30]; exact hb24.2.1) (by rw [hux30]; exact hb24.2.2)), ← he1]; rfl
      have st2 : ∀ f, execute cimg (1 + f) e1 false = (do let z ← execute cimg f e2 false; pure (z.charge 1 0)) := fun f => by
        rw [exec_step_one e1 _ _ f (fetch_unpackCapInstrs 85 (by decide) e1 ep1) (ord_addi e1 _ _ _), ← he2]; rfl
      have st3 : ∀ f, execute cimg (1 + f) e2 false = (do let z ← execute cimg f e3 false; pure (z.charge 1 0)) := fun f => by
        rw [exec_step_one e2 _ _ f (fetch_unpackCapInstrs 86 (by decide) e2 ep2) (ord_addi e2 _ _ _), ← he3]; rfl
      have st4 : ∀ f, execute cimg (1 + f) e3 false = (do let z ← execute cimg f e4 false; pure (z.charge 1 0)) := fun f => by
        rw [exec_step_one e3 _ _ f (fetch_unpackCapInstrs 87 (by decide) e3 ep3) (ord_addi e3 _ _ _), ← he4]; rfl
      have st5 : ∀ f, execute cimg (1 + f) e4 false = (do let z ← execute cimg f e5 false; pure (z.charge 1 0)) := fun f => by
        rw [exec_step_one e4 _ _ f (fetch_unpackCapInstrs 88 (by decide) e4 ep4) (ord_add e4 _ _ _), ← he5]; rfl
      have st6 : ∀ f, execute cimg (1 + f) e5 false = (do let z ← execute cimg f e6 false; pure (z.charge 1 0)) := fun f => by
        rw [exec_step_one e5 _ _ f (fetch_unpackCapInstrs 89 (by decide) e5 ep5) (ord_add e5 _ _ _), ← he6]; rfl
      have st7 : ∀ f, execute cimg (1 + f) e6 false = (do let z ← execute cimg f t false; pure (z.charge 1 0)) := fun f => by
        rw [exec_step_one e6 _ _ f (fetch_unpackCapInstrs 90 (by decide) e6 ep6) (ord_jal e6 _ _), ← ht]; rfl
      rw [show 7 + f' = 1 + (1 + (1 + (1 + (1 + (1 + (1 + f')))))) by omega,
          st1, st2, st3, st4, st5, st6, st7]
      simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]⟩

set_option maxRecDepth 8192 in
/-- Complete `unpack_cap` execution (`ch[1828..1919)` → `wordPC 285` or `.failure`):
propagates marks `255 → 1`, unpacks Pass 1 (`capD8Nodes`, `229`b) and Pass 2 (`capHiNodes`, `238`b),
enforces exact stream length and zero canonical padding, restores `x1`, sets
`x5 = 0, x11 = 64, x13 = 0, x21 = x22 = proofBase + proofLen`, and jumps to `wordPC 285`. -/
theorem unpack_cap_run (s : MachineState) (ordered : List Index)
    (streamBase startBit proofBase proofLen : Nat) (origX1 : Word) (streamBytes : List Byte) (fuel : Nat)
    (hpc : s.pc = wordPC 1828)
    (hx1 : s.getReg .x1 = origX1)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hxs : s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
    (hxb : s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 startBit)
    (hmarks_d8 : ∀ g, 256 ≤ g → g < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = if markOf ordered g then 1 else 0)
    (hstream_end : proofBase + proofLen = streamBase + streamBytes.length)
    (hbytes : ∀ k < streamBytes.length, s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0)
    (hs_ge : STATE_BUF + 32 ≤ streamBase)
    (hend_fit : proofBase + proofLen + 8 ≤ MEM_CAP)
    (hbp_le : startBit ≤ 8 * streamBytes.length) :
    let d8 := capD8Nodes ordered
    let hi := capHiNodes ordered
    let midBit := startBit + 229 * d8.length
    let endBit := midBit + 238 * hi.length
    let totalBound := 158134
    let okCond :=
      endBit ≤ 8 * streamBytes.length ∧
      streamBase + (endBit + 7) / 8 = proofBase + proofLen ∧
      (endBit % 8 ≠ 0 → (s.getByte (BitVec.ofNat 64 (streamBase + endBit / 8))).toNat >>> (endBit % 8) = 0)
    (¬ okCond →
      ∃ z : Execution, execute cimg (totalBound + fuel) s false = pure z ∧
        z.exit = .failure ∧ z.cycles ≤ totalBound ∧ z.oracleCalls = 0) ∧
    (okCond →
      ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ totalBound ∧
        t.pc = wordPC 285 ∧
        t.getReg .x1 = origX1 ∧
        t.getReg .x5 = 0 ∧
        t.getReg .x11 = BitVec.ofNat 64 64 ∧
        t.getReg .x13 = 0 ∧
        t.getReg .x21 = BitVec.ofNat 64 (proofBase + proofLen) ∧
        t.getReg .x22 = BitVec.ofNat 64 (proofBase + proofLen) ∧
        t.getReg .x25 = BitVec.ofNat 64 NODE_BUF ∧
        t.getReg .x26 = BitVec.ofNat 64 MARK_BUF ∧
        (∀ n, 1 ≤ n → n < 512 →
          t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0) ∧
        (∀ idx, idx < d8.length →
          readBuf32 t (NODE_BUF + 32 * d8.getD idx 0) =
            BitVec.ofNat 256 (natOfBits (capNodeBits streamBytes (startBit + 229 * idx) 229))) ∧
        (∀ idx, idx < hi.length →
          readBuf32 t (NODE_BUF + 32 * hi.getD idx 0) =
            BitVec.ofNat 256 (natOfBits (capNodeBits streamBytes (midBit + 238 * idx) 238))) ∧
        (∀ n, 256 ≤ n → n < 512 → markOf ordered n = true →
          readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
        (∀ n, 1 ≤ n → n < 512 → n ∉ d8 → n ∉ hi →
          readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
        (∀ addr, STATE_BUF + 32 ≤ addr → addr + 32 ≤ MEM_CAP →
          readBuf32 t addr = readBuf32 s addr) ∧
        (∀ r, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
              r ≠ .x13 → r ≠ .x14 → r ≠ .x18 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 →
              r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
        execute cimg (totalBound + fuel) s false =
          (do let z ← execute cimg (fuel + (totalBound - cyc)) t false; pure (z.charge cyc 0))) := by
  intro d8 hi midBit endBit totalBound okCond
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  obtain ⟨p1_s, hp1_pc, hp1_x6, hp1_x18, hp1_x30, hp1_save, mmarks, hp1_mem, hp1_reg, hpre_p1⟩ :=
    cap_entry_to_p1 s ordered origX1 fuel hpc hx1 hx26 hmarks_d8
  have hne_sb_mk : ∀ off, (off = 8 ∨ off = 16 ∨ off = 24) → ∀ n, 1 ≤ n → n < 512 →
      BitVec.ofNat 64 (STATE_BUF + off) ≠ BitVec.ofNat 64 (MARK_BUF + 8 * n) := by
    intro off hoff n h1 h2 heq; have := congrArg BitVec.toNat heq
    rcases hoff with rfl|rfl|rfl <;> (rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num), Nat.mod_eq_of_lt (by unfold MARK_BUF; omega)] at this; unfold STATE_BUF MARK_BUF at this; omega)
  have hbytes_p1 : ∀ k < streamBytes.length, p1_s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0 := by
    intro k hk; unfold MachineState.getByte
    rw [hp1_mem _ (fun n h1 h2 => alignToDword_ne_of_ge (streamBase + k) (MARK_BUF + 8 * n) (by have hmc : MEM_CAP = 2 ^ 36 := rfl; omega)
          (by unfold MARK_BUF STATE_BUF at *; omega) (by unfold MARK_BUF; omega))
        (alignToDword_ne_of_ge (streamBase + k) (STATE_BUF + 24) (by have hmc : MEM_CAP = 2 ^ 36 := rfl; omega) (by unfold STATE_BUF at *; omega) (by unfold STATE_BUF; norm_num))]
    exact hbytes k hk
  have hne8_24 : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 24) := by decide
  have hne16_24 : BitVec.ofNat 64 (STATE_BUF + 16) ≠ BitVec.ofNat 64 (STATE_BUF + 24) := by decide
  have hpass1 := cap_pass_loop p1_s ordered false 256 streamBase startBit proofBase proofLen streamBytes
    (77499 + fuel) (by decide) (by decide) hp1_pc hp1_x6 hp1_x18
    ((hp1_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25)
    ((hp1_reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26)
    ((hp1_reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15)
    ((hp1_reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17)
    (by rw [hp1_mem _ (fun n h1 h2 => hne_sb_mk 8 (Or.inl rfl) n h1 (by omega)) hne8_24]; exact hxs)
    (by rw [hp1_mem _ (fun n h1 h2 => hne_sb_mk 16 (Or.inr (Or.inl rfl)) n h1 (by omega)) hne16_24]; exact hxb)
    mmarks hstream_end hbytes_p1 (by omega) hend_fit hbp_le
  -- Helper: show frame inequalities for node buffers
  have hne_sb_nd : ∀ off, (off = 8 ∨ off = 16 ∨ off = 24) → ∀ n, n < 512 → ∀ kw < 4,
      BitVec.ofNat 64 (STATE_BUF + off) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw) := by
    intro off hoff n hn kw hkw heq; have := congrArg BitVec.toNat heq
    rcases hoff with rfl|rfl|rfl <;> (rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num), Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this; unfold STATE_BUF NODE_BUF at this; omega)
  have hne_mk_nd : ∀ m, 1 ≤ m → m < 512 → ∀ n, n < 512 → ∀ kw < 4,
      BitVec.ofNat 64 (MARK_BUF + 8 * m) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw) := by
    intro m hm1 hm2 n hn kw hkw heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MARK_BUF; omega), Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this; unfold MARK_BUF NODE_BUF at this; omega
  have hne_nd_nd' : ∀ n1 n2, n1 < 512 → n2 < 512 → n1 ≠ n2 → ∀ kw1 < 4, ∀ kw2 < 4,
      BitVec.ofNat 64 (NODE_BUF + 32 * n1 + 8 * kw1) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n2 + 8 * kw2) := by
    intro n1 n2 h1 h2 hne kw1 hk1 kw2 hk2 heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold NODE_BUF; omega),
        Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this
    omega
  have hmem_d8_lt : ∀ n ∈ d8, 256 ≤ n ∧ n < 512 := by
    intro n hn; have := List.mem_of_mem_filter hn
    rw [List.mem_map] at this; obtain ⟨i, hi, rfl⟩ := this
    rw [List.mem_range] at hi; omega
  have hmem_hi_lt' : ∀ n ∈ (((List.range (256 - 2)).map (· + 2)).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1))), 2 ≤ n ∧ n < 256 := by
    intro n hn; have := List.mem_of_mem_filter hn
    rw [List.mem_map] at this; obtain ⟨i, hi', rfl⟩ := this
    rw [List.mem_range] at hi'; omega
  have hmem_hi_lt : ∀ n ∈ hi, 2 ≤ n ∧ n < 256 := by
    intro n hn; have := List.mem_of_mem_filter hn
    rw [List.mem_map] at this; obtain ⟨i, hi', rfl⟩ := this
    rw [List.mem_range] at hi'; omega
  have hhi_len_le : hi.length ≤ 254 := by
    have := List.length_filter_le (fun n => !markOf ordered n && markOf ordered (n ^^^ 1)) ((List.range 254).map (· + 2))
    simp only [List.length_map, List.length_range] at this; exact this
  have hd8_len_le : d8.length ≤ 256 := by
    have := List.length_filter_le (fun n => !markOf ordered n && markOf ordered (n ^^^ 1)) ((List.range 256).map (· + 256))
    simp only [List.length_map, List.length_range] at this; exact this
  have hmid_le : midBit ≤ 8 * streamBytes.length → True := fun _ => trivial
  have hpass1_nodes_eq : capPassNodes ordered false = d8 := capPassNodes_false ordered
  have hpass2_nodes_eq : capPassNodes ordered true = hi := capPassNodes_true ordered
  -- Split on okCond: failure vs success
  constructor
  · intro hnot_ok
    by_cases h1 : midBit ≤ 8 * streamBytes.length
    · obtain ⟨q1, cq1, hcq1, q1pc, q1xb, q1nodes, q1mem, q1reg, q1run⟩ := hpass1.2 (by
        show startBit + 229 * (((List.range (512 - 256)).map (· + 256)).filter _).length ≤ 8 * streamBytes.length
        simpa [midBit, d8, capD8Nodes] using h1)
      obtain ⟨p2_s, hp2_pc, hp2_x6, hp2_x18, hp2_q1mem, hp2_q1reg, hrun_p2s⟩ := cap_p2_setup q1 (by simpa using q1pc)
      have hp2_reg : ∀ r, r ≠ .x1 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 →
          r ≠ .x18 → r ≠ .x20 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → p2_s.getReg r = s.getReg r :=
        fun r h1' h6 h7 h10 h12 h14 h18 h20 h28 h29 h30 h31 =>
          (hp2_q1reg r h6 h18).trans ((q1reg r h1' h6 h7 h10 h12 h14 h20 h28 h29 h30 h31).trans (hp1_reg r h6 h7 h18 h28 h29 h30))
      have hp2_mem : ∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 16) →
          (∀ n ∈ d8, ∀ kw < 4, a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw)) →
          p2_s.getMem a = p1_s.getMem a := fun a hs16 hnd => by
        rw [show p2_s.getMem a = q1.getMem a by simp [MachineState.getMem, hp2_q1mem]]
        exact q1mem a hs16 (by simpa [d8, capD8Nodes] using hnd)
      have hp2_bytes : ∀ k < streamBytes.length, p2_s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0 := by
        intro k hk; unfold MachineState.getByte
        rw [hp2_mem _ (alignToDword_ne_of_ge (streamBase + k) (STATE_BUF + 16) (by omega) (by omega) (by unfold STATE_BUF; norm_num))
          (fun n hn kw hkw => alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * n + 8 * kw) (by omega)
            (by have := (hmem_d8_lt n hn).2; unfold NODE_BUF STATE_BUF at *; omega)
            (by have := (hmem_d8_lt n hn).2; unfold NODE_BUF; omega))]
        exact hbytes_p1 k hk
      have hp2_marks : ∀ n, 1 ≤ n → n < 512 →
          p2_s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0 := fun n hn1 hn2 => by
        rw [hp2_mem _ (hne_sb_mk 16 (Or.inr (Or.inl rfl)) n hn1 hn2).symm
          (fun n' hn' kw hkw => hne_mk_nd n hn1 hn2 n' (hmem_d8_lt n' hn').2 kw hkw)]
        exact mmarks n hn1 hn2
      have hp2_xs : p2_s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase := by
        rw [hp2_mem _ (by decide : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 16))
          (fun n hn kw hkw => hne_sb_nd 8 (Or.inl rfl) n (hmem_d8_lt n hn).2 kw hkw),
          hp1_mem _ (fun n h1' h2' => hne_sb_mk 8 (Or.inl rfl) n h1' (by omega)) hne8_24]
        exact hxs
      have hmid_eq : startBit + 229 * (((List.range (512 - 256)).map (· + 256)).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1))).length = midBit := by
        simp [midBit, d8, capD8Nodes]
      have hpass2 := cap_pass_loop p2_s ordered true 2 streamBase midBit proofBase proofLen streamBytes
        (27 + fuel + (78080 - cq1)) (by decide) (by decide) hp2_pc hp2_x6 hp2_x18
        ((hp2_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25)
        ((hp2_reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26)
        ((hp2_reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15)
        ((hp2_reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17)
        hp2_xs (by rw [show p2_s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = q1.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) by simp [MachineState.getMem, hp2_q1mem]]; simp only [midBit, d8, capD8Nodes, Bool.false_eq_true, ↓reduceIte] at q1xb ⊢; exact q1xb) hp2_marks hstream_end hp2_bytes (by omega) hend_fit h1
      have hrun_to_p2 : execute cimg (158134 + fuel) s false =
          (do let z ← execute cimg (77497 + fuel + (78080 - cq1)) p2_s false; pure (z.charge (2555 + cq1 + 2) 0)) := by
        simp only [↓reduceIte, Bool.false_eq_true] at q1run
        rw [hpre_p1,
            show 155579 + fuel = 305 * (512 - 256) + (77499 + fuel) by omega, q1run,
            show 77499 + fuel + (305 * (512 - 256) - cq1) = 2 + (77497 + fuel + (78080 - cq1)) by omega, hrun_p2s _]
        simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero, ← Nat.add_assoc]
      by_cases h2 : endBit ≤ 8 * streamBytes.length
      · obtain ⟨q2, cq2, hcq2, q2pc, q2xb, q2nodes, q2mem, q2reg, q2run⟩ := hpass2.2 (by
          show midBit + 238 * (((List.range (256 - 2)).map (· + 2)).filter _).length ≤ 8 * streamBytes.length
          simpa [endBit, hi, capHiNodes] using h2)
        have hend_eq : midBit + 238 * (((List.range (256 - 2)).map (· + 2)).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1))).length = endBit := by
          simp [endBit, hi, capHiNodes]
        have hq2_xs : q2.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase := by
          rw [q2mem _ (by decide : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 16))
            (fun n hn kw hkw => hne_sb_nd 8 (Or.inl rfl) n (by have := (hmem_hi_lt' n hn).2; omega) kw hkw)]
          exact hp2_xs
        have hq2_bytes : ∀ k < streamBytes.length, q2.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0 := by
          intro k hk; unfold MachineState.getByte
          rw [q2mem _ (alignToDword_ne_of_ge (streamBase + k) (STATE_BUF + 16) (by omega) (by omega) (by unfold STATE_BUF; norm_num))
            (fun n hn kw hkw => alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * n + 8 * kw) (by omega)
              (by have := (hmem_hi_lt' n hn).2; unfold NODE_BUF STATE_BUF at *; omega)
              (by have := (hmem_hi_lt' n hn).2; unfold NODE_BUF; omega))]
          exact hp2_bytes k hk
        have hpad_bad : ¬ (streamBase + (endBit + 7) / 8 = proofBase + proofLen ∧
            (endBit % 8 ≠ 0 → (q2.getByte (BitVec.ofNat 64 (streamBase + endBit / 8))).toNat >>> (endBit % 8) = 0)) := by
          intro ⟨hl, hp⟩; apply hnot_ok; refine ⟨h2, hl, fun hmod => ?_⟩
          have hlt_len : endBit / 8 < streamBytes.length := by omega
          rw [hbytes _ hlt_len, ← hq2_bytes _ hlt_len]; exact hp hmod
        have hpad := cap_pad_check_spec q2 streamBase endBit proofBase proofLen (by simpa using q2pc)
          ((q2reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hp2_reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15))
          ((q2reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hp2_reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17))
          hq2_xs (by simpa [hend_eq] using q2xb) (by omega) (by omega) (by omega) (by omega)
          (7 + fuel + (78080 - cq1) + (77470 - cq2))
        obtain ⟨zf, hzf, hze, hzc, hzo⟩ := hpad.1 hpad_bad
        simp only [↓reduceIte, Bool.false_eq_true] at hcq1 hcq2 q2run
        refine ⟨zf.charge (2555 + cq1 + 2 + cq2) 0, ?_, hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
        rw [show totalBound + fuel = 158134 + fuel from rfl, hrun_to_p2,
            show 77497 + fuel + (78080 - cq1) = 305 * (256 - 2) + (27 + fuel + (78080 - cq1)) by omega, q2run,
            show 27 + fuel + (78080 - cq1) + (305 * (256 - 2) - cq2) = 20 + (7 + fuel + (78080 - cq1) + (77470 - cq2)) by omega, hzf]
        simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
      · obtain ⟨zf, hzf, hze, hzc, hzo⟩ := hpass2.1 (by
          show ¬ midBit + 238 * (((List.range (256 - 2)).map (· + 2)).filter _).length ≤ 8 * streamBytes.length
          simpa [endBit, hi, capHiNodes] using h2)
        simp only [↓reduceIte, Bool.false_eq_true] at hcq1 hzf hzc
        refine ⟨zf.charge (2555 + cq1 + 2) 0, ?_, hze, by dsimp only [Execution.charge, totalBound]; omega, by dsimp only [Execution.charge]; omega⟩
        rw [show totalBound + fuel = 158134 + fuel from rfl, hrun_to_p2,
            show 77497 + fuel + (78080 - cq1) = 305 * (256 - 2) + (27 + fuel + (78080 - cq1)) by omega, hzf]
        simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
    · obtain ⟨zf, hzf, hze, hzc, hzo⟩ := hpass1.1 (by
        show ¬ startBit + 229 * (((List.range (512 - 256)).map (· + 256)).filter _).length ≤ 8 * streamBytes.length
        simpa [midBit, d8, capD8Nodes] using h1)
      simp only [↓reduceIte, Bool.false_eq_true] at hzf hzc
      refine ⟨zf.charge 2555 0, ?_, hze, by dsimp only [Execution.charge, totalBound]; omega, by dsimp only [Execution.charge]; omega⟩
      rw [show totalBound + fuel = 158134 + fuel from rfl, hpre_p1,
          show 155579 + fuel = 305 * (512 - 256) + (77499 + fuel) by omega, hzf]
      simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
  · intro ⟨h2, hlen, hpad_ok⟩
    have h1 : midBit ≤ 8 * streamBytes.length := by omega
    obtain ⟨q1, cq1, hcq1, q1pc, q1xb, q1nodes, q1mem, q1reg, q1run⟩ := hpass1.2 (by
      show startBit + 229 * (((List.range (512 - 256)).map (· + 256)).filter _).length ≤ 8 * streamBytes.length
      simpa [midBit, d8, capD8Nodes] using h1)
    obtain ⟨p2_s, hp2_pc, hp2_x6, hp2_x18, hp2_q1mem, hp2_q1reg, hrun_p2s⟩ := cap_p2_setup q1 (by simpa using q1pc)
    have hp2_reg : ∀ r, r ≠ .x1 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 →
        r ≠ .x18 → r ≠ .x20 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → p2_s.getReg r = s.getReg r :=
      fun r h1' h6 h7 h10 h12 h14 h18 h20 h28 h29 h30 h31 =>
        (hp2_q1reg r h6 h18).trans ((q1reg r h1' h6 h7 h10 h12 h14 h20 h28 h29 h30 h31).trans (hp1_reg r h6 h7 h18 h28 h29 h30))
    have hp2_mem : ∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 16) →
        (∀ n ∈ d8, ∀ kw < 4, a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw)) →
        p2_s.getMem a = p1_s.getMem a := fun a hs16 hnd => by
      rw [show p2_s.getMem a = q1.getMem a by simp [MachineState.getMem, hp2_q1mem]]
      exact q1mem a hs16 (by simpa [d8, capD8Nodes] using hnd)
    have hp2_bytes : ∀ k < streamBytes.length, p2_s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0 := by
      intro k hk; unfold MachineState.getByte
      rw [hp2_mem _ (alignToDword_ne_of_ge (streamBase + k) (STATE_BUF + 16) (by omega) (by omega) (by unfold STATE_BUF; norm_num))
        (fun n hn kw hkw => alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * n + 8 * kw) (by omega)
          (by have := (hmem_d8_lt n hn).2; unfold NODE_BUF STATE_BUF at *; omega)
          (by have := (hmem_d8_lt n hn).2; unfold NODE_BUF; omega))]
      exact hbytes_p1 k hk
    have hp2_marks : ∀ n, 1 ≤ n → n < 512 →
        p2_s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0 := fun n hn1 hn2 => by
      rw [hp2_mem _ (hne_sb_mk 16 (Or.inr (Or.inl rfl)) n hn1 hn2).symm
        (fun n' hn' kw hkw => hne_mk_nd n hn1 hn2 n' (hmem_d8_lt n' hn').2 kw hkw)]
      exact mmarks n hn1 hn2
    have hp2_xs : p2_s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase := by
      rw [hp2_mem _ (by decide : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 16))
        (fun n hn kw hkw => hne_sb_nd 8 (Or.inl rfl) n (hmem_d8_lt n hn).2 kw hkw),
        hp1_mem _ (fun n h1' h2' => hne_sb_mk 8 (Or.inl rfl) n h1' (by omega)) hne8_24]
      exact hxs
    have hmid_eq : startBit + 229 * (((List.range (512 - 256)).map (· + 256)).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1))).length = midBit := by
      simp [midBit, d8, capD8Nodes]
    have hpass2 := cap_pass_loop p2_s ordered true 2 streamBase midBit proofBase proofLen streamBytes
      (27 + fuel + (78080 - cq1)) (by decide) (by decide) hp2_pc hp2_x6 hp2_x18
      ((hp2_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25)
      ((hp2_reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26)
      ((hp2_reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15)
      ((hp2_reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17)
      hp2_xs (by rw [show p2_s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = q1.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) by simp [MachineState.getMem, hp2_q1mem]]; simp only [midBit, d8, capD8Nodes, Bool.false_eq_true, ↓reduceIte] at q1xb ⊢; exact q1xb) hp2_marks hstream_end hp2_bytes (by omega) hend_fit h1
    obtain ⟨q2, cq2, hcq2, q2pc, q2xb, q2nodes, q2mem, q2reg, q2run⟩ := hpass2.2 (by
      show midBit + 238 * (((List.range (256 - 2)).map (· + 2)).filter _).length ≤ 8 * streamBytes.length
      simpa [endBit, hi, capHiNodes] using h2)
    have hend_eq : midBit + 238 * (((List.range (256 - 2)).map (· + 2)).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1))).length = endBit := by
      simp [endBit, hi, capHiNodes]
    have hq2_xs : q2.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase := by
      rw [q2mem _ (by decide : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 16))
        (fun n hn kw hkw => hne_sb_nd 8 (Or.inl rfl) n (by have := (hmem_hi_lt' n hn).2; omega) kw hkw)]
      exact hp2_xs
    have hq2_bytes : ∀ k < streamBytes.length, q2.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0 := by
      intro k hk; unfold MachineState.getByte
      rw [q2mem _ (alignToDword_ne_of_ge (streamBase + k) (STATE_BUF + 16) (by omega) (by omega) (by unfold STATE_BUF; norm_num))
        (fun n hn kw hkw => alignToDword_ne_of_ge (streamBase + k) (NODE_BUF + 32 * n + 8 * kw) (by omega)
          (by have := (hmem_hi_lt' n hn).2; unfold NODE_BUF STATE_BUF at *; omega)
          (by have := (hmem_hi_lt' n hn).2; unfold NODE_BUF; omega))]
      exact hp2_bytes k hk
    have hpad_q2 : endBit % 8 ≠ 0 → (q2.getByte (BitVec.ofNat 64 (streamBase + endBit / 8))).toNat >>> (endBit % 8) = 0 := by
      intro hmod; have hlt_len : endBit / 8 < streamBytes.length := by omega
      rw [hq2_bytes _ hlt_len, ← hbytes _ hlt_len]; exact hpad_ok hmod
    have hpad := cap_pad_check_spec q2 streamBase endBit proofBase proofLen (by simpa using q2pc)
      ((q2reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hp2_reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15))
      ((q2reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hp2_reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17))
      hq2_xs (by simpa [hend_eq] using q2xb) (by omega) (by omega) (by omega) (by omega)
      (7 + fuel + (78080 - cq1) + (77470 - cq2))
    obtain ⟨u, cu, hcu, upc, ux30, ureg, umem, urun⟩ := hpad.2 ⟨hlen, hpad_q2⟩
    have hu_15 : u.getReg .x15 = BitVec.ofNat 64 proofBase :=
      (ureg .x15 (by decide) (by decide) (by decide) (by decide)).trans
        ((q2reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hp2_reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15))
    have hu_17 : u.getReg .x17 = BitVec.ofNat 64 proofLen :=
      (ureg .x17 (by decide) (by decide) (by decide) (by decide)).trans
        ((q2reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hp2_reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17))
    have hu_save : u.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = origX1 := by
      have : u.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = q2.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) := by
        simp [MachineState.getMem, umem]
      rw [this,
          q2mem _ (by decide : BitVec.ofNat 64 (STATE_BUF + 24) ≠ BitVec.ofNat 64 (STATE_BUF + 16))
            (fun n hn kw hkw => hne_sb_nd 24 (Or.inr (Or.inr rfl)) n (by have := (hmem_hi_lt' n hn).2; omega) kw hkw),
          hp2_mem _ (by decide : BitVec.ofNat 64 (STATE_BUF + 24) ≠ BitVec.ofNat 64 (STATE_BUF + 16))
            (fun n hn kw hkw => hne_sb_nd 24 (Or.inr (Or.inr rfl)) n (hmem_d8_lt n hn).2 kw hkw),
          hp1_save]
    obtain ⟨t, ht_pc, ht_umem, ht_x1, ht_x5, ht_x11, ht_x13, ht_x21, ht_x22, ht_reg, hrun_epi⟩ :=
      cap_epi_to_285 u proofBase proofLen origX1 upc ux30 hu_15 hu_17 hu_save
    have ht_mem : t.mem = q2.mem := ht_umem.trans umem
    refine ⟨t, 2555 + cq1 + 2 + cq2 + cu + 7, by simp only [↓reduceIte, Bool.false_eq_true] at hcq1 hcq2; omega, ht_pc, ht_x1, ht_x5, ht_x11, ht_x13, ht_x21, ht_x22, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ureg .x25 (by decide) (by decide) (by decide) (by decide),
          q2reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hp2_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx25]
    · rw [ht_reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ureg .x26 (by decide) (by decide) (by decide) (by decide),
          q2reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hp2_reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx26]
    · intro n hn1 hn2
      have : t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = q2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) := by simp [MachineState.getMem, ht_mem]
      rw [this, q2mem _ (hne_sb_mk 16 (Or.inr (Or.inl rfl)) n hn1 hn2).symm
        (fun n' hn' kw hkw => hne_mk_nd n hn1 hn2 n' (by have := (hmem_hi_lt' n' hn').2; omega) kw hkw)]
      exact hp2_marks n hn1 hn2
    · intro idx hidx; clear hpad_ok hpad_q2 hlen h2
      have hidx_n := hmem_d8_lt (d8.getD idx 0) (by rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem _)
      have hfr_d8 : readBuf32 t (NODE_BUF + 32 * d8.getD idx 0) = readBuf32 q1 (NODE_BUF + 32 * d8.getD idx 0) := by
        apply readBuffer_congr; intro i hi'
        have hne_sb16 : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * d8.getD idx 0 + i)) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by
          rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
          have h1' : NODE_BUF + 32 * d8.getD idx 0 + i - (NODE_BUF + 32 * d8.getD idx 0 + i) % 8 < 2 ^ 64 := by unfold NODE_BUF; omega
          have h2' : STATE_BUF + 16 < 2 ^ 64 := by unfold STATE_BUF; norm_num
          rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at this; unfold NODE_BUF STATE_BUF at this; omega
        have hne_hi : ∀ n ∈ (((List.range (256 - 2)).map (· + 2)).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1))),
            ∀ kw < 4, alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * d8.getD idx 0 + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n + 8 * kw) := by
          intro n hn kw hkw
          have hnt := hmem_hi_lt' n hn
          rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold NODE_BUF; omega), Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this
          unfold NODE_BUF at this; omega
        unfold MachineState.getByte
        have htm : t.getMem (alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * d8.getD idx 0 + i))) =
            q2.getMem (alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * d8.getD idx 0 + i))) := by simp [MachineState.getMem, ht_mem]
        rw [htm, q2mem _ hne_sb16 hne_hi]; simp [MachineState.getMem, hp2_q1mem]
      rw [hfr_d8]; exact q1nodes idx (by simpa [d8, capD8Nodes] using hidx)
    · intro idx hidx
      have hfr_hi : readBuf32 t (NODE_BUF + 32 * hi.getD idx 0) = readBuf32 q2 (NODE_BUF + 32 * hi.getD idx 0) := by
        apply readBuffer_congr; intro i _; unfold MachineState.getByte; simp [MachineState.getMem, ht_mem]
      rw [hfr_hi]; simpa [hend_eq, hmid_eq, hi, capHiNodes] using q2nodes idx (by simpa [hi, capHiNodes] using hidx)
    · intro n hn1 hn2 hmn; clear hpad_ok hpad_q2 hlen h2
      apply readBuffer_congr; intro i hi'
      have hne_sb16 : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by
        rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        have h1' : NODE_BUF + 32 * n + i - (NODE_BUF + 32 * n + i) % 8 < 2 ^ 64 := by unfold NODE_BUF; omega
        have h3' : STATE_BUF + 16 < 2 ^ 64 := by unfold STATE_BUF; norm_num
        rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h3'] at this; unfold NODE_BUF STATE_BUF at this; omega
      have hne_sb24 : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (STATE_BUF + 24) := by
        rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        have h1' : NODE_BUF + 32 * n + i - (NODE_BUF + 32 * n + i) % 8 < 2 ^ 64 := by unfold NODE_BUF; omega
        have h2' : STATE_BUF + 24 < 2 ^ 64 := by unfold STATE_BUF; norm_num
        rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at this; unfold NODE_BUF STATE_BUF at this; omega
      have hne_mk' : ∀ m, 1 ≤ m → m ≤ 255 → alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (MARK_BUF + 8 * m) := by
        intro m hm1 hm2; rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        have h1' : NODE_BUF + 32 * n + i - (NODE_BUF + 32 * n + i) % 8 < 2 ^ 64 := by unfold NODE_BUF; omega
        have h2' : MARK_BUF + 8 * m < 2 ^ 64 := by unfold MARK_BUF; omega
        rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at this; unfold NODE_BUF MARK_BUF at this; omega
      have hne_d8 : ∀ n' ∈ d8, ∀ kw < 4, alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n' + 8 * kw) := by
        intro n' hn' kw hkw
        have hne_n : n ≠ n' := by intro heq; subst heq; have := (List.mem_filter.mp hn').2; simp [hmn] at this
        rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        have h1' : NODE_BUF + 32 * n + i - (NODE_BUF + 32 * n + i) % 8 < 2 ^ 64 := by unfold NODE_BUF; omega
        have h2' : NODE_BUF + 32 * n' + 8 * kw < 2 ^ 64 := by unfold NODE_BUF; have := (hmem_d8_lt n' hn').2; omega
        rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at this; omega
      have hne_hi' : ∀ n' ∈ (((List.range (256 - 2)).map (· + 2)).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1))),
          ∀ kw < 4, alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n' + 8 * kw) := by
        intro n' hn' kw hkw
        have hnt := hmem_hi_lt' n' hn'
        rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold NODE_BUF; omega), Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this
        unfold NODE_BUF at this; omega
      unfold MachineState.getByte
      have htm : t.getMem (alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i))) =
          q2.getMem (alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i))) := by simp [MachineState.getMem, ht_mem]
      rw [htm, q2mem _ hne_sb16 hne_hi', hp2_mem _ hne_sb16 hne_d8, hp1_mem _ hne_mk' hne_sb24]
    · intro n hn1 hn2 hnd8 hnhi; clear hpad_ok hpad_q2 hlen h2
      apply readBuffer_congr; intro i hi'
      have hne_sb16 : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by
        rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        have h1' : NODE_BUF + 32 * n + i - (NODE_BUF + 32 * n + i) % 8 < 2 ^ 64 := by unfold NODE_BUF; omega
        have h3' : STATE_BUF + 16 < 2 ^ 64 := by unfold STATE_BUF; norm_num
        rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h3'] at this; unfold NODE_BUF STATE_BUF at this; omega
      have hne_sb24 : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (STATE_BUF + 24) := by
        rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        have h1' : NODE_BUF + 32 * n + i - (NODE_BUF + 32 * n + i) % 8 < 2 ^ 64 := by unfold NODE_BUF; omega
        have h2' : STATE_BUF + 24 < 2 ^ 64 := by unfold STATE_BUF; norm_num
        rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at this; unfold NODE_BUF STATE_BUF at this; omega
      have hne_mk' : ∀ m, 1 ≤ m → m ≤ 255 → alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (MARK_BUF + 8 * m) := by
        intro m hm1 hm2; rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        have h1' : NODE_BUF + 32 * n + i - (NODE_BUF + 32 * n + i) % 8 < 2 ^ 64 := by unfold NODE_BUF; omega
        have h2' : MARK_BUF + 8 * m < 2 ^ 64 := by unfold MARK_BUF; omega
        rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at this; unfold NODE_BUF MARK_BUF at this; omega
      have hne_d8 : ∀ n' ∈ d8, ∀ kw < 4, alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n' + 8 * kw) := by
        intro n' hn' kw hkw
        have hne_n : n ≠ n' := fun heq => hnd8 (heq ▸ hn')
        rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        have h1' : NODE_BUF + 32 * n + i - (NODE_BUF + 32 * n + i) % 8 < 2 ^ 64 := by unfold NODE_BUF; omega
        have h2' : NODE_BUF + 32 * n' + 8 * kw < 2 ^ 64 := by unfold NODE_BUF; have := (hmem_d8_lt n' hn').2; omega
        rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at this; omega
      have hne_hi' : ∀ n' ∈ (((List.range (256 - 2)).map (· + 2)).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1))),
          ∀ kw < 4, alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n' + 8 * kw) := by
        intro n' hn' kw hkw
        have hnt := hmem_hi_lt' n' hn'
        have hne_n : n ≠ n' := fun heq => hnhi (by subst heq; exact hn')
        rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold NODE_BUF; omega), Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this
        unfold NODE_BUF at this; omega
      unfold MachineState.getByte
      have htm : t.getMem (alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i))) =
          q2.getMem (alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i))) := by simp [MachineState.getMem, ht_mem]
      rw [htm, q2mem _ hne_sb16 hne_hi', hp2_mem _ hne_sb16 hne_d8, hp1_mem _ hne_mk' hne_sb24]
    · intro addr hadr hfit
      apply readBuffer_congr; intro i hi'
      have hne_sb16 : alignToDword (BitVec.ofNat 64 (addr + i)) ≠ BitVec.ofNat 64 (STATE_BUF + 16) :=
        alignToDword_ne_of_ge (addr + i) (STATE_BUF + 16) (lt_of_lt_of_le (by linarith) (by norm_num [hmc] : MEM_CAP ≤ 2 ^ 64))
          (le_trans (by decide) (le_trans hadr (Nat.le_add_right addr i))) (by unfold STATE_BUF; norm_num)
      have hne_sb24 : alignToDword (BitVec.ofNat 64 (addr + i)) ≠ BitVec.ofNat 64 (STATE_BUF + 24) :=
        alignToDword_ne_of_ge (addr + i) (STATE_BUF + 24) (lt_of_lt_of_le (by linarith) (by norm_num [hmc] : MEM_CAP ≤ 2 ^ 64))
          (le_trans (by decide) (le_trans hadr (Nat.le_add_right addr i))) (by unfold STATE_BUF; norm_num)
      have hne_mk' : ∀ m, 1 ≤ m → m ≤ 255 → alignToDword (BitVec.ofNat 64 (addr + i)) ≠ BitVec.ofNat 64 (MARK_BUF + 8 * m) :=
        fun m hm1 hm2 => alignToDword_ne_of_ge (addr + i) (MARK_BUF + 8 * m) (by omega)
          (by unfold STATE_BUF MARK_BUF at *; omega) (by unfold MARK_BUF; omega)
      have hne_d8 : ∀ n' ∈ d8, ∀ kw < 4, alignToDword (BitVec.ofNat 64 (addr + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n' + 8 * kw) :=
        fun n' hn' kw hkw => alignToDword_ne_of_ge (addr + i) (NODE_BUF + 32 * n' + 8 * kw) (by omega)
          (by have := (hmem_d8_lt n' hn').2; unfold STATE_BUF NODE_BUF at *; omega)
          (by have := (hmem_d8_lt n' hn').2; unfold NODE_BUF; omega)
      have hne_hi' : ∀ n' ∈ (((List.range (256 - 2)).map (· + 2)).filter (fun n => !markOf ordered n && markOf ordered (n ^^^ 1))),
          ∀ kw < 4, alignToDword (BitVec.ofNat 64 (addr + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * n' + 8 * kw) :=
        fun n' hn' kw hkw => alignToDword_ne_of_ge (addr + i) (NODE_BUF + 32 * n' + 8 * kw) (by omega)
          (by have := (hmem_hi_lt' n' hn').2; unfold STATE_BUF NODE_BUF at *; omega)
          (by have := (hmem_hi_lt' n' hn').2; unfold NODE_BUF; omega)
      unfold MachineState.getByte
      have htm : t.getMem (alignToDword (BitVec.ofNat 64 (addr + i))) =
          q2.getMem (alignToDword (BitVec.ofNat 64 (addr + i))) := by simp [MachineState.getMem, ht_mem]
      rw [htm, q2mem _ hne_sb16 hne_hi', hp2_mem _ hne_sb16 hne_d8, hp1_mem _ hne_mk' hne_sb24]
    · intro r h1' h5 h6 h7 h10 h11 h12 h13 h14 h18 h20 h21 h22 h28 h29 h30 h31
      rw [ht_reg r h1' h5 h11 h13 h21 h22, ureg r h7 h28 h29 h30,
          q2reg r h1' h6 h7 h10 h12 h14 h20 h28 h29 h30 h31,
          hp2_reg r h1' h6 h7 h10 h12 h14 h18 h20 h28 h29 h30 h31]
    · clear hpad_ok hpad_q2 hlen h2
      simp only [↓reduceIte, Bool.false_eq_true] at q1run q2run hcq1 hcq2
      rw [show totalBound + fuel = 158134 + fuel from rfl,
          hpre_p1, show 155579 + fuel = 305 * (512 - 256) + (77499 + fuel) by omega, q1run,
          show 77499 + fuel + (305 * (512 - 256) - cq1) = 2 + (77470 + (27 + fuel) + (78080 - cq1)) by omega, hrun_p2s _,
          show 77470 + (27 + fuel) + (78080 - cq1) = 305 * (256 - 2) + (27 + fuel + (78080 - cq1)) by omega, q2run,
          show 27 + fuel + (78080 - cq1) + (305 * (256 - 2) - cq2) = 20 + (7 + fuel + (78080 - cq1) + (77470 - cq2)) by omega, urun,
          show 7 + fuel + (78080 - cq1) + (77470 - cq2) + (20 - cu) = 7 + (fuel + (totalBound - (2555 + cq1 + 2 + cq2 + cu + 7))) by dsimp only [totalBound]; omega, hrun_epi _]
      simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
      congr 1; funext z; cases z; simp [Execution.charge]; omega

end CommitGolfCandidate.W64C7.CheckCap
