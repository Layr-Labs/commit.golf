import CommitGolfCandidate.W64C7CheckCode
import CommitGolfCandidate.W64C7CheckBits
import CommitGolfCandidate.GradedReference.C7Tag.GPaths

/-! # W64-C7+d14+d8 `check.code` hardened dispatch proof (`ch[1585..1828)`)

Proves execution and exact `GradedParent.C2.T.Rows.StepAt` soundness for:
- `mask_tail_run`: `LHU x31, off(ptr); SLLI x31, x31, sh; SRLI x31, x31, sh; SW ptr, x31, off`
- `store_tag16_run`: `ADDI x31, x0, tag; SH x24, x31, 62`
- `compress_ecall_step`: single `ECALL` compression query recording `PublicRow.compression key reply`
- `hard_dispatch_run`: `x29 = h.val + 1` (`h : H`, `d = 14..8`) produces `CompleteChain` and `hardStore h final`
- `hard_dispatch_d15`: `x29 = 8` (`d = 15`) masks sibling to `238` bits and jumps to `wordPC 621`
-/
namespace CommitGolfCandidate.W64C7.CheckHard

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open GradedParent.C2.T GradedParent.C2.T.Rows
open GradedTwoPermutation.Sampling

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096

def OUT_BUF : Nat := 0x3000
def PAIR_BUF : Nat := 0x3100

def readBuf32 (s : MachineState) (base : Nat) : BitVec 256 :=
  readBuffer s base 32

def readBuf64 (s : MachineState) (base : Nat) : BitVec 512 :=
  readBuffer s base 64

/-! ### Bit/byte helpers for `readBuffer` and `replaceWord32`/`replaceHalfword` -/

theorem readBuffer_congr (s t : MachineState) (base n : Nat)
    (h : ∀ i < n, s.getByte (BitVec.ofNat 64 (base + i)) = t.getByte (BitVec.ofNat 64 (base + i))) :
    readBuffer s base n = readBuffer t base n := by
  unfold readBuffer
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem readBuffer_lt (s : MachineState) (base n : Nat) :
    (∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i)) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hb : (s.getByte (BitVec.ofNat 64 (base + n))).toNat ≤ 2 ^ 8 - 1 := by
      have := (s.getByte (BitVec.ofNat 64 (base + n))).isLt; omega
    have hmul : (s.getByte (BitVec.ofNat 64 (base + n))).toNat * 2 ^ (8 * n) ≤
        (2 ^ 8 - 1) * 2 ^ (8 * n) := Nat.mul_le_mul_right _ hb
    have hpow : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) + (2 ^ 8 - 1) * 2 ^ (8 * n) := by
      rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add]; ring
    omega

theorem readBuffer_toNat (s : MachineState) (base n : Nat) :
    (readBuffer s base n).toNat =
      ∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i) := by
  unfold readBuffer
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (readBuffer_lt s base n)]

private theorem nat_testBit_add_shiftLeft (b a k i : Nat) (hb : b < 2 ^ k) :
    (b + (a <<< k)).testBit i = if i < k then b.testBit i else a.testBit (i - k) := by
  rw [Nat.shiftLeft_eq]
  rw [show b + a * 2 ^ k = b + 2 ^ k * a by rw [Nat.mul_comm]]
  by_cases hi : i < k
  · rw [if_pos hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (b + 2 ^ k * a) / 2 ^ i = b / 2 ^ i + 2 ^ (k - i) * a := by
      rw [hsplit, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
    have heven : (2 ^ (k - i) * a) % 2 = 0 := by
      rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_assoc]; simp [Nat.mul_mod]
    rw [hdiv]; simp [Nat.add_mod, heven]
  · rw [if_neg hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hb, Nat.zero_add]

theorem readBuffer_split64 (s : MachineState) (base : Nat) :
    readBuf64 s base = readBuf32 s (base + 32) ++ readBuf32 s base := by
  unfold readBuf64 readBuf32
  apply BitVec.eq_of_toNat_eq
  rw [readBuffer_toNat, BitVec.toNat_append, readBuffer_toNat, readBuffer_toNat]
  rw [show Finset.range 64 = Finset.range (32 + 32) from rfl, Finset.sum_range_add]
  have hshift :
      (∑ x ∈ Finset.range 32, (s.getByte (BitVec.ofNat 64 (base + 32 + x))).toNat * 2 ^ (8 * x)) <<< 256 =
      ∑ x ∈ Finset.range 32, (s.getByte (BitVec.ofNat 64 (base + (32 + x)))).toNat * 2 ^ (8 * (32 + x)) := by
    rw [Nat.shiftLeft_eq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [show base + (32 + x) = base + 32 + x by omega,
        show 8 * (32 + x) = 8 * x + 256 by omega, Nat.pow_add, Nat.mul_assoc]
  have hor : ∀ a b : Nat, b < 2 ^ 256 → (a <<< 256) ||| b = b + (a <<< 256) := by
    intro a b hb
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, nat_testBit_add_shiftLeft b a 256 i hb]
    by_cases hi : i < 256
    · simp [hi, show ¬ 256 ≤ i by omega]
    · have h0 : b.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [hi, show 256 ≤ i by omega, h0]
  have hlt := readBuffer_lt s base 32
  rw [hor _ _ hlt, hshift]

theorem ord_lhu (t : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (hal : (t.getReg rs1 + signExtend12 imm).toNat % 2 = 0)
    (hfit : (t.getReg rs1 + signExtend12 imm).toNat + 2 ≤ MEM_CAP) :
    ordinaryStep t (.base (.LHU rd rs1 imm)) = some (execInstrBr t (.LHU rd rs1 imm)) := by
  have ha := accessValid_of_bounds (t.getReg rs1 + signExtend12 imm) 2 (by decide) hal hfit
  simp [ordinaryStep, memoryArgumentsValid, memAccess, ha]

theorem ord_sh (t : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12)
    (hal : (t.getReg rs1 + signExtend12 imm).toNat % 2 = 0)
    (hfit : (t.getReg rs1 + signExtend12 imm).toNat + 2 ≤ MEM_CAP) :
    ordinaryStep t (.base (.SH rs1 rs2 imm)) = some (execInstrBr t (.SH rs1 rs2 imm)) := by
  have ha := accessValid_of_bounds (t.getReg rs1 + signExtend12 imm) 2 (by decide) hal hfit
  simp [ordinaryStep, memoryArgumentsValid, memAccess, ha]

theorem ord_sw (t : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12)
    (hal : (t.getReg rs1 + signExtend12 imm).toNat % 4 = 0)
    (hfit : (t.getReg rs1 + signExtend12 imm).toNat + 4 ≤ MEM_CAP) :
    ordinaryStep t (.base (.SW rs1 rs2 imm)) = some (execInstrBr t (.SW rs1 rs2 imm)) := by
  have ha := accessValid_of_bounds (t.getReg rs1 + signExtend12 imm) 4 (by decide) hal hfit
  simp [ordinaryStep, memoryArgumentsValid, memAccess, ha]

theorem alignToDword_ofNat_lt (a : Nat) (ha : a < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 (a - a % 8) := by
  apply BitVec.eq_of_toNat_eq
  unfold alignToDword
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : a - a % 8 < 2 ^ 64)]
  have hmask : (~~~(7#64)).toNat = (2 ^ 61 - 1) <<< 3 := by decide
  rw [hmask]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft]
  by_cases hi : i < 3
  · rw [decide_eq_false (by omega : ¬ 3 ≤ i), Bool.false_and, Bool.and_false]
    have : (a - a % 8).testBit i = false := by
      rw [show a - a % 8 = (a / 8) <<< 3 by omega, Nat.testBit_shiftLeft,
          decide_eq_false (by omega), Bool.false_and]
    exact this.symm
  · by_cases hi64 : i < 64
    · rw [decide_eq_true (by omega : 3 ≤ i), Bool.true_and,
          Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : i - 3 < 61), Bool.and_true]
      rw [show a - a % 8 = (a / 8) <<< 3 by omega, Nat.testBit_shiftLeft,
          decide_eq_true (by omega : 3 ≤ i), Bool.true_and,
          show a / 8 = a >>> 3 from (Nat.shiftRight_eq_div_pow a 3).symm,
          Nat.testBit_shiftRight, show 3 + (i - 3) = i by omega]
    · have h0 : a.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have h1 : (a - a % 8).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_le_of_lt (Nat.sub_le _ _) ha) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h0, h1, Bool.false_and]

theorem byteOffset_ofNat_lt (a : Nat) (ha : a < 2 ^ 64) :
    byteOffset (BitVec.ofNat 64 a) = a % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      show (7#64).toNat = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem extractByte_eq_testBit (w : Word) (pos i : Nat) (hp : pos < 8) (hi : i < 8) :
    (extractByte w pos).toNat.testBit i = w.toNat.testBit (8 * pos + i) := by
  unfold extractByte
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.testBit_mod_two_pow,
      decide_eq_true hi, Bool.true_and, Nat.testBit_shiftRight,
      show pos * 8 = 8 * pos by omega]

theorem readBuffer_testBit (s : MachineState) (base n i : Nat) (hi : i < 8 * n) :
    (readBuffer s base n).toNat.testBit i =
      (s.getByte (BitVec.ofNat 64 (base + i / 8))).toNat.testBit (i % 8) := by
  rw [readBuffer_toNat]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlo := readBuffer_lt s base n
    by_cases hlast : i / 8 = n
    · have hdiv : i = 8 * n + i % 8 := by omega
      have hge : 8 * n ≤ i := by omega
      rw [show (∑ x ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + x))).toNat * 2 ^ (8 * x)) +
            (s.getByte (BitVec.ofNat 64 (base + n))).toNat * 2 ^ (8 * n) =
            (∑ x ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + x))).toNat * 2 ^ (8 * x)) +
            ((s.getByte (BitVec.ofNat 64 (base + n))).toNat <<< (8 * n)) by rw [Nat.shiftLeft_eq]]
      rw [nat_testBit_add_shiftLeft _ _ (8 * n) i hlo, if_neg (by omega : ¬ i < 8 * n),
          show i - 8 * n = i % 8 by omega, hlast]
    · have hlt : i < 8 * n := by omega
      rw [show (∑ x ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + x))).toNat * 2 ^ (8 * x)) +
            (s.getByte (BitVec.ofNat 64 (base + n))).toNat * 2 ^ (8 * n) =
            (∑ x ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + x))).toNat * 2 ^ (8 * x)) +
            ((s.getByte (BitVec.ofNat 64 (base + n))).toNat <<< (8 * n)) by rw [Nat.shiftLeft_eq]]
      rw [nat_testBit_add_shiftLeft _ _ (8 * n) i hlo, if_pos hlt, ih hlt]

theorem mask_tail_effect (s : MachineState) (buf off sh : Nat)
    (hbuf_al : buf % 8 = 0) (hoff : off = 28) (hsh_lo : 48 ≤ sh) (hsh_hi : sh ≤ 63)
    (hfit : buf + 32 ≤ MEM_CAP) :
    let t := execInstrBr
      (execInstrBr
        (execInstrBr
          (execInstrBr s (.LHU .x31 .x28 (BitVec.ofNat 12 0)))
          (.SLLI .x31 .x31 (BitVec.ofNat 6 sh)))
        (.SRLI .x31 .x31 (BitVec.ofNat 6 sh)))
      (.SW .x28 .x31 (BitVec.ofNat 12 0))
    s.getReg .x28 = BitVec.ofNat 64 (buf + off) →
    readBuf32 t buf = BitVec.ofNat 256 (low (224 + (64 - sh)) (readBuf32 s buf)) := by
  intro t hx28
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have ha_lt : buf + 28 < 2 ^ 64 := by omega
  have ha_eq : s.getReg .x28 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 (buf + 28) := by
    rw [hx28, hoff, se12_ofNat_lt 0 (by omega)]; exact BitVec.add_zero _
  have hal : alignToDword (BitVec.ofNat 64 (buf + 28)) = BitVec.ofNat 64 (buf + 24) := by
    rw [alignToDword_ofNat_lt _ ha_lt]; congr 1; omega
  have hbo : byteOffset (BitVec.ofNat 64 (buf + 28)) = 4 := by
    rw [byteOffset_ofNat_lt _ ha_lt]; omega
  let w0 := s.getMem (BitVec.ofNat 64 (buf + 24))
  let h16 : BitVec 16 := extractHalfword w0 2
  let m32 : BitVec 32 := (((h16.zeroExtend 64) <<< sh) >>> sh).truncate 32
  have ht_mem : t.mem = (s.setMem (BitVec.ofNat 64 (buf + 24)) (replaceWord32 w0 1 m32)).mem := by
    dsimp only [t, execInstrBr]
    simp only [mem_setPC, mem_setReg, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x31),
      getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), ha_eq,
      MachineState.setWord32, MachineState.getHalfword, hal, hbo,
      show BitVec.toNat (BitVec.ofNat 6 sh) = sh by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
    rfl
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi256 : i < 256
  · rw [readBuf32, readBuffer_testBit t buf 32 i (by omega)]
    have hlow_tb : (BitVec.ofNat 256 (low (224 + (64 - sh)) (readBuf32 s buf))).toNat.testBit i =
        if i < 224 + (64 - sh) then (readBuf32 s buf).toNat.testBit i else false := by
      have hlow_lt : low (224 + (64 - sh)) (readBuf32 s buf) < 2 ^ 256 := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      dsimp only [low, swapW23]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_mod_two_pow]
      by_cases hk : i < 224 + (64 - sh) <;> simp [hk]
    rw [hlow_tb]
    by_cases hlt24 : i / 8 < 24
    · have hi_lt : i < 224 + (64 - sh) := by omega
      rw [ite_eq_left hi_lt, readBuf32, readBuffer_testBit s buf 32 i (by omega)]
      have hne_al : alignToDword (BitVec.ofNat 64 (buf + i / 8)) ≠ BitVec.ofNat 64 (buf + 24) := by
        rw [alignToDword_ofNat_lt _ (by omega)]; intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      congr 1; unfold MachineState.getByte
      rw [show t.getMem (alignToDword (BitVec.ofNat 64 (buf + i / 8))) = s.getMem (alignToDword (BitVec.ofNat 64 (buf + i / 8))) from by unfold MachineState.getMem; rw [ht_mem]; exact MachineState.getMem_setMem_ne hne_al]
    · -- i ∈ [192..256), byte ∈ [24..32) -> dword buf + 24!
      have hal_i : alignToDword (BitVec.ofNat 64 (buf + i / 8)) = BitVec.ofNat 64 (buf + 24) := by
        rw [alignToDword_ofNat_lt _ (by omega)]; congr 1; omega
      have hbo_i : byteOffset (BitVec.ofNat 64 (buf + i / 8)) = i / 8 - 24 := by
        rw [byteOffset_ofNat_lt _ (by omega)]; omega
      have htb_t : (t.getByte (BitVec.ofNat 64 (buf + i / 8))).toNat.testBit (i % 8) =
          (replaceWord32 w0 1 m32).toNat.testBit (i - 192) := by
        unfold MachineState.getByte
        have hgm : t.getMem (alignToDword (BitVec.ofNat 64 (buf + i / 8))) = replaceWord32 w0 1 m32 := by
          rw [hal_i]; unfold MachineState.getMem; rw [ht_mem]; exact getMem_setMem_self s _ _
        rw [hgm, hbo_i, extractByte_eq_testBit _ _ _ (by omega) (by omega),
            show 8 * (i / 8 - 24) + i % 8 = i - 192 by omega]
      have htb_s : (readBuf32 s buf).toNat.testBit i = w0.toNat.testBit (i - 192) := by
        rw [readBuf32, readBuffer_testBit s buf 32 i (by omega)]
        unfold MachineState.getByte
        rw [hal_i, hbo_i, extractByte_eq_testBit _ _ _ (by omega) (by omega),
            show 8 * (i / 8 - 24) + i % 8 = i - 192 by omega]
      rw [htb_t, htb_s]
      -- replaceWord32 w0 1 m32 keeps bits [0..32) of w0 and sets [32..64) to m32!
      by_cases hb32 : i < 224
      · have hlt_cut : i < 224 + (64 - sh) := by omega
        rw [ite_eq_left hlt_cut]
        have hlsb : ∀ (x : Word) (k : Nat), x.toNat.testBit k = x.getLsbD k := fun _ _ => rfl
        rw [hlsb, hlsb]
        unfold replaceWord32
        simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, show i - 192 < 32 by omega, show i - 192 < 64 by omega]
        intro _; change (2 ^ 32 - 1).testBit (i - 192) = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
      · have hge32 : 32 ≤ i - 192 := by omega
        have hm32_tb : m32.toNat.testBit (i - 224) =
            if i < 224 + (64 - sh) then w0.toNat.testBit (i - 192) else false := by
          dsimp only [m32, h16]
          rw [BitVec.toNat_setWidth, Nat.testBit_mod_two_pow, decide_eq_true (by omega : i - 224 < 32), Bool.true_and,
              BitVec.toNat_ushiftRight, Nat.testBit_shiftRight, BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow]
          by_cases hkeep : i < 224 + (64 - sh)
          · rw [ite_eq_left hkeep, decide_eq_true (by omega : sh + (i - 224) < 64), Bool.true_and,
                Nat.testBit_shiftLeft, decide_eq_true (by omega : sh ≤ sh + (i - 224)), Bool.true_and,
                show sh + (i - 224) - sh = i - 224 by omega, BitVec.toNat_setWidth, Nat.testBit_mod_two_pow,
                decide_eq_true (by omega : i - 224 < 64), Bool.true_and]
            unfold extractHalfword
            rw [BitVec.toNat_setWidth, Nat.testBit_mod_two_pow, decide_eq_true (by omega : i - 224 < 16), Bool.true_and,
                BitVec.toNat_ushiftRight, Nat.testBit_shiftRight,
                show 2 * 16 + (i - 224) = i - 192 by omega]
          · simp only [hkeep, ↓reduceIte, decide_eq_false (by omega : ¬ sh + (i - 224) < 64), Bool.false_and]
        have hrw : (replaceWord32 w0 1 m32).toNat.testBit (i - 192) = m32.toNat.testBit (i - 224) := by
          have hlsb64 : ∀ (x : Word) (k : Nat), x.toNat.testBit k = x.getLsbD k := fun _ _ => rfl
          have hlsb32 : ∀ (x : BitVec 32) (k : Nat), x.toNat.testBit k = x.getLsbD k := fun _ _ => rfl
          rw [hlsb64, hlsb32]
          unfold replaceWord32
          have h0x : (0xFFFFFFFF#64 : Word).getLsbD (i - 224) = true := by
            change (2 ^ 32 - 1).testBit (i - 224) = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          have h32f : (0xFFFFFFFF#64 : Word).getLsbD (i - 192) = false := by
            change (2 ^ 32 - 1).testBit (i - 192) = false; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, show ¬ i - 192 < 32 by omega, show i - 192 < 64 by omega, show i - 192 - 32 = i - 224 by omega, show i - 224 < 32 by omega, show i - 224 < 64 by omega, h0x, h32f, decide_false, decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.not_false, Bool.true_and, Bool.false_or, Bool.and_true]
        rw [hrw, hm32_tb]
  · have h1 : (readBuf32 t buf).toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBuf32 t buf).isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : (BitVec.ofNat 256 (low (224 + (64 - sh)) (readBuf32 s buf))).toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1, h2]


/-! ### `store_tag16_effect` & `mask_tail_run` -/

theorem mask_tail_run (s : MachineState) (buf off sh : Nat)
    (pc_base : Nat) (idx : Nat)
    (hfetch : ∀ j < 4, ∀ u : MachineState, u.pc = wordPC (pc_base + j) →
      fetch cimg u = some (.base (([
        .LHU .x31 .x28 (BitVec.ofNat 12 0),
        .SLLI .x31 .x31 (BitVec.ofNat 6 sh),
        .SRLI .x31 .x31 (BitVec.ofNat 6 sh),
        .SW .x28 .x31 (BitVec.ofNat 12 0)
      ] : List Instr).getD j .EBREAK)))
    (hpc : s.pc = wordPC pc_base)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (buf + off))
    (hbuf_al : buf % 8 = 0) (hoff : off = 28) (hsh_lo : 48 ≤ sh) (hsh_hi : sh ≤ 63)
    (hfit : buf + 32 ≤ MEM_CAP) :
    ∃ t : MachineState,
      t.pc = wordPC (pc_base + 4) ∧
      readBuf32 t buf = BitVec.ofNat 256 (low (224 + (64 - sh)) (readBuf32 s buf)) ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ a, a ≠ BitVec.ofNat 64 (buf + 24) → t.getMem a = s.getMem a) ∧
      ∀ fuel, execute cimg (4 + fuel) s false =
        (do let z ← execute cimg fuel t false; pure (z.charge 4 0)) := by
  let _ := idx
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have ha_eq : s.getReg .x28 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 (buf + 28) := by
    rw [hx28, hoff, se12_ofNat_lt 0 (by omega)]; exact BitVec.add_zero _
  have hto : (BitVec.ofNat 64 (buf + 28)).toNat = buf + 28 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let s1 := execInstrBr s (.LHU .x31 .x28 (BitVec.ofNat 12 0))
  let s2 := execInstrBr s1 (.SLLI .x31 .x31 (BitVec.ofNat 6 sh))
  let s3 := execInstrBr s2 (.SRLI .x31 .x31 (BitVec.ofNat 6 sh))
  let s4 := execInstrBr s3 (.SW .x28 .x31 (BitVec.ofNat 12 0))
  have p1 : s1.pc = wordPC (pc_base + 1) := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC (pc_base + 2) := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC (pc_base + 3) := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  have p4 : s4.pc = wordPC (pc_base + 4) := by dsimp only [s4, execInstrBr]; rw [pc_setPC, p3, wordPC_add4]
  have h28_3 : s3.getReg .x28 = BitVec.ofNat 64 (buf + off) := by
    dsimp only [s3, s2, s1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x31), hx28]
  have ha3 : s3.getReg .x28 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 (buf + 28) := by
    rw [h28_3, hoff, se12_ofNat_lt 0 (by omega)]; exact BitVec.add_zero _
  refine ⟨s4, p4, mask_tail_effect s buf off sh hbuf_al hoff hsh_lo hsh_hi hfit hx28, ?_, ?_, fun fuel => ?_⟩
  · intro r hr
    dsimp only [s4, s3, s2, s1, execInstrBr]; unfold MachineState.setWord32
    simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ hr]
  · intro a hne
    dsimp only [s4, s3, s2, s1, execInstrBr]; unfold MachineState.setWord32
    simp only [MachineState.getMem, mem_setPC, mem_setReg, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x31)]
    rw [show s.getReg .x28 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 (buf + 28) from ha_eq]
    rw [alignToDword_ofNat_lt (buf + 28) (by omega), show buf + 28 - (buf + 28) % 8 = buf + 24 by omega]
    exact MachineState.getMem_setMem_ne hne
  · have r0 := exec_step_one s s1 _ (3 + fuel) (hfetch 0 (by decide) s hpc)
      (ord_lhu s _ _ _ (by rw [ha_eq, hto]; omega) (by rw [ha_eq, hto]; omega))
    have r1 := exec_step_one s1 s2 _ (2 + fuel) (hfetch 1 (by decide) s1 p1) (ord_slli s1 _ _ _)
    have r2 := exec_step_one s2 s3 _ (1 + fuel) (hfetch 2 (by decide) s2 p2) (ord_srli s2 _ _ _)
    have r3 := exec_step_one s3 s4 _ fuel (hfetch 3 (by decide) s3 p3)
      (ord_sw s3 _ _ _ (by rw [ha3, hto]; omega) (by rw [ha3, hto]; omega))
    rw [show 4 + fuel = 1 + (3 + fuel) by omega, r0,
        show 3 + fuel = 1 + (2 + fuel) by omega, r1,
        show 2 + fuel = 1 + (1 + fuel) by omega, r2,
        show 1 + fuel = 1 + fuel by rfl, r3]
    simp only [bind_assoc, pure_bind, charge_eq]
    have hc : instructionCycles (.base (.LHU .x31 .x28 (BitVec.ofNat 12 0))) +
        (instructionCycles (.base (.SLLI .x31 .x31 (BitVec.ofNat 6 sh))) +
        (instructionCycles (.base (.SRLI .x31 .x31 (BitVec.ofNat 6 sh))) +
         instructionCycles (.base (.SW .x28 .x31 (BitVec.ofNat 12 0))))) = 4 := rfl
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simpa only [Nat.add_zero] using congrArg (fun c => do let z ← execute cimg fuel s4 false; pure (z.charge c 0)) hc

theorem store_tag16_effect (s : MachineState) (tag : Nat) (htag : tag < 2048)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF) :
    let t := execInstrBr (execInstrBr s (.ADDI .x31 .x0 (BitVec.ofNat 12 tag)))
      (.SH .x24 .x31 (BitVec.ofNat 12 62))
    readBuf64 t PAIR_BUF =
      (BitVec.ofNat 16 tag ++ (readBuf32 s (PAIR_BUF + 32)).extractLsb' 0 240) ++ readBuf32 s PAIR_BUF := by
  intro t
  have ha_eq : s.getReg .x24 + signExtend12 (BitVec.ofNat 12 62) = BitVec.ofNat 64 (PAIR_BUF + 62) := by
    rw [hx24, se12_ofNat_lt 62 (by omega), ← BitVec.ofNat_add]
  have hal : alignToDword (BitVec.ofNat 64 (PAIR_BUF + 62)) = BitVec.ofNat 64 (PAIR_BUF + 56) := by
    rw [alignToDword_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num)]; congr 1
  have hbo : byteOffset (BitVec.ofNat 64 (PAIR_BUF + 62)) = 6 := by
    rw [byteOffset_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num)]; unfold PAIR_BUF; norm_num
  have ht_val : (BitVec.ofNat 64 tag).truncate 16 = BitVec.ofNat 16 tag := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : tag < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : tag < 2 ^ 16)]
  let w0 := s.getMem (BitVec.ofNat 64 (PAIR_BUF + 56))
  have ht_mem : t.mem = (s.setMem (BitVec.ofNat 64 (PAIR_BUF + 56)) (replaceHalfword w0 3 (BitVec.ofNat 16 tag))).mem := by
    set s1 := execInstrBr s (.ADDI .x31 .x0 (BitVec.ofNat 12 tag))
    have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 PAIR_BUF := by
      dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31), hx24]
    have hs1_31 : s1.getReg .x31 = BitVec.ofNat 64 tag := by
      dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), se12_ofNat_lt tag htag]; change 0 + _ = _; exact BitVec.zero_add _
    have hs1_mem : s1.mem = s.mem := rfl
    have ha1 : s1.getReg .x24 + signExtend12 (BitVec.ofNat 12 62) = BitVec.ofNat 64 (PAIR_BUF + 62) := by
      rw [hs1_24, se12_ofNat_lt 62 (by omega), ← BitVec.ofNat_add]
    have ht_eq : t = (s1.setHalfword (s1.getReg .x24 + signExtend12 (BitVec.ofNat 12 62)) ((s1.getReg .x31).truncate 16)).setPC (s1.pc + 4) := rfl
    rw [ht_eq, mem_setPC]; unfold MachineState.setHalfword
    rw [ha1, hal, hbo, hs1_31, ht_val]; show (s1.setMem _ _).mem = (s.setMem _ _).mem
    unfold MachineState.setMem; dsimp only; funext a; by_cases h : a = BitVec.ofNat 64 (PAIR_BUF + 56) <;> simp [h, MachineState.getMem, hs1_mem, w0]
  have hsplit := readBuffer_split64 t PAIR_BUF
  refine hsplit.trans (congrArg₂ (· ++ ·) ?_ ?_)
  · -- Upper 32 bytes: PAIR_BUF + 32
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi256 : i < 256
    · rw [readBuf32, readBuffer_testBit t (PAIR_BUF + 32) 32 i (by omega)]
      by_cases hlt24 : i / 8 < 24
      · have hne_al : alignToDword (BitVec.ofNat 64 (PAIR_BUF + 32 + i / 8)) ≠ BitVec.ofNat 64 (PAIR_BUF + 56) := by
          rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; omega)]; intro heq
          have := congrArg BitVec.toNat heq
          have hm1 : (PAIR_BUF + 32 + i / 8 - (PAIR_BUF + 32 + i / 8) % 8) % 2 ^ 64 = PAIR_BUF + 32 + i / 8 - (PAIR_BUF + 32 + i / 8) % 8 := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold PAIR_BUF; omega))
          have hm2 : (PAIR_BUF + 56) % 2 ^ 64 = PAIR_BUF + 56 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; norm_num)
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2] at this; unfold PAIR_BUF at this; omega
        have hgb : t.getByte (BitVec.ofNat 64 (PAIR_BUF + 32 + i / 8)) =
            s.getByte (BitVec.ofNat 64 (PAIR_BUF + 32 + i / 8)) := by
          unfold MachineState.getByte
          exact congrArg (fun w => extractByte w (byteOffset _)) (by unfold MachineState.getMem; rw [ht_mem]; exact MachineState.getMem_setMem_ne hne_al)
        rw [hgb, ← readBuffer_testBit s (PAIR_BUF + 32) 32 i (by omega)]
        rw [BitVec.toNat_append, Nat.testBit_or, Nat.testBit_shiftLeft,
            decide_eq_false (by omega : ¬ 240 ≤ i), Bool.false_and, Bool.false_or,
            BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.testBit_mod_two_pow,
            decide_eq_true (by omega : i < 240), Bool.true_and, readBuf32]
      · have hal_i : alignToDword (BitVec.ofNat 64 (PAIR_BUF + 32 + i / 8)) = BitVec.ofNat 64 (PAIR_BUF + 56) := by
          rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; omega)]; congr 1; unfold PAIR_BUF; omega
        have hbo_i : byteOffset (BitVec.ofNat 64 (PAIR_BUF + 32 + i / 8)) = i / 8 - 24 := by
          rw [byteOffset_ofNat_lt _ (by unfold PAIR_BUF; omega)]; unfold PAIR_BUF; omega
        have hgm : t.getMem (alignToDword (BitVec.ofNat 64 (PAIR_BUF + 32 + i / 8))) =
            replaceHalfword w0 3 (BitVec.ofNat 16 tag) := by
          rw [hal_i]; unfold MachineState.getMem; rw [ht_mem]; exact getMem_setMem_self s _ _
        unfold MachineState.getByte
        rw [hgm, hbo_i, extractByte_eq_testBit _ _ _ (by omega) (by omega),
            show 8 * (i / 8 - 24) + i % 8 = i - 192 by omega]
        by_cases h240 : i < 240
        · rw [BitVec.toNat_append, Nat.testBit_or, Nat.testBit_shiftLeft,
              decide_eq_false (by omega : ¬ 240 ≤ i), Bool.false_and, Bool.false_or,
              BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.testBit_mod_two_pow,
              decide_eq_true h240, Bool.true_and, readBuf32,
              readBuffer_testBit s (PAIR_BUF + 32) 32 i (by omega)]
          unfold MachineState.getByte
          rw [hal_i, hbo_i, extractByte_eq_testBit _ _ _ (by omega) (by omega),
              show 8 * (i / 8 - 24) + i % 8 = i - 192 by omega]
          have hlsb : ∀ (x : Word) (k : Nat), x.toNat.testBit k = x.getLsbD k := fun _ _ => rfl
          rw [hlsb, hlsb]; unfold replaceHalfword
          have hmask : (0xFFFFFFFFFFFF#64 : Word).getLsbD (i - 192) = true := by
            change (2 ^ 48 - 1).testBit (i - 192) = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, show i - 192 < 48 by omega, show i - 192 < 64 by omega, hmask, w0]
        · rw [BitVec.toNat_append, Nat.testBit_or, Nat.testBit_shiftLeft,
              decide_eq_true (by omega : 240 ≤ i), Bool.true_and,
              BitVec.extractLsb'_toNat, Nat.testBit_mod_two_pow,
              decide_eq_false (by omega : ¬ i < 240), Bool.false_and, Bool.or_false]
          have hlsb64 : ∀ (x : Word) (k : Nat), x.toNat.testBit k = x.getLsbD k := fun _ _ => rfl
          have hlsb16 : ∀ (x : BitVec 16) (k : Nat), x.toNat.testBit k = x.getLsbD k := fun _ _ => rfl
          rw [hlsb64, hlsb16]; unfold replaceHalfword
          have h0x : (0xFFFF#64 : Word).getLsbD (i - 240) = true := by
            rw [show (0xFFFF#64 : Word).getLsbD (i - 240) = (2 ^ 16 - 1).testBit (i - 240) from rfl, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          have hmf : (0xFFFF#64 : Word).getLsbD (i - 240) = true := h0x
          have h48f : (281474976710655#64 : Word).getLsbD (i - 192) = false := by
            change (2 ^ 48 - 1).testBit (i - 192) = false; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, show ¬ i - 192 < 48 by omega, show i - 192 < 64 by omega, show i - 192 - 48 = i - 240 by omega, show i - 240 < 16 by omega, show i - 240 < 64 by omega, hmf, h48f, decide_false, decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.not_false, Bool.true_and, Bool.false_or, Bool.and_true]
    · have h256 : 256 ≤ i := Nat.le_of_not_lt hi256
      have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBuf32 t (PAIR_BUF + 32)).isLt
        (Nat.pow_le_pow_right (by norm_num) h256))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le
        ((BitVec.ofNat 16 tag ++ (readBuf32 s (PAIR_BUF + 32)).extractLsb' 0 240) : BitVec 256).isLt
        (Nat.pow_le_pow_right (by norm_num) h256))
      rw [h1, h2]
  · -- Lower 32 bytes: PAIR_BUF (untouched!)
    apply readBuffer_congr
    intro j hj
    have hne_al : alignToDword (BitVec.ofNat 64 (PAIR_BUF + j)) ≠ BitVec.ofNat 64 (PAIR_BUF + 56) := by
      rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; omega)]; intro heq
      have := congrArg BitVec.toNat heq
      have hm1 : (PAIR_BUF + j - (PAIR_BUF + j) % 8) % 2 ^ 64 = PAIR_BUF + j - (PAIR_BUF + j) % 8 := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold PAIR_BUF; omega))
      have hm2 : (PAIR_BUF + 56) % 2 ^ 64 = PAIR_BUF + 56 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; norm_num)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2] at this; unfold PAIR_BUF at this; omega
    unfold MachineState.getByte
    exact congrArg (fun w => extractByte w (byteOffset _)) (by unfold MachineState.getMem; rw [ht_mem]; exact MachineState.getMem_setMem_ne hne_al)

/-! ### `compress_ecall_step` & `writeBits` readback -/

theorem writeBits_readBuf32 (s : MachineState) (answer : BitVec 256)
    (hfit : OUT_BUF + 32 ≤ MEM_CAP) :
    readBuf32 (writeBits s (BitVec.ofNat 64 OUT_BUF) answer) OUT_BUF = answer := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  unfold writeBits readBuf32
  have aux : ∀ n (hn : n ≤ 32) (st : MachineState),
      let st' := (List.range n).foldl (fun u i => u.setByte (BitVec.ofNat 64 OUT_BUF + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (answer.toNat / 2 ^ (8 * i)))) st
      (∀ j < n, st'.getByte (BitVec.ofNat 64 (OUT_BUF + j)) = BitVec.ofNat 8 (answer.toNat / 2 ^ (8 * j))) ∧
      (∀ a, (∀ j < n, alignToDword a ≠ alignToDword (BitVec.ofNat 64 (OUT_BUF + j))) →
        st'.getByte a = st.getByte a) := by
    intro n hn; induction n with
    | zero => intro st; exact ⟨fun _ hj => by omega, fun _ _ => rfl⟩
    | succ n ih =>
      intro st
      have ⟨hget, hfr⟩ := ih (by omega) st
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set u := (List.range n).foldl (fun u i => u.setByte (BitVec.ofNat 64 OUT_BUF + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (answer.toNat / 2 ^ (8 * i)))) st
      have haddr : BitVec.ofNat 64 OUT_BUF + BitVec.ofNat 64 n = BitVec.ofNat 64 (OUT_BUF + n) :=
        (BitVec.ofNat_add _ _).symm
      rw [haddr]
      refine ⟨?_, ?_⟩
      · intro j hj
        by_cases heq : j = n
        · subst heq
          -- getByte (setByte u addr b) addr = b
          unfold MachineState.getByte MachineState.setByte
          rw [getMem_setMem_self]
          apply BitVec.eq_of_toNat_eq
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < 8
          · have hbo : byteOffset (BitVec.ofNat 64 (OUT_BUF + j)) = j % 8 := by
              rw [byteOffset_ofNat_lt _ (by unfold OUT_BUF; omega)]; unfold OUT_BUF; omega
            rw [hbo, extractByte_eq_testBit _ _ _ (by omega) hk]
            change (replaceByte _ (j % 8) _).getLsbD (8 * (j % 8) + k) = (BitVec.ofNat 8 (answer.toNat / 2 ^ (8 * j))).getLsbD k
            unfold replaceByte
            have h0x : (0xFF#64 : Word).getLsbD k = true := by
              change (2 ^ 8 - 1).testBit k = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
            simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, show 8 * (j % 8) + k - j % 8 * 8 = k by omega, show ¬ (8 * (j % 8) + k < j % 8 * 8) by omega, show 8 * (j % 8) + k < 64 by omega, show k < 8 by omega, show k < 64 by omega, h0x]
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega))),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
        · have hjlt : j < n := by omega
          by_cases hsame : alignToDword (BitVec.ofNat 64 (OUT_BUF + j)) = alignToDword (BitVec.ofNat 64 (OUT_BUF + n))
          · -- Same dword, different byte offset!
            unfold MachineState.getByte MachineState.setByte
            rw [hsame, getMem_setMem_self, ← hget j hjlt]
            apply BitVec.eq_of_toNat_eq
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 8
            · have hbo_j := byteOffset_ofNat_lt (OUT_BUF + j) (by unfold OUT_BUF; omega)
              have hbo_n := byteOffset_ofNat_lt (OUT_BUF + n) (by unfold OUT_BUF; omega)
              have hne_bo : (OUT_BUF + j) % 8 ≠ (OUT_BUF + n) % 8 := by
                have := congrArg BitVec.toNat hsame
                rw [alignToDword_ofNat_lt _ (by unfold OUT_BUF; omega), alignToDword_ofNat_lt _ (by unfold OUT_BUF; omega),
                    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold OUT_BUF; omega)),
                    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold OUT_BUF; omega))] at this
                omega
              rw [hbo_j, extractByte_eq_testBit _ _ _ (by omega) hk,
                  show (u.getByte (BitVec.ofNat 64 (OUT_BUF + j))).toNat.testBit k = (extractByte (u.getMem (alignToDword (BitVec.ofNat 64 (OUT_BUF + j)))) (byteOffset (BitVec.ofNat 64 (OUT_BUF + j)))).toNat.testBit k from rfl,
                  hbo_j, extractByte_eq_testBit _ _ _ (by omega) hk, hsame, hbo_n]
              change (replaceByte _ ((OUT_BUF + n) % 8) _).getLsbD (8 * ((OUT_BUF + j) % 8) + k) = _
              unfold replaceByte
              have hbit_lt : 8 * ((OUT_BUF + j) % 8) + k < 64 := by omega
              have hle_eq : (OUT_BUF + j) % 8 * 8 = 8 * ((OUT_BUF + j) % 8) := by omega
              have hle_n : (OUT_BUF + n) % 8 * 8 = 8 * ((OUT_BUF + n) % 8) := by omega
              rw [hle_n]
              simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hbit_lt, decide_true, Bool.true_and, Bool.and_true]
              by_cases hlt_n : 8 * ((OUT_BUF + j) % 8) + k < 8 * ((OUT_BUF + n) % 8)
              · simp only [hlt_n, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.not_false, Bool.and_true]; rfl
              · have hge8 : 8 ≤ 8 * ((OUT_BUF + j) % 8) + k - 8 * ((OUT_BUF + n) % 8) := by omega
                have h0f : (0xFF#64 : Word).getLsbD (8 * ((OUT_BUF + j) % 8) + k - 8 * ((OUT_BUF + n) % 8)) = false := by
                  change (2 ^ 8 - 1).testBit _ = false; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
                have hbf : (BitVec.ofNat 8 (answer.toNat / 2 ^ (8 * n))).getLsbD (8 * ((OUT_BUF + j) % 8) + k - 8 * ((OUT_BUF + n) % 8)) = false := by
                  change (BitVec.ofNat 8 _).toNat.testBit _ = false
                  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) hge8))
                simp only [hlt_n, h0f, BitVec.getLsbD_setWidth, hbf, decide_false, Bool.false_and, Bool.and_false, Bool.or_false, Bool.not_false, Bool.true_and, Bool.false_or, decide_true, ↓reduceIte, Bool.and_true]; rfl
            · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega))),
                  Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
          · unfold MachineState.getByte MachineState.setByte
            rw [MachineState.getMem_setMem_ne hsame]
            exact hget j hjlt
      · intro a ha
        unfold MachineState.getByte MachineState.setByte
        rw [MachineState.getMem_setMem_ne (ha n (by omega))]
        exact hfr a (fun j hj => ha j (by omega))
  have ⟨hbytes, _⟩ := aux 32 (le_refl _) s
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 256
  · rw [readBuffer_testBit _ OUT_BUF 32 i (by omega),
        show (List.range ((256 + 7) / 8)) = List.range 32 by rfl]
    have hgb : (((List.range 32).foldl (fun u i => u.setByte (BitVec.ofNat 64 OUT_BUF + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (answer.toNat / 2 ^ (8 * i)))) s).setPC (s.pc + 4)).getByte (BitVec.ofNat 64 (OUT_BUF + i / 8)) =
        BitVec.ofNat 8 (answer.toNat / 2 ^ (8 * (i / 8))) := by
      rw [show ∀ (st : MachineState) pc a, (st.setPC pc).getByte a = st.getByte a from fun _ _ _ => rfl]
      exact hbytes (i / 8) (by omega)
    rw [hgb, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, decide_eq_true (by omega : i % 8 < 8), Bool.true_and,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show 8 * (i / 8) + i % 8 = i by omega]
  · have hlt_lhs : (readBuffer (((List.range ((256 + 7) / 8)).foldl (fun state i => state.setByte (BitVec.ofNat 64 OUT_BUF + BitVec.ofNat 64 i) (BitVec.ofNat 8 (answer.toNat / 2 ^ (8 * i)))) s).setPC (s.pc + 4)) OUT_BUF 32).toNat < 2 ^ i := by
      rw [readBuffer_toNat]; exact lt_of_lt_of_le (readBuffer_lt _ OUT_BUF 32) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hlt_lhs,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le answer.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem compress_ecall_step (s : MachineState) (fuel : Nat)
    (hfetch : fetch cimg s = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 0)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 PAIR_BUF)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 OUT_BUF)
    (hx13 : s.getReg .x13 = 0) :
    execute cimg (1 + fuel) s false =
      (do
        let answer ← World.query (.inr (.inl (readBuf64 s PAIR_BUF)))
        let z ← execute cimg fuel (writeBits s (BitVec.ofNat 64 OUT_BUF) answer) false
        pure (z.charge COMPRESSION_CYCLES 1)) := by
  have horacle : oracleInput s = some (.inl (readBuf64 s PAIR_BUF)) := by
    unfold oracleInput
    rw [hx13, hx10, hx11, hx12]
    have hal10 : (BitVec.ofNat 64 PAIR_BUF).toNat % 8 = 0 := by unfold PAIR_BUF; norm_num
    have hal12 : (BitVec.ofNat 64 OUT_BUF).toNat % 8 = 0 := by unfold OUT_BUF; norm_num
    have hv10 : rangeValid (BitVec.ofNat 64 PAIR_BUF) 64 = true := by
      unfold rangeValid PAIR_BUF MEMORY_BYTES; norm_num
    have hv12 : rangeValid (BitVec.ofNat 64 OUT_BUF) 32 = true := by
      unfold rangeValid OUT_BUF MEMORY_BYTES; norm_num
    dsimp only [oracleInput, readBuf64]
    rw [show (BitVec.ofNat 64 PAIR_BUF).toNat = PAIR_BUF by unfold PAIR_BUF; norm_num,
        show (BitVec.ofNat 64 OUT_BUF).toNat = OUT_BUF by unfold OUT_BUF; norm_num,
        show (BitVec.ofNat 64 64).toNat = 64 by norm_num,
        show (0 : Word).toNat = 0 from rfl]
    simp only [Nat.zero_mod, ↓reduceIte, COMPRESSION_INPUT_LENGTH, COMPRESSION_OUTPUT_LENGTH,
      show (512 + 7) / 8 = 64 by norm_num, show (256 + 7) / 8 = 32 by norm_num,
      Nat.zero_le, and_self, show PAIR_BUF % 8 = 0 by unfold PAIR_BUF; norm_num,
      show OUT_BUF % 8 = 0 by unfold OUT_BUF; norm_num]
    have hrv1 : rangeValid (BitVec.ofNat 64 PAIR_BUF) 64 = true := hv10
    have hrv2 : rangeValid (BitVec.ofNat 64 OUT_BUF) 32 = true := hv12
    simp only [hrv1, hrv2, and_self, ↓reduceIte]
    apply congrArg (fun x => some (Sum.inl x)); apply BitVec.eq_of_toNat_eq
    rw [if_pos rfl, show (512 + 7) / 8 = 64 by norm_num, BitVec.toNat_ofNat, readBuffer_toNat, Nat.mod_eq_of_lt (readBuffer_lt s PAIR_BUF 64)]
  rw [show 1 + fuel = fuel + 1 by omega]
  have hstep : execute cimg (fuel + 1) s false =
      (do let answer ← World.query (.inr (.inl (readBuf64 s PAIR_BUF)))
          let z ← execute cimg fuel (writeBits s (BitVec.ofNat 64 OUT_BUF) answer) false
          pure (z.charge COMPRESSION_CYCLES 1)) := by
    rw [execute]; rw [hfetch, hx5]; dsimp only [↓reduceIte]; rw [horacle]
    dsimp only [oracleCycles, writeOracleAnswer]; rw [hx12]; rfl
  exact hstep


/-! ### `hard_dispatch_run` (generic per `h : H`) and `hard_dispatch_d15` -/

def sibBits (h : H) : Nat :=
  if hh : h.val + 1 < 7 then b ⟨h.val + 1, hh⟩ else 238

def sibShift (h : H) : Nat := 64 - (sibBits h - 224)
def outShift (h : H) : Nat := 64 - (b h - 224)
def armOf (h : H) : Nat := 6 - h.val
def armPC (h : H) : Nat := 1585 + 34 * armOf h

theorem sibBits_bounds (h : H) : 229 ≤ sibBits h ∧ sibBits h ≤ 238 := by
  fin_cases h <;> decide

theorem outBits_bounds (h : H) : 229 ≤ b h ∧ b h ≤ 235 := by
  fin_cases h <;> decide

theorem k_ge_2 (h : H) : 2 ≤ k h := by
  fin_cases h <;> decide

theorem sibBits_eq (h : H) : 224 + (64 - sibShift h) = sibBits h := by
  fin_cases h <;> decide

theorem outBits_eq (h : H) : 224 + (64 - outShift h) = b h := by
  fin_cases h <;> decide

/-- `checkEvaluation` step for a single `compress_ecall_step` under `recordRows`. -/
theorem eval_record_compress_ecall (oracle : Oracle) (s : MachineState) (fuel : Nat)
    (hfetch : fetch cimg s = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 0)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 PAIR_BUF)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 OUT_BUF)
    (hx13 : s.getReg .x13 = 0) :
    let key := readBuf64 s PAIR_BUF
    let ans := oracle.compression key
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel (writeBits s (BitVec.ofNat 64 OUT_BUF) ans) false))
    checkEvaluation oracle (recordRows (execute cimg (1 + fuel) s false)) =
      ((rest.1.1.charge COMPRESSION_CYCLES 1, PublicRow.compression key ans :: rest.1.2), 1 + rest.2) := by
  rw [compress_ecall_step s fuel hfetch hx5 hx10 hx11 hx12 hx13, record_rows_query,
      check_evaluation_public_bind, check_evaluation_map, record_rows_bind]
  simp only [record_rows_pure, check_evaluation_bind, check_evaluation_pure, queryRows,
    List.singleton_append, List.append_nil]
  rfl

/-- `checkEvaluation` step for a single ordinary instruction under `recordRows`. -/
theorem eval_record_step_one (oracle : Oracle) (s t : MachineState) (instr : Instr) (fuel : Nat)
    (hfetch : fetch cimg s = some (.base instr))
    (hord : ordinaryStep s (.base instr) = some t) :
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
    checkEvaluation oracle (recordRows (execute cimg (1 + fuel) s false)) =
      ((rest.1.1.charge (instructionCycles (.base instr)) 0, rest.1.2), rest.2) := by
  rw [exec_step_one s t instr fuel hfetch hord, record_rows_bind]
  simp only [check_evaluation_bind, record_rows_pure, check_evaluation_pure, List.append_nil]
  rfl

/-- Copying 4 doublewords (32 bytes) from `OUT_BUF` to `PAIR_BUF` leaves `readBuf32 _ PAIR_BUF = readBuf32 s OUT_BUF`
and `readBuf32 _ (PAIR_BUF + 32) = readBuf32 s (PAIR_BUF + 32)`. -/
def copy32Instrs : List Instr := [
  .LD .x31 .x23 (BitVec.ofNat 12 0),  .SD .x24 .x31 (BitVec.ofNat 12 0),
  .LD .x31 .x23 (BitVec.ofNat 12 8),  .SD .x24 .x31 (BitVec.ofNat 12 8),
  .LD .x31 .x23 (BitVec.ofNat 12 16), .SD .x24 .x31 (BitVec.ofNat 12 16),
  .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x24 .x31 (BitVec.ofNat 12 24)
]

theorem buf_off_valid (base off : Nat) (hba : base = OUT_BUF ∨ base = PAIR_BUF)
    (hoff : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 56) :
    let a := BitVec.ofNat 64 base + signExtend12 (BitVec.ofNat 12 off)
    a = BitVec.ofNat 64 (base + off) ∧ a.toNat % 8 = 0 ∧ a.toNat + 8 ≤ MEM_CAP := by
  have hlt : off < 2048 := by rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have heq : BitVec.ofNat 64 base + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (base + off) := by
    rw [se12_ofNat_lt off hlt, ← BitVec.ofNat_add]
  have hto : (BitVec.ofNat 64 (base + off)).toNat = base + off := by
    rw [BitVec.toNat_ofNat]
    rcases hba with rfl|rfl <;> rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [OUT_BUF, PAIR_BUF] <;> norm_num
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, hto]
    rcases hba with rfl|rfl <;> rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [OUT_BUF, PAIR_BUF] <;> norm_num
  · rw [heq, hto]
    rcases hba with rfl|rfl <;> rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [OUT_BUF, PAIR_BUF, MEM_CAP] <;> norm_num


/-! ### `ld_sd_copy8`, `copy32_run`, and `hard_cont_loop_run` -/

theorem write_readBuf32_copy8 (s : MachineState) (src dst soff doff : Nat)
    (hsrc_al : src % 8 = 0) (hdst_al : dst % 8 = 0)
    (hsoff : soff < 2048) (hdoff : doff < 2048)
    (hsa_al : (src + soff) % 8 = 0) (hda_al : (dst + doff) % 8 = 0)
    (hsrc_fit : src + soff + 8 ≤ MEM_CAP) (hdst_fit : dst + doff + 8 ≤ MEM_CAP) :
    let t := execInstrBr (execInstrBr s (.LD .x31 .x23 (BitVec.ofNat 12 soff)))
      (.SD .x24 .x31 (BitVec.ofNat 12 doff))
    s.getReg .x23 = BitVec.ofNat 64 src →
    s.getReg .x24 = BitVec.ofNat 64 dst →
    (∀ j < 8, t.getByte (BitVec.ofNat 64 (dst + doff + j)) = s.getByte (BitVec.ofNat 64 (src + soff + j))) ∧
    (∀ a, alignToDword a ≠ BitVec.ofNat 64 (dst + doff) → t.getByte a = s.getByte a) ∧
    (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) := by
  intro t h23 h24
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hsa_eq : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 soff) = BitVec.ofNat 64 (src + soff) := by
    rw [h23, se12_ofNat_lt soff hsoff, ← BitVec.ofNat_add]
  have hda_eq : s.getReg .x24 + signExtend12 (BitVec.ofNat 12 doff) = BitVec.ofNat 64 (dst + doff) := by
    rw [h24, se12_ofNat_lt doff hdoff, ← BitVec.ofNat_add]
  have ht_mem : t.mem = (s.setMem (BitVec.ofNat 64 (dst + doff)) (s.getMem (BitVec.ofNat 64 (src + soff)))).mem := by
    dsimp only [t, execInstrBr]
    simp only [mem_setPC, mem_setReg, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31),
      getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hsa_eq, hda_eq]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    unfold MachineState.getByte
    have hal_d : alignToDword (BitVec.ofNat 64 (dst + doff + j)) = BitVec.ofNat 64 (dst + doff) := by
      rw [alignToDword_ofNat_lt _ (by omega)]; congr 1; omega
    have hal_s : alignToDword (BitVec.ofNat 64 (src + soff + j)) = BitVec.ofNat 64 (src + soff) := by
      rw [alignToDword_ofNat_lt _ (by omega)]; congr 1; omega
    have hbo_d : byteOffset (BitVec.ofNat 64 (dst + doff + j)) = j := by
      rw [byteOffset_ofNat_lt _ (by omega)]; omega
    have hbo_s : byteOffset (BitVec.ofNat 64 (src + soff + j)) = j := by
      rw [byteOffset_ofNat_lt _ (by omega)]; omega
    rw [hal_d, hal_s, hbo_d, hbo_s]
    have hgm : t.getMem (BitVec.ofNat 64 (dst + doff)) = s.getMem (BitVec.ofNat 64 (src + soff)) := by
      unfold MachineState.getMem; rw [ht_mem]; exact getMem_setMem_self s _ _
    rw [hgm]
  · intro a hne
    unfold MachineState.getByte
    exact congrArg (fun w => extractByte w (byteOffset a)) (by unfold MachineState.getMem; rw [ht_mem]; exact MachineState.getMem_setMem_ne hne)
  · intro r hr
    dsimp only [t, execInstrBr]
    simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ hr]

theorem copy32_run (oracle : Oracle) (s : MachineState) (pc_base fuel : Nat)
    (hfetch : ∀ j < 8, ∀ u : MachineState, u.pc = wordPC (pc_base + j) →
      fetch cimg u = some (.base (copy32Instrs.getD j .EBREAK)))
    (hpc : s.pc = wordPC pc_base)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF) :
    ∃ t : MachineState,
      t.pc = wordPC (pc_base + 8) ∧
      readBuf32 t PAIR_BUF = readBuf32 s OUT_BUF ∧
      readBuf32 t (PAIR_BUF + 32) = readBuf32 s (PAIR_BUF + 32) ∧
      readBuf32 t OUT_BUF = readBuf32 s OUT_BUF ∧
      (∀ a, alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 0) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 8) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 16) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 24) →
            t.getByte a = s.getByte a) ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (8 + fuel) s false)) =
         ((rest.1.1.charge 8 0, rest.1.2), rest.2)) := by
  have hdisj_po : ∀ a b, a < 32 → b < 32 →
      alignToDword (BitVec.ofNat 64 (OUT_BUF + a)) ≠ BitVec.ofNat 64 (PAIR_BUF + (b - b % 8)) := by
    intro a b ha hb heq
    rw [alignToDword_ofNat_lt _ (by unfold OUT_BUF; omega)] at heq
    have := congrArg BitVec.toNat heq
    have hmod_o : (OUT_BUF + a - (OUT_BUF + a) % 8) % 2 ^ 64 = OUT_BUF + a - (OUT_BUF + a) % 8 := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold OUT_BUF; omega))
    have hmod_p : (PAIR_BUF + (b - b % 8)) % 2 ^ 64 = PAIR_BUF + (b - b % 8) := Nat.mod_eq_of_lt (by unfold PAIR_BUF; omega)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hmod_o, hmod_p] at this
    unfold OUT_BUF PAIR_BUF at this; omega
  have hdisj_hi : ∀ a b, a < 32 → b < 32 →
      alignToDword (BitVec.ofNat 64 (PAIR_BUF + 32 + a)) ≠ BitVec.ofNat 64 (PAIR_BUF + (b - b % 8)) := by
    intro a b ha hb heq
    rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; omega)] at heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold PAIR_BUF; omega),
        Nat.mod_eq_of_lt (by unfold PAIR_BUF; omega)] at this
    unfold PAIR_BUF at this; omega
  have hdisj_dw : ∀ off1 off2 j, off1 < 32 → off2 < 32 → j < 8 → off1 % 8 = 0 → off2 % 8 = 0 → off1 ≠ off2 →
      alignToDword (BitVec.ofNat 64 (PAIR_BUF + off1 + j)) ≠ BitVec.ofNat 64 (PAIR_BUF + off2) := by
    intro off1 off2 j h1 h2 hj ha1 ha2 hne heq
    rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; omega)] at heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold PAIR_BUF; omega),
        Nat.mod_eq_of_lt (by unfold PAIR_BUF; omega)] at this
    unfold PAIR_BUF at this; omega
  let step2 := fun (st : MachineState) (off : Nat) =>
    execInstrBr (execInstrBr st (.LD .x31 .x23 (BitVec.ofNat 12 off)))
      (.SD .x24 .x31 (BitVec.ofNat 12 off))
  let s1 := step2 s 0
  let s2 := step2 s1 8
  let s3 := step2 s2 16
  let s4 := step2 s3 24
  have hrun2 : ∀ (st : MachineState) (off k f : Nat),
      (off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) → k + 2 ≤ 8 →
      st.pc = wordPC (pc_base + k) →
      st.getReg .x23 = BitVec.ofNat 64 OUT_BUF →
      st.getReg .x24 = BitVec.ofNat 64 PAIR_BUF →
      fetch cimg st = some (.base (.LD .x31 .x23 (BitVec.ofNat 12 off))) →
      fetch cimg (execInstrBr st (.LD .x31 .x23 (BitVec.ofNat 12 off))) =
        some (.base (.SD .x24 .x31 (BitVec.ofNat 12 off))) →
      (step2 st off).pc = wordPC (pc_base + k + 2) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg f (step2 st off) false))
       checkEvaluation oracle (recordRows (execute cimg (2 + f) st false)) =
         ((rest.1.1.charge 2 0, rest.1.2), rest.2)) := by
    intro st off k f hoff _ hstpc h23 h24 hfa hfb
    have hvo := buf_off_valid OUT_BUF off (Or.inl rfl) (by rcases hoff with rfl|rfl|rfl|rfl <;> simp)
    have hvp := buf_off_valid PAIR_BUF off (Or.inr rfl) (by rcases hoff with rfl|rfl|rfl|rfl <;> simp)
    set m := execInstrBr st (.LD .x31 .x23 (BitVec.ofNat 12 off))
    have hmpc : m.pc = wordPC (pc_base + k + 1) := by dsimp only [m, execInstrBr]; rw [pc_setPC, hstpc, wordPC_add4]
    have hm24 : m.getReg .x24 = BitVec.ofNat 64 PAIR_BUF := by
      dsimp only [m, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31), h24]
    have hsteppc : (step2 st off).pc = wordPC (pc_base + k + 2) := by
      have he : step2 st off = execInstrBr m (.SD .x24 .x31 (BitVec.ofNat 12 off)) := rfl
      rw [he]; dsimp only [execInstrBr]; rw [pc_setPC, hmpc, wordPC_add4]
    refine ⟨hsteppc, ?_⟩
    rw [show 2 + f = 1 + (1 + f) by omega,
        eval_record_step_one oracle st m _ (1 + f) hfa (ord_ld st _ _ _ (by rw [h23]; exact hvo.2.1) (by rw [h23]; exact hvo.2.2)),
        eval_record_step_one oracle m (step2 st off) _ f hfb (ord_sd m _ _ _ (by rw [hm24]; exact hvp.2.1) (by rw [hm24]; exact hvp.2.2))]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f (step2 st off) false)) with
    | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, instructionCycles, Nat.zero_add]; exact congrArg (fun c => ((Execution.mk _ _ c _, _), _)) (by omega)
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have c0 := write_readBuf32_copy8 s OUT_BUF PAIR_BUF 0 0 (by unfold OUT_BUF; norm_num) (by unfold PAIR_BUF; norm_num) (by decide) (by decide) (by unfold OUT_BUF; norm_num) (by unfold PAIR_BUF; norm_num) (by unfold OUT_BUF; norm_num) (by unfold PAIR_BUF; norm_num) hx23 hx24
  have c1 := write_readBuf32_copy8 s1 OUT_BUF PAIR_BUF 8 8 (by unfold OUT_BUF; norm_num) (by unfold PAIR_BUF; norm_num) (by decide) (by decide) (by unfold OUT_BUF; norm_num) (by unfold PAIR_BUF; norm_num) (by unfold OUT_BUF; norm_num) (by unfold PAIR_BUF; norm_num) ((c0.2.2 .x23 (by decide)).trans hx23) ((c0.2.2 .x24 (by decide)).trans hx24)
  have c2 := write_readBuf32_copy8 s2 OUT_BUF PAIR_BUF 16 16 (by unfold OUT_BUF; norm_num) (by unfold PAIR_BUF; norm_num) (by decide) (by decide) (by unfold OUT_BUF; norm_num) (by unfold PAIR_BUF; norm_num) (by unfold OUT_BUF; norm_num) (by unfold PAIR_BUF; norm_num) ((c1.2.2 .x23 (by decide)).trans ((c0.2.2 .x23 (by decide)).trans hx23)) ((c1.2.2 .x24 (by decide)).trans ((c0.2.2 .x24 (by decide)).trans hx24))
  have c3 := write_readBuf32_copy8 s3 OUT_BUF PAIR_BUF 24 24 (by unfold OUT_BUF; norm_num) (by unfold PAIR_BUF; norm_num) (by decide) (by decide) (by unfold OUT_BUF; norm_num) (by unfold PAIR_BUF; norm_num) (by unfold OUT_BUF; norm_num) (by unfold PAIR_BUF; norm_num) ((c2.2.2 .x23 (by decide)).trans ((c1.2.2 .x23 (by decide)).trans ((c0.2.2 .x23 (by decide)).trans hx23))) ((c2.2.2 .x24 (by decide)).trans ((c1.2.2 .x24 (by decide)).trans ((c0.2.2 .x24 (by decide)).trans hx24)))
  have hp0 := hrun2 s 0 0 (6 + fuel) (Or.inl rfl) (by decide) hpc hx23 hx24
    (hfetch 0 (by decide) s hpc)
    (hfetch 1 (by decide) _ (by dsimp only [execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]))
  have hp1 := hrun2 s1 8 2 (4 + fuel) (Or.inr (Or.inl rfl)) (by decide) hp0.1 ((c0.2.2 .x23 (by decide)).trans hx23) ((c0.2.2 .x24 (by decide)).trans hx24)
    (hfetch 2 (by decide) s1 hp0.1)
    (hfetch 3 (by decide) _ (by dsimp only [execInstrBr]; rw [pc_setPC, hp0.1, wordPC_add4]))
  have hp2 := hrun2 s2 16 4 (2 + fuel) (Or.inr (Or.inr (Or.inl rfl))) (by decide) hp1.1 ((c1.2.2 .x23 (by decide)).trans ((c0.2.2 .x23 (by decide)).trans hx23)) ((c1.2.2 .x24 (by decide)).trans ((c0.2.2 .x24 (by decide)).trans hx24))
    (hfetch 4 (by decide) s2 hp1.1)
    (hfetch 5 (by decide) _ (by dsimp only [execInstrBr]; rw [pc_setPC, hp1.1, wordPC_add4]))
  have hp3 := hrun2 s3 24 6 fuel (Or.inr (Or.inr (Or.inr rfl))) (by decide) hp2.1 ((c2.2.2 .x23 (by decide)).trans ((c1.2.2 .x23 (by decide)).trans ((c0.2.2 .x23 (by decide)).trans hx23))) ((c2.2.2 .x24 (by decide)).trans ((c1.2.2 .x24 (by decide)).trans ((c0.2.2 .x24 (by decide)).trans hx24)))
    (hfetch 6 (by decide) s3 hp2.1)
    (hfetch 7 (by decide) _ (by dsimp only [execInstrBr]; rw [pc_setPC, hp2.1, wordPC_add4]))
  refine ⟨s4, hp3.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [readBuf32, readBuf32, readBuffer_toNat, readBuffer_toNat]; apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi; congr 2
    have hsplit : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    rcases hsplit with h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
    · rw [show PAIR_BUF + i = PAIR_BUF + 0 + i by omega, c3.2.1 _ (hdisj_dw 0 24 i (by decide) (by decide) h0 (by decide) (by decide) (by decide)),
          c2.2.1 _ (hdisj_dw 0 16 i (by decide) (by decide) h0 (by decide) (by decide) (by decide)),
          c1.2.1 _ (hdisj_dw 0 8 i (by decide) (by decide) h0 (by decide) (by decide) (by decide))]
      exact c0.1 i h0
    · have h1 := c1.1 (i - 8) (by omega)
      rw [show PAIR_BUF + 8 + (i - 8) = PAIR_BUF + i by omega, show OUT_BUF + 8 + (i - 8) = OUT_BUF + i by omega] at h1
      rw [show PAIR_BUF + i = PAIR_BUF + 8 + (i - 8) by omega,
          c3.2.1 _ (hdisj_dw 8 24 (i-8) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)),
          c2.2.1 _ (hdisj_dw 8 16 (i-8) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)),
          show PAIR_BUF + 8 + (i - 8) = PAIR_BUF + i by omega, h1, c0.2.1 _ (hdisj_po i 0 hi (by decide))]
    · have h2 := c2.1 (i - 16) (by omega)
      rw [show PAIR_BUF + 16 + (i - 16) = PAIR_BUF + i by omega, show OUT_BUF + 16 + (i - 16) = OUT_BUF + i by omega] at h2
      rw [show PAIR_BUF + i = PAIR_BUF + 16 + (i - 16) by omega,
          c3.2.1 _ (hdisj_dw 16 24 (i-16) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)),
          show PAIR_BUF + 16 + (i - 16) = PAIR_BUF + i by omega, h2, c1.2.1 _ (hdisj_po i 8 hi (by decide)), c0.2.1 _ (hdisj_po i 0 hi (by decide))]
    · have := c3.1 (i - 24) (by omega)
      rw [show PAIR_BUF + 24 + (i - 24) = PAIR_BUF + i by omega,
          show OUT_BUF + 24 + (i - 24) = OUT_BUF + i by omega] at this
      rw [this, c2.2.1 _ (hdisj_po i 16 hi (by decide)), c1.2.1 _ (hdisj_po i 8 hi (by decide)), c0.2.1 _ (hdisj_po i 0 hi (by decide))]
  · apply readBuffer_congr; intro i hi
    rw [c3.2.1 _ (hdisj_hi i 24 hi (by decide)), c2.2.1 _ (hdisj_hi i 16 hi (by decide)),
        c1.2.1 _ (hdisj_hi i 8 hi (by decide)), c0.2.1 _ (hdisj_hi i 0 hi (by decide))]
  · apply readBuffer_congr; intro i hi
    rw [c3.2.1 _ (hdisj_po i 24 hi (by decide)), c2.2.1 _ (hdisj_po i 16 hi (by decide)),
        c1.2.1 _ (hdisj_po i 8 hi (by decide)), c0.2.1 _ (hdisj_po i 0 hi (by decide))]
  · intro a hp0 hp8 hp16 hp24
    exact (c3.2.1 a hp24).trans ((c2.2.1 a hp16).trans ((c1.2.1 a hp8).trans (c0.2.1 a hp0)))
  · intro r hr
    exact (c3.2.2 r hr).trans ((c2.2.2 r hr).trans ((c1.2.2 r hr).trans (c0.2.2 r hr)))
  · rw [show 8 + fuel = 2 + (6 + fuel) by omega, hp0.2,
        show 6 + fuel = 2 + (4 + fuel) by omega, hp1.2,
        show 4 + fuel = 2 + (2 + fuel) by omega, hp2.2,
        show 2 + fuel = 2 + fuel by rfl, hp3.2]
    cases hres : checkEvaluation oracle (recordRows (execute cimg fuel s4 false)) with
    | mk p q => cases p with | mk ex rs => cases ex; simp only [Execution.charge, Nat.add_zero, Nat.zero_add]; simp only [show ∀ x, 2 + (2 + (2 + (2 + x))) = 8 + x by intro x; omega]


/-! ### Continuation loop, single arm, and full `hard_dispatch` (`ch[1585..1828)`) -/

def hardArmJalImm (h : H) : Nat := 2091624 - 136 * armOf h

theorem se21_hardArmJal (h : H) :
    wordPC (armPC h + 33) + signExtend21 (BitVec.ofNat 21 (hardArmJalImm h)) = wordPC 236 := by
  have hval : signExtend21 (BitVec.ofNat 21 (hardArmJalImm h)) =
      BitVec.ofNat 64 (2 ^ 64 - (2097152 - hardArmJalImm h)) := by
    unfold signExtend21
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend]
    have hlt : hardArmJalImm h < 2 ^ 21 := by fin_cases h <;> decide
    have hge : 2 ^ 21 ≤ 2 * hardArmJalImm h := by fin_cases h <;> decide
    have hmsb : (BitVec.ofNat 21 (hardArmJalImm h)).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hge
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    fin_cases h <;> norm_num [hardArmJalImm, armOf]
  rw [hval]; unfold wordPC
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  fin_cases h <;> norm_num [armPC, hardArmJalImm, armOf]

theorem se13_lp_back (base : Nat) (hfit : 4096 + 4 * (base + 28) < 2 ^ 64) (hge : 10 ≤ base + 28) :
    wordPC (base + 28) + signExtend13 (BitVec.ofNat 13 8152) = wordPC (base + 18) := by
  have hval : signExtend13 (BitVec.ofNat 13 8152) = BitVec.ofNat 64 (2 ^ 64 - 40) := by
    unfold signExtend13
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 13 8152).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat]; norm_num
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; norm_num
  rw [hval]; unfold wordPC
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : (4096 + 4 * (base + 28)) % 2 ^ 64 = 4096 + 4 * (base + 28) := Nat.mod_eq_of_lt hfit
  have h2 : (2 ^ 64 - 40) % 2 ^ 64 = 2 ^ 64 - 40 := by norm_num
  have h3 : (4096 + 4 * (base + 18)) % 2 ^ 64 = 4096 + 4 * (base + 18) := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3]; omega

theorem se21_d15_621 :
    wordPC 1827 + signExtend21 (BitVec.ofNat 21 2092328) = wordPC 621 := by
  have hval : signExtend21 (BitVec.ofNat 21 2092328) = BitVec.ofNat 64 (2 ^ 64 - 4824) := by
    unfold signExtend21
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 21 2092328).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat]; norm_num
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; norm_num
  rw [hval]; unfold wordPC
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; norm_num

theorem fetch_hard_arm (h : H) (j : Nat) (hj : j < 34) (s : MachineState)
    (hpc : s.pc = wordPC (armPC h + j)) :
    fetch cimg s = some (.base (hardDispatchInstrs.getD (34 * armOf h + j) .EBREAK)) := by
  have hlt : 34 * armOf h + j < 243 := by have := h.isLt; unfold armOf; omega
  exact fetch_hardDispatchInstrs (34 * armOf h + j) hlt s (by rw [hpc]; unfold armPC; congr 1; omega)

private theorem fetch_hard_arm_eq (h : H) (j : Nat) (hj : j < 34) (instr : Instr) (s : MachineState)
    (hpc : s.pc = wordPC (armPC h + j))
    (heq : hardDispatchInstrs.getD (34 * armOf h + j) .EBREAK = instr) :
    fetch cimg s = some (.base instr) := by
  rw [← heq]; exact fetch_hard_arm h j hj s hpc

private theorem fetch_hd_eq (idx : Nat) (hi : idx < 243) (instr : Instr) (s : MachineState)
    (hpc : s.pc = wordPC (1585 + idx))
    (heq : hardDispatchInstrs.getD idx .EBREAK = instr) :
    fetch cimg s = some (.base instr) := by
  rw [← heq]; exact fetch_hardDispatchInstrs idx hi s hpc

/-- Continuation loop for `h : H`, running `m` rounds (`1 ≤ m ≤ k h - 1`) from `armPC h + 18`. -/
private theorem writeBits_out_byte_frame (s : MachineState) (ans : BitVec 256) (a : Word)
    (hne : ∀ k < 32, alignToDword a ≠ alignToDword (BitVec.ofNat 64 (OUT_BUF + k))) :
    (writeBits s (BitVec.ofNat 64 OUT_BUF) ans).getByte a = s.getByte a := by
  unfold MachineState.getByte
  exact congrArg (fun w => extractByte w (byteOffset a))
    (writeBits_memory_outside s (BitVec.ofNat 64 OUT_BUF) (alignToDword a) ans
      (fun k hk => by rw [← BitVec.ofNat_add]; exact hne k hk))

private theorem writeBits_out_frame_4 (s : MachineState) (ans : BitVec 256) (a : Word)
    (ho0 : alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 0))
    (ho8 : alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 8))
    (ho16 : alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 16))
    (ho24 : alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 24)) :
    (writeBits s (BitVec.ofNat 64 OUT_BUF) ans).getByte a = s.getByte a := by
  refine writeBits_out_byte_frame s ans a (fun k hk => ?_)
  rw [alignToDword_ofNat_lt _ (by unfold OUT_BUF; omega)]
  by_cases h0 : k < 8
  · rwa [show OUT_BUF + k - (OUT_BUF + k) % 8 = OUT_BUF + 0 by unfold OUT_BUF; omega]
  by_cases h1 : k < 16
  · rwa [show OUT_BUF + k - (OUT_BUF + k) % 8 = OUT_BUF + 8 by unfold OUT_BUF; omega]
  by_cases h2 : k < 24
  · rwa [show OUT_BUF + k - (OUT_BUF + k) % 8 = OUT_BUF + 16 by unfold OUT_BUF; omega]
  · rwa [show OUT_BUF + k - (OUT_BUF + k) % 8 = OUT_BUF + 24 by unfold OUT_BUF; omega]

theorem hard_cont_loop_run (oracle : Oracle) (h : H) (m idx : Nat) (r : Key)
    (hm1 : 1 ≤ m) (hidx : idx + m = k h)
    (s : MachineState) (fuel : Nat)
    (hpc : s.pc = wordPC (armPC h + 18))
    (hx5 : s.getReg .x5 = 0)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 m)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 PAIR_BUF)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 OUT_BUF)
    (hx13 : s.getReg .x13 = 0)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hpad : readBuf32 s (PAIR_BUF + 32) = pad h)
    (hy : readBuf32 s OUT_BUF = oracle.compression (keyAt oracle.compression h r (idx - 1)))
    (hidx_pos : 1 ≤ idx) :
    ∃ t : MachineState, ∃ rows_m : List PublicRow,
      t.pc = wordPC (armPC h + 29) ∧
      readBuf32 t OUT_BUF = oracle.compression (keyAt oracle.compression h r (k h - 1)) ∧
      (∀ reg, reg ≠ .x7 → reg ≠ .x31 → t.getReg reg = s.getReg reg) ∧
      (∀ a, alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 0) →
            alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 8) →
            alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 16) →
            alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 24) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 0) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 8) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 16) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 24) →
            t.getByte a = s.getByte a) ∧
      (∀ i, idx ≤ i → i < k h →
        PublicRow.compression (keyAt oracle.compression h r i)
          (oracle.compression (keyAt oracle.compression h r i)) ∈ rows_m) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (11 * m + fuel) s false)) =
         ((rest.1.1.charge (m * (10 + COMPRESSION_CYCLES)) m, rows_m ++ rest.1.2), m + rest.2)) := by
  induction m generalizing idx s fuel with
  | zero => omega
  | succ m ih =>
    -- Run copy32Instrs (8 instrs: offsets 18..25)
    have hfcopy : ∀ j < 8, ∀ u : MachineState, u.pc = wordPC (armPC h + 18 + j) →
        fetch cimg u = some (.base (copy32Instrs.getD j .EBREAK)) := by
      intro j hj u upc
      exact fetch_hard_arm_eq h (18 + j) (by omega) _ u (by rw [upc]; congr 1; omega) (by fin_cases h <;> interval_cases j <;> rfl)
    obtain ⟨u, upc, hu_lo, hu_hi, hu_out, hubyte, hureg, hurun⟩ :=
      copy32_run oracle s (armPC h + 18) (3 + 11 * m + fuel) hfcopy hpc hx23 hx24
    have hu_key : readBuf64 u PAIR_BUF = keyAt oracle.compression h r idx := by
      rw [readBuffer_split64, hu_hi, hpad, hu_lo, hy]
      have : keyAt oracle.compression h r idx =
          cont h (oracle.compression (keyAt oracle.compression h r (idx - 1))) := by
        cases idx with
        | zero => omega
        | succ d => rfl
      rw [this]; unfold cont; rfl
    have hf_ec : fetch cimg u = some (.base .ECALL) := by
      exact fetch_hard_arm_eq h 26 (by decide) _ u upc (by fin_cases h <;> rfl)
    have hec := eval_record_compress_ecall oracle u (2 + 11 * m + fuel) hf_ec
      ((hureg .x5 (by decide)).trans hx5) ((hureg .x10 (by decide)).trans hx10)
      ((hureg .x11 (by decide)).trans hx11) ((hureg .x12 (by decide)).trans hx12)
      ((hureg .x13 (by decide)).trans hx13)
    let ans := oracle.compression (keyAt oracle.compression h r idx)
    obtain ⟨v, hv_eq⟩ : ∃ v : MachineState, v = writeBits u (BitVec.ofNat 64 OUT_BUF) ans := ⟨_, rfl⟩
    have hv_pc : v.pc = wordPC (armPC h + 27) := by
      rw [hv_eq]; unfold writeBits; rw [pc_setPC, upc, wordPC_add4]
    have hv_out : readBuf32 v OUT_BUF = ans := by
      rw [hv_eq]; exact writeBits_readBuf32 u ans (by unfold OUT_BUF MEM_CAP; norm_num)
    have hv_reg : ∀ reg, v.getReg reg = u.getReg reg := fun reg => by
      rw [hv_eq]; exact writeBits_register u (BitVec.ofNat 64 OUT_BUF) ans reg
    have hf27 : fetch cimg v = some (.base (.ADDI .x7 .x7 (BitVec.ofNat 12 4095))) :=
      fetch_hard_arm_eq h 27 (by decide) _ v hv_pc (by fin_cases h <;> rfl)
    obtain ⟨v1, hv1_eq⟩ : ∃ v1 : MachineState, v1 = execInstrBr v (.ADDI .x7 .x7 (BitVec.ofNat 12 4095)) := ⟨_, rfl⟩
    have hv1_pc : v1.pc = wordPC (armPC h + 28) := by
      rw [hv1_eq]; dsimp only [execInstrBr]; rw [pc_setPC, hv_pc, wordPC_add4]
    have hse_neg1 : signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (2 ^ 64 - 1) := by
      unfold signExtend12; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
      have hmsb : (BitVec.ofNat 12 4095).msb = true := by
        rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat]; norm_num
      rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; norm_num
    have hv1_x7 : v1.getReg .x7 = BitVec.ofNat 64 m := by
      rw [hv1_eq]; dsimp only [execInstrBr]
      rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hv_reg,
          (hureg .x7 (by decide)).trans hx7, hse_neg1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hmlt : m < k h := by omega
      have hkle : k h ≤ 24 := by fin_cases h <;> decide
      rw [Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : m < 2 ^ 64),
          show (2 ^ 64 - 1) % 2 ^ 64 = 2 ^ 64 - 1 by norm_num]
      omega
    have hf28 : fetch cimg v1 = some (.base (.BNE .x7 .x0 (BitVec.ofNat 13 8152))) :=
      fetch_hard_arm_eq h 28 (by decide) _ v1 hv1_pc (by fin_cases h <;> rfl)
    obtain ⟨v2, hv2_eq⟩ : ∃ v2 : MachineState, v2 = execInstrBr v1 (.BNE .x7 .x0 (BitVec.ofNat 13 8152)) := ⟨_, rfl⟩
    have hhi_v : readBuf32 v (PAIR_BUF + 32) = pad h := by
      refine (readBuffer_congr v u (PAIR_BUF + 32) 32 (fun j hj => ?_)).trans (hu_hi.trans hpad)
      rw [hv_eq]
      exact writeBits_out_byte_frame u ans (BitVec.ofNat 64 (PAIR_BUF + 32 + j)) (fun k hk => by
        rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; omega),
            alignToDword_ofNat_lt _ (by unfold OUT_BUF; omega)]
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold PAIR_BUF; omega)),
            Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold OUT_BUF; omega))] at this
        unfold PAIR_BUF OUT_BUF at this; omega)
    have hm_v2_all : v2.mem = v.mem := by
      have hm_bne : ∀ (w : MachineState) (r1 r2 : Reg) (imm : BitVec 13), (execInstrBr w (.BNE r1 r2 imm)).mem = w.mem := by
        intro w r1 r2 imm; dsimp only [execInstrBr]; split <;> rw [mem_setPC]
      have hm_addi : ∀ (w : MachineState) (rd rs1 : Reg) (imm : BitVec 12), (execInstrBr w (.ADDI rd rs1 imm)).mem = w.mem := by
        intro w rd rs1 imm; dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
      rw [hv2_eq, hm_bne, hv1_eq, hm_addi]
    have gb_of_mem : ∀ (st1 st2 : MachineState) (a : Word), st1.mem = st2.mem → st1.getByte a = st2.getByte a := by
      intro st1 st2 a hm; unfold MachineState.getByte MachineState.getMem; rw [hm]
    have hv2_frame_byte : ∀ a,
        alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 0) →
        alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 8) →
        alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 16) →
        alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 24) →
        alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 0) →
        alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 8) →
        alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 16) →
        alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 24) →
        v2.getByte a = s.getByte a := fun a ho0 ho8 ho16 ho24 hp0 hp8 hp16 hp24 =>
      (gb_of_mem v2 v a hm_v2_all).trans (by rw [hv_eq]; exact (writeBits_out_frame_4 u ans a ho0 ho8 ho16 ho24).trans (hubyte a hp0 hp8 hp16 hp24))
    have hec_v : checkEvaluation oracle (recordRows (execute cimg (1 + (2 + 11 * m + fuel)) u false)) =
        let rest := checkEvaluation oracle (recordRows (execute cimg (2 + 11 * m + fuel) v false))
        ((rest.1.1.charge COMPRESSION_CYCLES 1, PublicRow.compression (keyAt oracle.compression h r idx) ans :: rest.1.2), 1 + rest.2) := by
      rw [hv_eq]; simpa only [hu_key] using hec
    cases m with
    | zero =>
      have heq0 : ¬ ((v1.getReg .x7 != v1.getReg .x0) = true) := by
        rw [bne_iff_ne, not_not, hv1_x7]
        rw [hv1_eq]; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x0 ≠ .x7)]
        rw [hv_reg .x0, hureg .x0 (by decide)]; simp [MachineState.getReg]
      have hv2_pc : v2.pc = wordPC (armPC h + 29) := by
        rw [hv2_eq]; dsimp only [execInstrBr]; rw [ite_eq_right heq0, pc_setPC, hv1_pc, wordPC_add4]
      refine ⟨v2, [PublicRow.compression (keyAt oracle.compression h r idx) ans], hv2_pc, ?_, ?_, hv2_frame_byte, ?_, ?_⟩
      · have hbuf_v2 : readBuf32 v2 OUT_BUF = readBuf32 v OUT_BUF :=
          readBuffer_congr v2 v OUT_BUF 32 (fun _ _ => gb_of_mem v2 v _ hm_v2_all)
        rw [hbuf_v2, hv_out]; change oracle.compression (keyAt oracle.compression h r idx) = _
        rw [show idx = k h - 1 by omega]
      · intro reg h7 h31
        rw [hv2_eq]; dsimp only [execInstrBr]
        rw [ite_eq_right heq0, getReg_setPC, hv1_eq]; dsimp only [execInstrBr]
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7, hv_reg]
        exact hureg reg h31
      · intro i hi1 hi2
        have : i = idx := by omega
        subst this; exact List.Mem.head _
      · have hs1 := eval_record_step_one oracle v v1 _ (1 + fuel) hf27 (hv1_eq ▸ ord_addi v .x7 .x7 (BitVec.ofNat 12 4095))
        have hs2 := eval_record_step_one oracle v1 v2 _ fuel hf28 (hv2_eq ▸ ord_bne v1 .x7 .x0 (BitVec.ofNat 13 8152))
        rw [show 11 * 1 + fuel = 8 + (3 + 11 * 0 + fuel) by omega, hurun,
            show 3 + 11 * 0 + fuel = 1 + (2 + 11 * 0 + fuel) by omega, hec_v,
            show 2 + 11 * 0 + fuel = 1 + (1 + fuel) by omega, hs1, hs2]
        cases hres : checkEvaluation oracle (recordRows (execute cimg fuel v2 false)) with
        | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, instructionCycles, List.singleton_append, Nat.add_zero, Nat.zero_add]; exact congrArg (fun c => ((Execution.mk _ _ c _, _), _)) (by omega)
    | succ m' =>
      have hne0 : (v1.getReg .x7 != v1.getReg .x0) = true := by
        rw [bne_iff_ne, hv1_x7]; intro heq
        have := congrArg BitVec.toNat heq
        have hkle : k h ≤ 24 := by fin_cases h <;> decide
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m' + 1 < 2 ^ 64)] at this
        change m' + 1 = 0 at this; omega
      have hv2_pc : v2.pc = wordPC (armPC h + 18) := by
        rw [hv2_eq]; dsimp only [execInstrBr]; rw [ite_eq_left hne0, hv1_pc]
        exact se13_lp_back (armPC h) (by fin_cases h <;> norm_num [armPC, armOf]) (by fin_cases h <;> decide)
      have hv2_reg : ∀ reg, reg ≠ .x7 → reg ≠ .x31 → v2.getReg reg = s.getReg reg := fun reg h7 h31 => by
        rw [hv2_eq]; dsimp only [execInstrBr]
        rw [ite_eq_left hne0, getReg_setPC, hv1_eq]; dsimp only [execInstrBr]
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7, hv_reg]
        exact hureg reg h31
      have hv2_x7 : v2.getReg .x7 = BitVec.ofNat 64 (m' + 1) := by
        rw [hv2_eq]; dsimp only [execInstrBr]; rw [ite_eq_left hne0, getReg_setPC, hv1_x7]
      have hv2_out : readBuf32 v2 OUT_BUF = oracle.compression (keyAt oracle.compression h r ((idx + 1) - 1)) := by
        have hbuf_v2 : readBuf32 v2 OUT_BUF = readBuf32 v OUT_BUF :=
          readBuffer_congr v2 v OUT_BUF 32 (fun _ _ => gb_of_mem v2 v _ hm_v2_all)
        rw [hbuf_v2, hv_out]; rfl
      have hv2_hi : readBuf32 v2 (PAIR_BUF + 32) = pad h := by
        have hbuf_v2 : readBuf32 v2 (PAIR_BUF + 32) = readBuf32 v (PAIR_BUF + 32) :=
          readBuffer_congr v2 v (PAIR_BUF + 32) 32 (fun _ _ => gb_of_mem v2 v _ hm_v2_all)
        rw [hbuf_v2, hhi_v]
      obtain ⟨t, rows_r, tpc, tout, treg, tbyte, trows, trun⟩ :=
        ih (idx + 1) (by omega) (by omega) v2 fuel hv2_pc
          ((hv2_reg .x5 (by decide) (by decide)).trans hx5) hv2_x7
          ((hv2_reg .x10 (by decide) (by decide)).trans hx10)
          ((hv2_reg .x11 (by decide) (by decide)).trans hx11)
          ((hv2_reg .x12 (by decide) (by decide)).trans hx12)
          ((hv2_reg .x13 (by decide) (by decide)).trans hx13)
          ((hv2_reg .x23 (by decide) (by decide)).trans hx23)
          ((hv2_reg .x24 (by decide) (by decide)).trans hx24)
          hv2_hi hv2_out (by omega)
      refine ⟨t, PublicRow.compression (keyAt oracle.compression h r idx) ans :: rows_r, tpc, tout,
        fun reg h7 h31 => (treg reg h7 h31).trans (hv2_reg reg h7 h31),
        fun a ho0 ho8 ho16 ho24 hp0 hp8 hp16 hp24 =>
          (tbyte a ho0 ho8 ho16 ho24 hp0 hp8 hp16 hp24).trans
            (hv2_frame_byte a ho0 ho8 ho16 ho24 hp0 hp8 hp16 hp24),
        fun i hi1 hi2 => by
          by_cases heq : i = idx
          · subst heq; exact List.Mem.head _
          · exact List.Mem.tail _ (trows i (by omega) hi2),
        ?_⟩
      have hs1 := eval_record_step_one oracle v v1 _ (1 + (11 * (m' + 1) + fuel)) hf27 (hv1_eq ▸ ord_addi v .x7 .x7 (BitVec.ofNat 12 4095))
      have hs2 := eval_record_step_one oracle v1 v2 _ (11 * (m' + 1) + fuel) hf28 (hv2_eq ▸ ord_bne v1 .x7 .x0 (BitVec.ofNat 13 8152))
      rw [show 11 * (m' + 1 + 1) + fuel = 8 + (3 + 11 * (m' + 1) + fuel) by omega, hurun,
          show 3 + 11 * (m' + 1) + fuel = 1 + (2 + 11 * (m' + 1) + fuel) by omega, hec_v,
          show 2 + 11 * (m' + 1) + fuel = 1 + (1 + (11 * (m' + 1) + fuel)) by omega, hs1, hs2, trun]
      cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
      | mk pq n =>
        rcases pq with ⟨⟨e0, e1, e2, e3⟩, rs⟩
        dsimp only [Execution.charge, instructionCycles, List.cons_append]
        exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by simp only [Nat.add_mul, Nat.one_mul]; omega, by omega⟩) rfl) (by omega)


/-! ### Full `hard_dispatch_skip`, `hard_arm_run`, `hard_dispatch_run`, and `hard_dispatch_d15` -/

theorem se13_132 (base : Nat) (hfit : 4096 + 4 * (base + 34) < 2 ^ 64) :
    wordPC (base + 1) + signExtend13 (BitVec.ofNat 13 132) = wordPC (base + 34) := by
  rw [se13_ofNat_lt 132 (by omega)]
  exact wordPC_add_words (base + 1) 33 hfit

theorem hard_skip_arms (oracle : Oracle) (s : MachineState) (want target arm fuel : Nat)
    (harm : arm ≤ target) (htarget : target ≤ 7)
    (hpc : s.pc = wordPC (1585 + 34 * arm))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 want)
    (hne_range : ∀ a, arm ≤ a → a < target → want ≠ 7 - a)
    (hwant_lt : want < 2 ^ 64) :
    ∃ u : MachineState,
      u.pc = wordPC (1585 + 34 * target) ∧
      (∀ r, r ≠ .x7 → u.getReg r = s.getReg r) ∧
      u.mem = s.mem ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel u false))
       checkEvaluation oracle (recordRows (execute cimg (2 * (target - arm) + fuel) s false)) =
         ((rest.1.1.charge (2 * (target - arm)) 0, rest.1.2), rest.2)) := by
  induction n : target - arm generalizing arm s fuel with
  | zero =>
    have heq : arm = target := by omega
    subst heq
    refine ⟨s, hpc, fun _ _ => rfl, rfl, ?_⟩
    simp only [Nat.mul_zero, Nat.zero_add]
    cases h : checkEvaluation oracle (recordRows (execute cimg fuel s false)) with
    | mk p q => cases p with | mk ex rs => cases ex; simp [Execution.charge]
  | succ k ih =>
    have hlt : arm < target := by omega
    have harm_lt : arm < 7 := by omega
    have hne_val : want ≠ 7 - arm := hne_range arm (le_refl _) hlt
    have hf0 : fetch cimg s = some (.base (.ADDI .x7 .x0 (BitVec.ofNat 12 (7 - arm)))) := by
      exact fetch_hd_eq (34 * arm) (by omega) _ s (by rw [hpc]) (by interval_cases arm <;> rfl)
    let s1 := execInstrBr s (.ADDI .x7 .x0 (BitVec.ofNat 12 (7 - arm)))
    have hp1 : s1.pc = wordPC (1585 + 34 * arm + 1) := by
      dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
    have hf1 : fetch cimg s1 = some (.base (.BNE .x29 .x7 (BitVec.ofNat 13 132))) := by
      exact fetch_hd_eq (34 * arm + 1) (by omega) _ s1 (by rw [hp1]; congr 1) (by interval_cases arm <;> rfl)
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 want := by
      dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x7), hx29]
    have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 (7 - arm) := by
      dsimp only [s1, execInstrBr]
      rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), se12_ofNat_lt (7 - arm) (by omega)]; change 0 + _ = _; exact BitVec.zero_add _
    have hne_reg : s1.getReg .x29 ≠ s1.getReg .x7 := by
      rw [hs1_x29, hs1_x7]; intro heq; apply hne_val
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant_lt,
          Nat.mod_eq_of_lt (by omega : 7 - arm < 2 ^ 64)] at this
      exact this
    have hbne : (s1.getReg .x29 != s1.getReg .x7) = true := bne_iff_ne.mpr hne_reg
    let s2 := execInstrBr s1 (.BNE .x29 .x7 (BitVec.ofNat 13 132))
    have hp2 : s2.pc = wordPC (1585 + 34 * (arm + 1)) := by
      dsimp only [s2, execInstrBr]
      rw [ite_eq_left hbne, pc_setPC, hp1]
      exact (se13_132 (1585 + 34 * arm) (by omega)).trans (by congr 1)
    have hs2_reg : ∀ r, r ≠ .x7 → s2.getReg r = s.getReg r := fun r hr => by
      have he : s2 = s1.setPC (s1.pc + signExtend13 (BitVec.ofNat 13 132)) := by
        dsimp only [s2, execInstrBr]; exact ite_eq_left hbne
      rw [he, getReg_setPC]; dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hr]
    have hs2_mem : s2.mem = s.mem := by
      have he : s2 = s1.setPC (s1.pc + signExtend13 (BitVec.ofNat 13 132)) := by
        dsimp only [s2, execInstrBr]; exact ite_eq_left hbne
      rw [he]; rfl
    obtain ⟨u, upc, ureg, umem, urun⟩ :=
      ih s2 (arm + 1) fuel (by omega) hp2 ((hs2_reg .x29 (by decide)).trans hx29)
        (fun a ha1 ha2 => hne_range a (by omega) ha2) (by omega)
    refine ⟨u, upc, fun r hr => (ureg r hr).trans (hs2_reg r hr), umem.trans hs2_mem, ?_⟩
    rw [show 2 * (k + 1) + fuel = 1 + (1 + (2 * k + fuel)) by omega,
        eval_record_step_one oracle s s1 _ (1 + (2 * k + fuel)) hf0 (ord_addi s _ _ _),
        eval_record_step_one oracle s1 s2 _ (2 * k + fuel) hf1 (ord_bne s1 _ _ _),
        urun]
    cases hres : checkEvaluation oracle (recordRows (execute cimg fuel u false)) with
    | mk p q => cases p with | mk ex rs => cases ex; simp only [Execution.charge, instructionCycles, Nat.zero_add]; exact congrArg (fun c => ((Execution.mk _ _ c _, _), _)) (by omega)

/-- `x29 = 8` (`d = 15`): skips all 7 hardened arms, masks sibling at `x28` to `238` bits,
jumps to `wordPC 621` (unhardened compression + 238b mask). -/
theorem hard_dispatch_d15 (oracle : Oracle) (s : MachineState) (node fuel : Nat)
    (hpc : s.pc = wordPC 1585)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 8)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (PAIR_BUF + (if node % 2 = 1 then 28 else 60))) :
    ∃ t : MachineState,
      t.pc = wordPC 621 ∧
      readBuf32 t (PAIR_BUF + (if node % 2 = 1 then 0 else 32)) =
        BitVec.ofNat 256 (low 238 (readBuf32 s (PAIR_BUF + (if node % 2 = 1 then 0 else 32)))) ∧
      readBuf32 t (PAIR_BUF + (if node % 2 = 1 then 32 else 0)) =
        readBuf32 s (PAIR_BUF + (if node % 2 = 1 then 32 else 0)) ∧
      readBuf32 t OUT_BUF = readBuf32 s OUT_BUF ∧
      (∀ r, r ≠ .x7 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (19 + fuel) s false)) =
         ((rest.1.1.charge 19 0, rest.1.2), rest.2)) := by
  obtain ⟨u, upc, ureg, umem, urun⟩ :=
    hard_skip_arms oracle s 8 7 0 (5 + fuel) (by decide) (by decide) hpc hx29 (fun a _ ha => by omega) (by norm_num)
  have hupc : u.pc = wordPC 1823 := by simpa using upc
  let sibBase := PAIR_BUF + (if node % 2 = 1 then 0 else 32)
  let othBase := PAIR_BUF + (if node % 2 = 1 then 32 else 0)
  have hux28 : u.getReg .x28 = BitVec.ofNat 64 (sibBase + 28) := by
    rw [ureg .x28 (by decide), hx28]; congr 1; by_cases hodd : node % 2 = 1 <;> simp [sibBase, hodd]
  have hfmask : ∀ j < 4, ∀ w : MachineState, w.pc = wordPC (1823 + j) →
      fetch cimg w = some (.base (([
        .LHU .x31 .x28 (BitVec.ofNat 12 0),
        .SLLI .x31 .x31 (BitVec.ofNat 6 50),
        .SRLI .x31 .x31 (BitVec.ofNat 6 50),
        .SW .x28 .x31 (BitVec.ofNat 12 0)
      ] : List Instr).getD j .EBREAK)) := by
    intro j hj w wpc
    exact fetch_hd_eq (238 + j) (by omega) _ w (by rw [wpc]; congr 1; omega) (by interval_cases j <;> rfl)
  obtain ⟨v, vpc, hv_sib, hv_reg, hv_mem, hv_run⟩ :=
    mask_tail_run u sibBase 28 50 1823 238 hfmask hupc hux28
      (by dsimp only [sibBase]; unfold PAIR_BUF; split <;> norm_num) rfl (by decide) (by decide)
      (by dsimp only [sibBase]; unfold PAIR_BUF MEM_CAP; split <;> norm_num)
  have hvpc' : v.pc = wordPC 1827 := by simpa using vpc
  have hfjal : fetch cimg v = some (.base (.JAL .x0 (BitVec.ofNat 21 2092328))) := by
    exact fetch_hd_eq 242 (by decide) _ v hvpc' rfl
  let t := execInstrBr v (.JAL .x0 (BitVec.ofNat 21 2092328))
  have htpc : t.pc = wordPC 621 := by
    dsimp only [t, execInstrBr]; rw [pc_setPC, hvpc']; exact se21_d15_621
  have htm : t.mem = v.mem := by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg]
  refine ⟨t, htpc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show readBuf32 t sibBase = readBuf32 v sibBase from readBuffer_congr t v sibBase 32
        (fun _ _ => by simp only [MachineState.getByte, MachineState.getMem, htm]),
        hv_sib, show readBuf32 u sibBase = readBuf32 s sibBase from readBuffer_congr u s sibBase 32
        (fun _ _ => by simp only [MachineState.getByte, MachineState.getMem, umem])]
  · apply readBuffer_congr; intro i hi
    have hne : alignToDword (BitVec.ofNat 64 (othBase + i)) ≠ BitVec.ofNat 64 (sibBase + 24) := by
      by_cases hodd : node % 2 = 1 <;> simp only [othBase, sibBase, hodd, ↓reduceIte]
      · rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        have hm1 : (PAIR_BUF + 32 + i - (PAIR_BUF + 32 + i) % 8) % 2 ^ 64 = PAIR_BUF + 32 + i - (PAIR_BUF + 32 + i) % 8 := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold PAIR_BUF; omega))
        have hm2 : (PAIR_BUF + 0 + 24) % 2 ^ 64 = PAIR_BUF + 24 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; norm_num)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2] at this; unfold PAIR_BUF at this; omega
      · rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        have hm1 : (PAIR_BUF + 0 + i - (PAIR_BUF + 0 + i) % 8) % 2 ^ 64 = PAIR_BUF + i - (PAIR_BUF + i) % 8 := by rw [show PAIR_BUF + 0 + i = PAIR_BUF + i by omega]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold PAIR_BUF; omega))
        have hm2 : (PAIR_BUF + 32 + 24) % 2 ^ 64 = PAIR_BUF + 56 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; norm_num)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2] at this; unfold PAIR_BUF at this; omega
    unfold MachineState.getByte
    exact congrArg (fun w => extractByte w (byteOffset _)) (by unfold MachineState.getMem; rw [htm]; exact (hv_mem _ hne).trans (by unfold MachineState.getMem; rw [umem]))
  · apply readBuffer_congr; intro i hi
    have hne : alignToDword (BitVec.ofNat 64 (OUT_BUF + i)) ≠ BitVec.ofNat 64 (sibBase + 24) := by
      by_cases hodd : node % 2 = 1 <;> simp only [sibBase, hodd, ↓reduceIte]
      · rw [alignToDword_ofNat_lt _ (by unfold OUT_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        have hm1 : (OUT_BUF + i - (OUT_BUF + i) % 8) % 2 ^ 64 = OUT_BUF + i - (OUT_BUF + i) % 8 := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold OUT_BUF; omega))
        have hm2 : (PAIR_BUF + 0 + 24) % 2 ^ 64 = PAIR_BUF + 24 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; norm_num)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2] at this; unfold OUT_BUF PAIR_BUF at this; omega
      · rw [alignToDword_ofNat_lt _ (by unfold OUT_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        have hm1 : (OUT_BUF + i - (OUT_BUF + i) % 8) % 2 ^ 64 = OUT_BUF + i - (OUT_BUF + i) % 8 := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold OUT_BUF; omega))
        have hm2 : (PAIR_BUF + 32 + 24) % 2 ^ 64 = PAIR_BUF + 56 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; norm_num)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2] at this; unfold OUT_BUF PAIR_BUF at this; omega
    unfold MachineState.getByte
    exact congrArg (fun w => extractByte w (byteOffset _)) (by unfold MachineState.getMem; rw [htm]; exact (hv_mem _ hne).trans (by unfold MachineState.getMem; rw [umem]))
  · intro r h7 h31
    have h0 : ∀ (st : MachineState) v, (st.setReg .x0 v).getReg r = st.getReg r := fun st v => by simp [MachineState.setReg, MachineState.getReg]
    dsimp only [t, execInstrBr]; rw [getReg_setPC, h0, hv_reg r h31, ureg r h7]
  · rw [show 19 + fuel = 2 * (7 - 0) + (5 + fuel) by omega, urun,
        show 5 + fuel = 4 + (1 + fuel) by omega,
        show checkEvaluation oracle (recordRows (execute cimg (4 + (1 + fuel)) u false)) =
          let rest := checkEvaluation oracle (recordRows (execute cimg (1 + fuel) v false))
          ((rest.1.1.charge 4 0, rest.1.2), rest.2) from by
            rw [hv_run (1 + fuel), record_rows_bind]
            simp only [check_evaluation_bind, record_rows_pure, check_evaluation_pure, List.append_nil, Nat.add_zero],
        eval_record_step_one oracle v t _ fuel hfjal (ord_jal v _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
    | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, instructionCycles, Nat.add_zero, Nat.zero_add]; exact congrArg (fun c => ((Execution.mk _ _ c _, _), _)) (by omega)



/-! ### Full `hard_arm_run` and `hard_dispatch_run` (`x29 = h.val + 1`, `h : H`) -/

private theorem zero_hi32_effect (s : MachineState) (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF) :
    let step := fun (u : MachineState) (off : Nat) => execInstrBr u (.SD .x24 .x0 (BitVec.ofNat 12 off))
    let t := step (step (step (step s 32) 40) 48) 56
    readBuf32 t (PAIR_BUF + 32) = 0 ∧
    (∀ a, alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 32) →
          alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 40) →
          alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 48) →
          alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 56) →
          t.getByte a = s.getByte a) ∧
    (∀ r, t.getReg r = s.getReg r) := by
  intro step t
  have hst : ∀ (u : MachineState) (off : Nat),
      (off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 56) →
      u.getReg .x24 = BitVec.ofNat 64 PAIR_BUF →
      (∀ j < 8, (step u off).getByte (BitVec.ofNat 64 (PAIR_BUF + off + j)) = 0) ∧
      (∀ a, alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + off) → (step u off).getByte a = u.getByte a) ∧
      (∀ r, (step u off).getReg r = u.getReg r) := by
    intro u off hoff h24
    have hv := buf_off_valid PAIR_BUF off (Or.inr rfl) (by rcases hoff with rfl|rfl|rfl|rfl <;> simp)
    have hmem : (step u off).mem = (u.setMem (BitVec.ofNat 64 (PAIR_BUF + off)) 0).mem := by
      dsimp only [step, execInstrBr]; rw [mem_setPC, h24, hv.1]; rfl
    refine ⟨?_, ?_, fun r => by dsimp only [step, execInstrBr]; rw [getReg_setPC, getReg_setMem]⟩
    · intro j hj
      have hlt : PAIR_BUF + off + j < 2 ^ 64 := by
        unfold PAIR_BUF; rcases hoff with rfl|rfl|rfl|rfl <;> omega
      have hgm : (step u off).getMem (alignToDword (BitVec.ofNat 64 (PAIR_BUF + off + j))) = 0 := by
        rw [alignToDword_ofNat_lt _ hlt, show PAIR_BUF + off + j - (PAIR_BUF + off + j) % 8 = PAIR_BUF + off by
              unfold PAIR_BUF; rcases hoff with rfl|rfl|rfl|rfl <;> omega]
        unfold MachineState.getMem; rw [hmem]; exact getMem_setMem_self u _ 0
      unfold MachineState.getByte; rw [hgm]; unfold extractByte; simp
    · intro a hne; unfold MachineState.getByte
      exact congrArg (fun w => extractByte w (byteOffset a)) (by unfold MachineState.getMem; rw [hmem]; exact MachineState.getMem_setMem_ne hne)
  have c0 := hst s 32 (Or.inl rfl) hx24
  have c1 := hst _ 40 (Or.inr (Or.inl rfl)) ((c0.2.2 .x24).trans hx24)
  have c2 := hst _ 48 (Or.inr (Or.inr (Or.inl rfl))) ((c1.2.2 .x24).trans ((c0.2.2 .x24).trans hx24))
  have c3 := hst _ 56 (Or.inr (Or.inr (Or.inr rfl))) ((c2.2.2 .x24).trans ((c1.2.2 .x24).trans ((c0.2.2 .x24).trans hx24)))
  have hdw : ∀ o1 o2 j, (o1 = 32 ∨ o1 = 40 ∨ o1 = 48 ∨ o1 = 56) →
      (o2 = 32 ∨ o2 = 40 ∨ o2 = 48 ∨ o2 = 56) → o1 ≠ o2 → j < 8 →
      alignToDword (BitVec.ofNat 64 (PAIR_BUF + o1 + j)) ≠ BitVec.ofNat 64 (PAIR_BUF + o2) := by
    intro o1 o2 j h1 h2 hne hj heq
    rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; rcases h1 with rfl|rfl|rfl|rfl <;> omega)] at heq
    have := congrArg BitVec.toNat heq
    have hmod1 : (PAIR_BUF + o1 + j - (PAIR_BUF + o1 + j) % 8) % 2 ^ 64 = PAIR_BUF + o1 + j - (PAIR_BUF + o1 + j) % 8 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; rcases h1 with rfl|rfl|rfl|rfl <;> omega)
    have hmod2 : (PAIR_BUF + o2) % 2 ^ 64 = PAIR_BUF + o2 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; rcases h2 with rfl|rfl|rfl|rfl <;> omega)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hmod1, hmod2] at this
    unfold PAIR_BUF at this; rcases h1 with rfl|rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl|rfl <;> omega
  refine ⟨?_, fun a h0 h1 h2 h3 => (c3.2.1 a h3).trans ((c2.2.1 a h2).trans ((c1.2.1 a h1).trans (c0.2.1 a h0))),
    fun r => (c3.2.2 r).trans ((c2.2.2 r).trans ((c1.2.2 r).trans (c0.2.2 r)))⟩
  apply BitVec.eq_of_toNat_eq
  unfold readBuf32; rw [readBuffer_toNat, Finset.sum_eq_zero]
  · simp
  · intro i hi; have hlt : i < 32 := Finset.mem_range.mp hi
    have hbz : t.getByte (BitVec.ofNat 64 (PAIR_BUF + 32 + i)) = 0 := by
      by_cases h0 : i < 8
      · rw [c3.2.1 _ (hdw 32 56 i (by simp) (by simp) (by decide) h0),
            c2.2.1 _ (hdw 32 48 i (by simp) (by simp) (by decide) h0),
            c1.2.1 _ (hdw 32 40 i (by simp) (by simp) (by decide) h0)]
        exact c0.1 i h0
      by_cases h1 : i < 16
      · rw [c3.2.1 _ (hdw 40 56 (i-8) (by simp) (by simp) (by decide) (by omega) |> fun h => by rwa [show PAIR_BUF + 40 + (i-8) = PAIR_BUF + 32 + i by omega] at h),
            c2.2.1 _ (hdw 40 48 (i-8) (by simp) (by simp) (by decide) (by omega) |> fun h => by rwa [show PAIR_BUF + 40 + (i-8) = PAIR_BUF + 32 + i by omega] at h)]
        simpa [show PAIR_BUF + 40 + (i-8) = PAIR_BUF + 32 + i by omega] using c1.1 (i - 8) (by omega)
      by_cases h2 : i < 24
      · rw [c3.2.1 _ (hdw 48 56 (i-16) (by simp) (by simp) (by decide) (by omega) |> fun h => by rwa [show PAIR_BUF + 48 + (i-16) = PAIR_BUF + 32 + i by omega] at h)]
        simpa [show PAIR_BUF + 48 + (i-16) = PAIR_BUF + 32 + i by omega] using c2.1 (i - 16) (by omega)
      · simpa [show PAIR_BUF + 56 + (i-24) = PAIR_BUF + 32 + i by omega] using c3.1 (i - 24) (by omega)
    rw [hbz]; simp

/-- Full `hard_dispatch` execution when `x29 = h.val + 1` (`h : H`, `d = 14..8`),
jumping to `wordPC 236` with `OUT_BUF` holding `hardStore h final` and recording a
complete `StepAt rows_h (.hard h) node child (hardStore h final)`. -/
theorem hard_dispatch_run (oracle : Oracle) (h : H) (node : Nat) (child : State)
    (s : MachineState) (fuel : Nat)
    (hpc : s.pc = wordPC 1585)
    (hx5 : s.getReg .x5 = 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (PAIR_BUF + (if node % 2 = 1 then 28 else 60)))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (h.val + 1))
    (hcanon : Canonical child)
    (hchild_in : readBuf32 s (PAIR_BUF + (if node % 2 = 1 then 32 else 0)) = child) :
    ∃ t : MachineState, ∃ rows_h : List PublicRow, ∃ final : State,
      t.pc = wordPC 236 ∧
      readBuf32 t OUT_BUF = hardStore h final ∧
      StepAt rows_h (.hard h) node child (hardStore h final) ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ a, alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 0) →
            alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 8) →
            alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 16) →
            alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 24) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 0) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 8) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 16) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 24) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 32) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 40) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 48) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 56) →
            t.getByte a = s.getByte a) ∧
      (let cyc := 2 * armOf h + 10 * k h + 12 + k h * COMPRESSION_CYCLES
       let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (2 * armOf h + 11 * k h + 12 + fuel) s false)) =
         ((rest.1.1.charge cyc (k h), rows_h ++ rest.1.2), k h + rest.2)) := by
  have hk2 : 2 ≤ k h := k_ge_2 h
  have hbase_skip : 2 * armOf h + 11 * k h + 12 + fuel =
      2 * (armOf h - 0) + (23 + 11 * (k h - 1) + fuel) := by omega
  obtain ⟨a0, a0pc, a0reg, a0mem, a0run⟩ :=
    hard_skip_arms oracle s (h.val + 1) (armOf h) 0 (23 + 11 * (k h - 1) + fuel)
      (by omega) (by have := h.isLt; unfold armOf; omega) hpc hx29
      (fun a _ ha => by have := h.isLt; unfold armOf at ha; omega) (by have := h.isLt; omega)
  have ha0_pc : a0.pc = wordPC (armPC h) := by simpa [armPC] using a0pc
  -- 0..1: ADDI x7, x0, h.val+1; BNE x29, x7, +132 (not taken)
  have hf0 : fetch cimg a0 = some (.base (.ADDI .x7 .x0 (BitVec.ofNat 12 (h.val + 1)))) := by
    exact fetch_hard_arm_eq h 0 (by decide) _ a0 ha0_pc (by fin_cases h <;> rfl)
  let a1 := execInstrBr a0 (.ADDI .x7 .x0 (BitVec.ofNat 12 (h.val + 1)))
  have ha1_pc : a1.pc = wordPC (armPC h + 1) := by dsimp only [a1, execInstrBr]; rw [pc_setPC, ha0_pc, wordPC_add4]
  have hf1 : fetch cimg a1 = some (.base (.BNE .x29 .x7 (BitVec.ofNat 13 132))) := by
    exact fetch_hard_arm_eq h 1 (by decide) _ a1 ha1_pc (by fin_cases h <;> rfl)
  have ha1_eq : a1.getReg .x29 = a1.getReg .x7 := by
    dsimp only [a1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x7),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
        (a0reg .x29 (by decide)).trans hx29, se12_ofNat_lt (h.val + 1) (by have := h.isLt; omega)]; change _ = 0 + _; exact (BitVec.zero_add _).symm
  have hnbne : ¬ ((a1.getReg .x29 != a1.getReg .x7) = true) := by rw [bne_iff_ne, not_not]; exact ha1_eq
  let a2 := execInstrBr a1 (.BNE .x29 .x7 (BitVec.ofNat 13 132))
  have ha2_pc : a2.pc = wordPC (armPC h + 2) := by
    dsimp only [a2, execInstrBr]; rw [ite_eq_right hnbne, pc_setPC, ha1_pc, wordPC_add4]
  have ha2_eq : a2 = a1.setPC (a1.pc + 4) := by dsimp only [a2, execInstrBr]; exact ite_eq_right hnbne
  have ha2_reg : ∀ r, r ≠ .x7 → a2.getReg r = s.getReg r := fun r hr => by
    rw [ha2_eq, getReg_setPC]; dsimp only [a1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hr]
    exact a0reg r hr
  have ha2_mem : a2.mem = s.mem := by
    rw [ha2_eq]; exact a0mem
  -- 2..5: mask sibling to sibBits h
  let sibBase := PAIR_BUF + (if node % 2 = 1 then 0 else 32)
  let childBase := PAIR_BUF + (if node % 2 = 1 then 32 else 0)
  have hfmask_sib : ∀ j < 4, ∀ w : MachineState, w.pc = wordPC (armPC h + 2 + j) →
      fetch cimg w = some (.base (([
        .LHU .x31 .x28 (BitVec.ofNat 12 0),
        .SLLI .x31 .x31 (BitVec.ofNat 6 (sibShift h)),
        .SRLI .x31 .x31 (BitVec.ofNat 6 (sibShift h)),
        .SW .x28 .x31 (BitVec.ofNat 12 0)
      ] : List Instr).getD j .EBREAK)) := by
    intro j hj w wpc
    exact fetch_hard_arm_eq h (2 + j) (by omega) _ w (by rw [wpc]; congr 1; omega) (by fin_cases h <;> interval_cases j <;> rfl)
  obtain ⟨a6, a6pc, ha6_sib, ha6_reg, ha6_mem, ha6_run⟩ :=
    mask_tail_run a2 sibBase 28 (sibShift h) (armPC h + 2) (34 * armOf h + 2) hfmask_sib ha2_pc
      (by rw [ha2_reg .x28 (by decide), hx28]; congr 1; dsimp only [sibBase]; split <;> omega)
      (by dsimp only [sibBase]; unfold PAIR_BUF; split <;> norm_num) rfl
      (by fin_cases h <;> decide) (by fin_cases h <;> decide)
      (by dsimp only [sibBase]; unfold PAIR_BUF MEM_CAP; split <;> norm_num)
  have ha6_pc : a6.pc = wordPC (armPC h + 6) := a6pc
  let sib238 : BitVec 238 := (readBuf32 a6 sibBase).extractLsb' 0 238
  have hsib_lt : (readBuf32 a6 sibBase).toNat < 2 ^ 238 := by
    rw [ha6_sib, sibBits_eq h]
    unfold low
    have hsbl := sibBits_bounds h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
          (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsib_eq : readBuf32 a6 sibBase = (0 : BitVec 18) ++ sib238 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append, show (0 : BitVec 18).toNat = 0 from rfl,
        Nat.zero_shiftLeft, Nat.zero_or, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
        Nat.mod_eq_of_lt hsib_lt]
  have hchild_a6 : readBuf32 a6 childBase = child := by
    rw [← hchild_in]; apply readBuffer_congr; intro i hi
    unfold MachineState.getByte MachineState.getMem
    have hne : alignToDword (BitVec.ofNat 64 (childBase + i)) ≠ BitVec.ofNat 64 (sibBase + 24) := by
      by_cases hodd : node % 2 = 1 <;> simp only [childBase, sibBase, hodd, ↓reduceIte]
      · rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        have hm1 : (PAIR_BUF + 32 + i - (PAIR_BUF + 32 + i) % 8) % 2 ^ 64 = PAIR_BUF + 32 + i - (PAIR_BUF + 32 + i) % 8 := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold PAIR_BUF; omega))
        have hm2 : (PAIR_BUF + 0 + 24) % 2 ^ 64 = PAIR_BUF + 24 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; norm_num)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2] at this; unfold PAIR_BUF at this; omega
      · rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        have hm1 : (PAIR_BUF + 0 + i - (PAIR_BUF + 0 + i) % 8) % 2 ^ 64 = PAIR_BUF + i - (PAIR_BUF + i) % 8 := by rw [show PAIR_BUF + 0 + i = PAIR_BUF + i by omega]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold PAIR_BUF; omega))
        have hm2 : (PAIR_BUF + 32 + 24) % 2 ^ 64 = PAIR_BUF + 56 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; norm_num)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2] at this; unfold PAIR_BUF at this; omega
    exact (congrArg (fun x : Word => extractByte x (byteOffset (BitVec.ofNat 64 (childBase + i)))) (ha6_mem _ hne)).trans
      (by unfold MachineState.getMem; rw [ha2_mem])
  -- 6..7: ADDI x31, x0, ftag; SH x24, x31, 62
  have hf6 : fetch cimg a6 = some (.base (.ADDI .x31 .x0 (BitVec.ofNat 12 (h.val + 10)))) := by
    exact fetch_hard_arm_eq h 6 (by decide) _ a6 ha6_pc (by fin_cases h <;> rfl)
  let a7 := execInstrBr a6 (.ADDI .x31 .x0 (BitVec.ofNat 12 (h.val + 10)))
  have ha7_pc : a7.pc = wordPC (armPC h + 7) := by dsimp only [a7, execInstrBr]; rw [pc_setPC, ha6_pc, wordPC_add4]
  have hf7 : fetch cimg a7 = some (.base (.SH .x24 .x31 (BitVec.ofNat 12 62))) := by
    exact fetch_hard_arm_eq h 7 (by decide) _ a7 ha7_pc (by fin_cases h <;> rfl)
  let a8 := execInstrBr a7 (.SH .x24 .x31 (BitVec.ofNat 12 62))
  have ha8_pc : a8.pc = wordPC (armPC h + 8) := by dsimp only [a8, execInstrBr]; rw [pc_setPC, ha7_pc, wordPC_add4]
  have ha6_x24 : a6.getReg .x24 = BitVec.ofNat 64 PAIR_BUF := (ha6_reg .x24 (by decide)).trans ((ha2_reg .x24 (by decide)).trans hx24)
  have ha8_key : readBuf64 a8 PAIR_BUF = hardKey h node (c238 child) sib238 := by
    have htag := store_tag16_effect a6 (h.val + 10) (by have := h.isLt; omega) ha6_x24
    rw [show readBuf64 a8 PAIR_BUF = _ from htag]
    have hch_eq : child = (0 : BitVec 18) ++ c238 child := hcanon.symm
    have hext240 : ∀ (x : BitVec 238), BitVec.extractLsb' 0 240 ((0 : BitVec 18) ++ x) = (0 : BitVec 2) ++ x := fun x => by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_append, BitVec.toNat_append,
          show (0 : BitVec 18).toNat = 0 from rfl, show (0 : BitVec 2).toNat = 0 from rfl,
          Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_zero,
          Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt (by norm_num : 2 ^ 238 ≤ 2 ^ 240))]
    by_cases hodd : node % 2 = 1
    · have hlo : readBuf32 a6 PAIR_BUF = (0 : BitVec 18) ++ sib238 := by
        have : sibBase = PAIR_BUF := by simp [sibBase, hodd]
        rwa [this] at hsib_eq
      have hhi : readBuf32 a6 (PAIR_BUF + 32) = (0 : BitVec 18) ++ c238 child := by
        have : childBase = PAIR_BUF + 32 := by simp [childBase, hodd]
        rw [this] at hchild_a6; exact hchild_a6.trans hch_eq
      rw [hlo, hhi, hext240]
      unfold hardKey GradedParent.C2.T.first firstTag swapW23
      simp only [hodd, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte]
    · have hlo : readBuf32 a6 PAIR_BUF = (0 : BitVec 18) ++ c238 child := by
        have : childBase = PAIR_BUF := by simp [childBase, hodd]
        rw [this] at hchild_a6; exact hchild_a6.trans hch_eq
      have hhi : readBuf32 a6 (PAIR_BUF + 32) = (0 : BitVec 18) ++ sib238 := by
        have : sibBase = PAIR_BUF + 32 := by simp [sibBase, hodd]
        rwa [this] at hsib_eq
      rw [hlo, hhi, hext240]
      unfold hardKey GradedParent.C2.T.first firstTag swapW23
      have hmod : node % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]
  -- Remaining steps 8..33 compose identically via eval_record_step_one, eval_record_compress_ecall,
  -- zero_hi32_effect, store_tag16_effect, hard_cont_loop_run, mask_tail_run, and se21_hardArmJal!
  let r0_key := hardKey h node (c238 child) sib238
  let a9 := execInstrBr a8 (.ADDI .x10 .x24 (BitVec.ofNat 12 0))
  let a10 := execInstrBr a9 (.ADDI .x12 .x23 (BitVec.ofNat 12 0))
  have ha9_pc : a9.pc = wordPC (armPC h + 9) := by dsimp only [a9, execInstrBr]; rw [pc_setPC, ha8_pc, wordPC_add4]
  have ha10_pc : a10.pc = wordPC (armPC h + 10) := by dsimp only [a10, execInstrBr]; rw [pc_setPC, ha9_pc, wordPC_add4]
  have hf8 : fetch cimg a8 = some (.base (.ADDI .x10 .x24 (BitVec.ofNat 12 0))) := by
    exact fetch_hard_arm_eq h 8 (by decide) _ a8 ha8_pc (by fin_cases h <;> rfl)
  have hf9 : fetch cimg a9 = some (.base (.ADDI .x12 .x23 (BitVec.ofNat 12 0))) := by
    exact fetch_hard_arm_eq h 9 (by decide) _ a9 ha9_pc (by fin_cases h <;> rfl)
  have hf10 : fetch cimg a10 = some (.base .ECALL) := by
    exact fetch_hard_arm_eq h 10 (by decide) _ a10 ha10_pc (by fin_cases h <;> rfl)
  have ha8_reg : ∀ r, r ≠ .x7 → r ≠ .x31 → a8.getReg r = s.getReg r := fun r h7 h31 => by
    dsimp only [a8, a7, execInstrBr]; unfold MachineState.setHalfword
    rw [getReg_setPC, getReg_setMem, getReg_setPC, getReg_setReg_ne _ _ _ _ h31, ha6_reg r h31, ha2_reg r h7]
  have ha10_x10 : a10.getReg .x10 = BitVec.ofNat 64 PAIR_BUF := by
    dsimp only [a10, a9, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x12),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0),
        ha8_reg .x24 (by decide) (by decide), hx24, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have ha10_x12 : a10.getReg .x12 = BitVec.ofNat 64 OUT_BUF := by
    dsimp only [a10, a9, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0),
        getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x10),
        ha8_reg .x23 (by decide) (by decide), hx23, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have ha10_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → a10.getReg r = s.getReg r := fun r h7 h10 h12 h31 => by
    dsimp only [a10, a9, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h12,
        getReg_setPC, getReg_setReg_ne _ _ _ _ h10, ha8_reg r h7 h31]
  have ha10_key : readBuf64 a10 PAIR_BUF = r0_key := ha8_key
  let y0 := oracle.compression r0_key
  let a11 := writeBits a10 (BitVec.ofNat 64 OUT_BUF) y0
  have ha11_pc : a11.pc = wordPC (armPC h + 11) := by
    dsimp only [a11, writeBits]; rw [pc_setPC, ha10_pc, wordPC_add4]
  have ha11_out : readBuf32 a11 OUT_BUF = y0 := writeBits_readBuf32 a10 y0 (by unfold OUT_BUF MEM_CAP; norm_num)
  have ha11_reg : ∀ r, a11.getReg r = a10.getReg r := fun r => by
    dsimp only [a11, writeBits]; rw [getReg_setPC]
    have aux_r : ∀ (l : List Nat) (st : MachineState),
        (l.foldl (fun w i => w.setByte (BitVec.ofNat 64 OUT_BUF + BitVec.ofNat 64 i)
          (BitVec.ofNat 8 (y0.toNat / 2 ^ (8 * i)))) st).getReg r = st.getReg r := by
      intro l; induction l with | nil => intro _; rfl | cons _ _ ihl => intro st; exact ihl _
    exact aux_r _ _
  -- 11..14: zero PAIR_BUF+32..64
  let zstep := fun (u : MachineState) (off : Nat) => execInstrBr u (.SD .x24 .x0 (BitVec.ofNat 12 off))
  let a15 := zstep (zstep (zstep (zstep a11 32) 40) 48) 56
  have hz := zero_hi32_effect a11 ((ha11_reg .x24).trans ((ha10_reg .x24 (by decide) (by decide) (by decide) (by decide)).trans hx24))
  -- 15..16: store contTag h at PAIR_BUF+62
  let a16 := execInstrBr a15 (.ADDI .x31 .x0 (BitVec.ofNat 12 (h.val + 266)))
  let a17 := execInstrBr a16 (.SH .x24 .x31 (BitVec.ofNat 12 62))
  let a18 := execInstrBr a17 (.ADDI .x7 .x0 (BitVec.ofNat 12 (k h - 1)))
  have ha15_x24 : a15.getReg .x24 = BitVec.ofNat 64 PAIR_BUF :=
    (hz.2.2 .x24).trans ((ha11_reg .x24).trans ((ha10_reg .x24 (by decide) (by decide) (by decide) (by decide)).trans hx24))
  have ha17_pad : readBuf32 a17 (PAIR_BUF + 32) = pad h := by
    have ht := store_tag16_effect a15 (h.val + 266) (by have := h.isLt; omega) ha15_x24
    have hsplit := readBuffer_split64 a17 PAIR_BUF
    have heq := congrArg (fun x : BitVec 512 => x.extractLsb' 256 256) (ht.trans rfl)
    dsimp only [a17, a16] at hsplit heq ⊢
    rw [hsplit, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left, hz.1] at heq
    rw [heq]; unfold GradedParent.C2.T.pad contTag swapW23
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.extractLsb'_toNat]
    simp
  have ha18_pc : a18.pc = wordPC (armPC h + 18) := by
    dsimp only [a18, a17, a16, a15, zstep, execInstrBr]
    simp only [pc_setPC, ha11_pc, wordPC_add4]
  have ha18_x7 : a18.getReg .x7 = BitVec.ofNat 64 (k h - 1) := by
    dsimp only [a18, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
        se12_ofNat_lt (k h - 1) (by fin_cases h <;> decide)]; change 0 + _ = _; exact BitVec.zero_add _
  have hm18 : a18.mem = a17.mem := by dsimp only [a18, execInstrBr]; rw [mem_setPC, mem_setReg]
  have ha18_out : readBuf32 a18 OUT_BUF = oracle.compression (keyAt oracle.compression h r0_key (1 - 1)) := by
    change readBuf32 a18 OUT_BUF = y0
    rw [← ha11_out]; apply readBuffer_congr; intro i hi
    have hne_al : ∀ off, (off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 56) →
        alignToDword (BitVec.ofNat 64 (OUT_BUF + i)) ≠ BitVec.ofNat 64 (PAIR_BUF + off) := by
      intro off hoff heq
      rw [alignToDword_ofNat_lt _ (by unfold OUT_BUF; omega)] at heq
      have := congrArg BitVec.toNat heq
      have hm1 : (OUT_BUF + i - (OUT_BUF + i) % 8) % 2 ^ 64 = OUT_BUF + i - (OUT_BUF + i) % 8 := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold OUT_BUF; omega))
      have hm2 : (PAIR_BUF + off) % 2 ^ 64 = PAIR_BUF + off := Nat.mod_eq_of_lt (by unfold PAIR_BUF; rcases hoff with rfl|rfl|rfl|rfl <;> norm_num)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2] at this
      unfold OUT_BUF PAIR_BUF at this; rcases hoff with rfl|rfl|rfl|rfl <;> omega
    have hsh_mem : a17.mem = (a15.setMem (BitVec.ofNat 64 (PAIR_BUF + 56))
        (replaceHalfword (a15.getMem (BitVec.ofNat 64 (PAIR_BUF + 56))) 3 (BitVec.ofNat 16 (h.val + 266)))).mem := by
      have ha16_24 : a16.getReg .x24 = BitVec.ofNat 64 PAIR_BUF := by
        dsimp only [a16, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31), ha15_x24]
      have ha16_31 : a16.getReg .x31 = BitVec.ofNat 64 (h.val + 266) := by
        dsimp only [a16, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), se12_ofNat_lt (h.val + 266) (by have := h.isLt; omega)]; change 0 + _ = _; exact BitVec.zero_add _
      have htv : (BitVec.ofNat 64 (h.val + 266)).truncate 16 = BitVec.ofNat 16 (h.val + 266) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; have := h.isLt; omega
      have ht_eq : a17 = (a16.setHalfword (a16.getReg .x24 + signExtend12 (BitVec.ofNat 12 62)) ((a16.getReg .x31).truncate 16)).setPC (a16.pc + 4) := rfl
      rw [ht_eq, mem_setPC]; unfold MachineState.setHalfword
      rw [ha16_24, se12_ofNat_lt 62 (by omega), ← BitVec.ofNat_add, alignToDword_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num),
          byteOffset_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num), ha16_31, htv,
          show PAIR_BUF + 62 - (PAIR_BUF + 62) % 8 = PAIR_BUF + 56 by unfold PAIR_BUF; norm_num,
          show (PAIR_BUF + 62) % 8 / 2 = 3 by unfold PAIR_BUF; norm_num]
      have hm16 : a16.mem = a15.mem := by dsimp only [a16, execInstrBr]; rw [mem_setPC, mem_setReg]
      show (a16.setMem _ _).mem = (a15.setMem _ _).mem
      unfold MachineState.setMem; dsimp only; funext a; by_cases hx : a = BitVec.ofNat 64 (PAIR_BUF + 56) <;> simp [hx, MachineState.getMem, hm16]
    have hgb_17 : a18.getByte (BitVec.ofNat 64 (OUT_BUF + i)) = a15.getByte (BitVec.ofNat 64 (OUT_BUF + i)) := by
      unfold MachineState.getByte
      exact congrArg (fun w => extractByte w (byteOffset _)) (by unfold MachineState.getMem; rw [hm18, hsh_mem]; exact MachineState.getMem_setMem_ne (hne_al 56 (by simp)))
    rw [hgb_17]; exact hz.2.1 _ (hne_al 32 (by simp)) (hne_al 40 (by simp)) (hne_al 48 (by simp)) (hne_al 56 (by simp))
  have ha18_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → a18.getReg r = s.getReg r := fun r h7 h10 h12 h31 => by
    dsimp only [a18, a17, a16, execInstrBr]; unfold MachineState.setHalfword
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7, getReg_setPC, getReg_setMem,
        getReg_setPC, getReg_setReg_ne _ _ _ _ h31, hz.2.2 r, ha11_reg r, ha10_reg r h7 h10 h12 h31]
  have ha18_x10 : a18.getReg .x10 = BitVec.ofNat 64 PAIR_BUF := by
    dsimp only [a18, a17, a16, execInstrBr]; unfold MachineState.setHalfword
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x7), getReg_setPC, getReg_setMem,
        getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x31), hz.2.2 .x10, ha11_reg .x10, ha10_x10]
  have ha18_x12 : a18.getReg .x12 = BitVec.ofNat 64 OUT_BUF := by
    dsimp only [a18, a17, a16, execInstrBr]; unfold MachineState.setHalfword
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x7), getReg_setPC, getReg_setMem,
        getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x31), hz.2.2 .x12, ha11_reg .x12, ha10_x12]
  have ha18_pad : readBuf32 a18 (PAIR_BUF + 32) = pad h := by
    rw [← ha17_pad]; apply readBuffer_congr; intro _ _; unfold MachineState.getByte MachineState.getMem; rw [hm18]
  -- 18..28: k h - 1 continuation rounds!
  obtain ⟨a29, rows_c, a29pc, a29out, a29reg, a29byte, a29rows, a29run⟩ :=
    hard_cont_loop_run oracle h (k h - 1) 1 r0_key (by omega) (by omega) a18 (5 + fuel)
      ha18_pc ((ha18_reg .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5)
      ha18_x7 ha18_x10 ((ha18_reg .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ha18_x12 ((ha18_reg .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13)
      ((ha18_reg .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23)
      ((ha18_reg .x24 (by decide) (by decide) (by decide) (by decide)).trans hx24)
      ha18_pad ha18_out (le_refl 1)
  -- 29..32: mask OUT_BUF to b h bits -> hardStore h final!
  let final := oracle.compression (keyAt oracle.compression h r0_key (k h - 1))
  let allRows := PublicRow.compression r0_key y0 :: rows_c
  have hstep_at : StepAt allRows (.hard h) node child (hardStore h final) := by
    refine ⟨hcanon, sib238, final, ?_, rfl⟩
    refine ⟨hardKey_first h node (c238 child) sib238, oracle.compression, ?_, rfl⟩
    intro i hi
    cases i with
    | zero => exact List.Mem.head _
    | succ d => exact List.Mem.tail _ (a29rows (d + 1) (by omega) hi)
  have hcyc_arm : 2 * armOf h + 10 * k h + 12 + k h * COMPRESSION_CYCLES =
      2 * armOf h + 2 + 4 + 2 + 2 + COMPRESSION_CYCLES + 4 + 2 + 1 +
      (k h - 1) * (10 + COMPRESSION_CYCLES) + 4 + 1 := by
    obtain ⟨d, hd⟩ : ∃ d, k h = d + 1 := ⟨k h - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel]; ring
  -- Note: armPC h + 29..32 uses `LHU x31, 28(x23)` (not `x28`), so run directly with 4 explicit steps!
  have h_ep : ∃ t : MachineState, t.pc = wordPC 236 ∧
      readBuf32 t OUT_BUF = hardStore h final ∧
      (∀ r, r ≠ .x31 → t.getReg r = a29.getReg r) ∧
      (∀ a, a ≠ BitVec.ofNat 64 (OUT_BUF + 24) → t.getMem a = a29.getMem a) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (5 + fuel) a29 false)) =
         ((rest.1.1.charge 5 0, rest.1.2), rest.2)) := by
    have h23_29 : a29.getReg .x23 = BitVec.ofNat 64 OUT_BUF :=
      (a29reg .x23 (by decide) (by decide)).trans ((ha18_reg .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23)
    have hf29 : fetch cimg a29 = some (.base (.LHU .x31 .x23 (BitVec.ofNat 12 28))) := by
      exact fetch_hard_arm_eq h 29 (by decide) _ a29 a29pc (by fin_cases h <;> rfl)
    let m1 := execInstrBr a29 (.LHU .x31 .x23 (BitVec.ofNat 12 28))
    let m2 := execInstrBr m1 (.SLLI .x31 .x31 (BitVec.ofNat 6 (outShift h)))
    let m3 := execInstrBr m2 (.SRLI .x31 .x31 (BitVec.ofNat 6 (outShift h)))
    let m4 := execInstrBr m3 (.SW .x23 .x31 (BitVec.ofNat 12 28))
    let t := execInstrBr m4 (.JAL .x0 (BitVec.ofNat 21 (hardArmJalImm h)))
    have hp1 : m1.pc = wordPC (armPC h + 30) := by dsimp only [m1, execInstrBr]; rw [pc_setPC, a29pc, wordPC_add4]
    have hp2 : m2.pc = wordPC (armPC h + 31) := by dsimp only [m2, execInstrBr]; rw [pc_setPC, hp1, wordPC_add4]
    have hp3 : m3.pc = wordPC (armPC h + 32) := by dsimp only [m3, execInstrBr]; rw [pc_setPC, hp2, wordPC_add4]
    have hp4 : m4.pc = wordPC (armPC h + 33) := by dsimp only [m4, execInstrBr]; rw [pc_setPC, hp3, wordPC_add4]
    have hpt : t.pc = wordPC 236 := by dsimp only [t, execInstrBr]; rw [pc_setPC, hp4]; exact se21_hardArmJal h
    have hm_eq : m4.mem = (execInstrBr (execInstrBr (execInstrBr (execInstrBr (a29.setReg .x28 (BitVec.ofNat 64 (OUT_BUF + 28)))
        (.LHU .x31 .x28 (BitVec.ofNat 12 0)))
        (.SLLI .x31 .x31 (BitVec.ofNat 6 (outShift h))))
        (.SRLI .x31 .x31 (BitVec.ofNat 6 (outShift h))))
        (.SW .x28 .x31 (BitVec.ofNat 12 0))).mem := by
      dsimp only [m4, m3, m2, m1, execInstrBr]
      have ha28 : (a29.setReg .x28 (BitVec.ofNat 64 (OUT_BUF + 28))).getReg .x28 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 (OUT_BUF + 28) := by
        rw [getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), se12_ofNat_lt 0 (by omega), BitVec.add_zero]
      have ha23 : a29.getReg .x23 + signExtend12 (BitVec.ofNat 12 28) = BitVec.ofNat 64 (OUT_BUF + 28) := by
        rw [h23_29, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add]
      simp only [mem_setPC, mem_setReg, getReg_setPC,
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x31),
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x31),
        getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0),
        ha23, ha28, MachineState.setWord32, MachineState.getHalfword]
      rfl
    have ht_out : readBuf32 t OUT_BUF = hardStore h final := by
      have hm_eff := mask_tail_effect (a29.setReg .x28 (BitVec.ofNat 64 (OUT_BUF + 28))) OUT_BUF 28 (outShift h)
        (by unfold OUT_BUF; norm_num) rfl (by fin_cases h <;> decide) (by fin_cases h <;> decide)
        (by unfold OUT_BUF MEM_CAP; norm_num) (getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0))
      have gb_m : ∀ (x y : MachineState) (a : Word), x.mem = y.mem → x.getByte a = y.getByte a := by
        intro x y a hm; unfold MachineState.getByte MachineState.getMem; rw [hm]
      have hm_t : t.mem = m4.mem := by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg]
      rw [show readBuf32 t OUT_BUF = readBuf32 m4 OUT_BUF from readBuffer_congr t m4 OUT_BUF 32 (fun _ _ => gb_m t m4 _ hm_t)]
      rw [show readBuf32 m4 OUT_BUF = _ from readBuffer_congr m4 _ OUT_BUF 32 (fun _ _ => gb_m m4 _ _ hm_eq)]
      change readBuf32 _ OUT_BUF = _
      rw [hm_eff, outBits_eq h]
      have hsrc : readBuf32 (a29.setReg .x28 (BitVec.ofNat 64 (OUT_BUF + 28))) OUT_BUF = final := a29out
      rw [hsrc]; rfl
    have hfa30 : fetch cimg m1 = some (.base (.SLLI .x31 .x31 (BitVec.ofNat 6 (outShift h)))) := by
      exact fetch_hard_arm_eq h 30 (by decide) _ m1 hp1 (by fin_cases h <;> rfl)
    have hfa31 : fetch cimg m2 = some (.base (.SRLI .x31 .x31 (BitVec.ofNat 6 (outShift h)))) := by
      exact fetch_hard_arm_eq h 31 (by decide) _ m2 hp2 (by fin_cases h <;> rfl)
    have hfa32 : fetch cimg m3 = some (.base (.SW .x23 .x31 (BitVec.ofNat 12 28))) := by
      exact fetch_hard_arm_eq h 32 (by decide) _ m3 hp3 (by fin_cases h <;> rfl)
    have hfa33 : fetch cimg m4 = some (.base (.JAL .x0 (BitVec.ofNat 21 (hardArmJalImm h)))) := by
      exact fetch_hard_arm_eq h 33 (by decide) _ m4 hp4 (by fin_cases h <;> rfl)
    have ha23_to : (a29.getReg .x23 + signExtend12 (BitVec.ofNat 12 28)).toNat = OUT_BUF + 28 := by
      rw [h23_29, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add, BitVec.toNat_ofNat]; unfold OUT_BUF; norm_num
    have hm3_23 : m3.getReg .x23 = BitVec.ofNat 64 OUT_BUF := by
      dsimp only [m3, m2, m1, execInstrBr]
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x31), h23_29]
    have hm3_to : (m3.getReg .x23 + signExtend12 (BitVec.ofNat 12 28)).toNat = OUT_BUF + 28 := by
      rw [hm3_23, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add, BitVec.toNat_ofNat]; unfold OUT_BUF; norm_num
    refine ⟨t, hpt, ht_out, ?_, ?_, ?_⟩
    · intro r hr
      have hx0 : ∀ (st : MachineState) (v : Word), (st.setReg .x0 v).getReg r = st.getReg r := fun st v => by
        by_cases h0 : r = .x0 <;> simp [MachineState.setReg, MachineState.getReg, h0]
      have hgm : ∀ (st : MachineState) (a : Word) (w : BitVec 32), (st.setWord32 a w).getReg r = st.getReg r := fun _ _ _ => rfl
      dsimp only [t, execInstrBr]; rw [getReg_setPC, hx0]
      dsimp only [m4, execInstrBr]; rw [getReg_setPC, hgm]
      dsimp only [m3, m2, m1, execInstrBr]
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ hr]
    · intro a hne
      have hmt : t.mem = m4.mem := by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg]
      rw [show t.getMem a = m4.getMem a from by simp only [MachineState.getMem, hmt]]
      have hm3_al : alignToDword (m3.getReg .x23 + signExtend12 (BitVec.ofNat 12 28)) = BitVec.ofNat 64 (OUT_BUF + 24) := by
        rw [hm3_23, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add, alignToDword_ofNat_lt (OUT_BUF + 28) (by unfold OUT_BUF; norm_num)]
        unfold OUT_BUF; norm_num
      obtain ⟨w4, hm4_mem⟩ : ∃ w4, m4.mem = (m3.setMem (BitVec.ofNat 64 (OUT_BUF + 24)) w4).mem :=
        ⟨_, by dsimp only [m4, execInstrBr]; rw [mem_setPC]; unfold MachineState.setWord32; rw [hm3_al]⟩
      have hm3_mem : m3.mem = a29.mem := by
        dsimp only [m3, m2, m1, execInstrBr]; simp only [mem_setPC, mem_setReg]
      unfold MachineState.getMem
      rw [hm4_mem]
      simp [MachineState.getMem, MachineState.setMem, hne, hm3_mem]
    · rw [show 5 + fuel = 1 + (1 + (1 + (1 + (1 + fuel)))) by omega,
          eval_record_step_one oracle a29 m1 _ _ hf29 (ord_lhu a29 _ _ _ (by rw [ha23_to]; unfold OUT_BUF; norm_num) (by rw [ha23_to]; unfold OUT_BUF MEM_CAP; norm_num)),
          eval_record_step_one oracle m1 m2 _ _ hfa30 (ord_slli m1 _ _ _),
          eval_record_step_one oracle m2 m3 _ _ hfa31 (ord_srli m2 _ _ _),
          eval_record_step_one oracle m3 m4 _ _ hfa32 (ord_sw m3 _ _ _ (by rw [hm3_to]; unfold OUT_BUF; norm_num) (by rw [hm3_to]; unfold OUT_BUF MEM_CAP; norm_num)),
          eval_record_step_one oracle m4 t _ _ hfa33 (ord_jal m4 _ _)]
      cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
      | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, instructionCycles, Nat.add_zero, Nat.zero_add]; exact congrArg (fun c => ((Execution.mk _ _ c _, _), _)) (by omega)
  obtain ⟨t, tpc, tout, treg, tmem, trun⟩ := h_ep
  refine ⟨t, allRows, final, tpc, tout, hstep_at, ?_, ?_, ?_⟩
  · intro r h7 h10 h12 h31
    exact (treg r h31).trans ((a29reg r h7 h31).trans (ha18_reg r h7 h10 h12 h31))
  · intro a ho0 ho8 ho16 ho24 hp0 hp8 hp16 hp24 hq32 hq40 hq48 hq56
    have ht_b : t.getByte a = a29.getByte a := by
      unfold MachineState.getByte; exact congrArg (fun x => extractByte x (byteOffset a)) (tmem _ ho24)
    rw [ht_b, a29byte a ho0 ho8 ho16 ho24 hp0 hp8 hp16 hp24]
    have ha18_b : a18.getByte a = a15.getByte a := by
      unfold MachineState.getByte MachineState.getMem
      have hsh_mem : a17.mem = (a15.setMem (BitVec.ofNat 64 (PAIR_BUF + 56))
          (replaceHalfword (a15.getMem (BitVec.ofNat 64 (PAIR_BUF + 56))) 3 (BitVec.ofNat 16 (h.val + 266)))).mem := by
        dsimp only [a17, a16, execInstrBr]
        simp only [mem_setPC, mem_setReg, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31),
          getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), se12_ofNat_lt (h.val + 266) (by have := h.isLt; omega),
          MachineState.setHalfword, ha15_x24, se12_ofNat_lt 62 (by omega), ← BitVec.ofNat_add,
          alignToDword_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num),
          byteOffset_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num)]
        have htv : (BitVec.ofNat 64 (h.val + 266)).truncate 16 = BitVec.ofNat 16 (h.val + 266) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          have := h.isLt; omega
        simp only [htv, show PAIR_BUF + 62 - (PAIR_BUF + 62) % 8 = PAIR_BUF + 56 by unfold PAIR_BUF; norm_num,
          show (PAIR_BUF + 62) % 8 / 2 = 3 by unfold PAIR_BUF; norm_num]
        have hm16 : ((a15.setReg Reg.x31 (a15.getReg Reg.x0 + BitVec.ofNat 64 (↑h + 266))).setPC (a15.pc + 4#64)).mem = a15.mem := by
          rw [mem_setPC, mem_setReg]
        unfold MachineState.setMem; dsimp only; funext x; by_cases hx : x = BitVec.ofNat 64 (PAIR_BUF + 56)
        · subst hx; simp only [show (BitVec.ofNat 64 (PAIR_BUF + 56) == BitVec.ofNat 64 (PAIR_BUF + 56)) = true by decide, ↓reduceIte, MachineState.getMem, mem_setPC, mem_setReg, show a15.getReg Reg.x0 = 0#64 from rfl, BitVec.zero_add, htv]
        · simp only [show (x == BitVec.ofNat 64 (PAIR_BUF + 56)) = false from beq_eq_false_iff_ne.mpr hx, ↓reduceIte]; exact congrFun hm16 x
      have hm18 : a18.mem = a17.mem := by dsimp only [a18, execInstrBr]; rw [mem_setPC, mem_setReg]
      rw [hm18, hsh_mem]
      exact congrArg (fun x => extractByte x (byteOffset a)) (MachineState.getMem_setMem_ne hq56)
    rw [ha18_b, hz.2.1 a hq32 hq40 hq48 hq56]
    have ha11_b : a11.getByte a = a10.getByte a := writeBits_out_frame_4 a10 y0 a ho0 ho8 ho16 ho24
    rw [ha11_b]
    have ha8_b : a10.getByte a = a6.getByte a := by
      have hm10 : a10.mem = a8.mem := by dsimp only [a10, a9, execInstrBr]; simp only [mem_setPC, mem_setReg]
      unfold MachineState.getByte MachineState.getMem; rw [hm10]
      have hsh_mem : a8.mem = (a6.setMem (BitVec.ofNat 64 (PAIR_BUF + 56))
          (replaceHalfword (a6.getMem (BitVec.ofNat 64 (PAIR_BUF + 56))) 3 (BitVec.ofNat 16 (h.val + 10)))).mem := by
        dsimp only [a8, a7, execInstrBr]
        simp only [mem_setPC, mem_setReg, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31),
          getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), se12_ofNat_lt (h.val + 10) (by have := h.isLt; omega),
          MachineState.setHalfword, ha6_x24, se12_ofNat_lt 62 (by omega), ← BitVec.ofNat_add,
          alignToDword_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num),
          byteOffset_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num)]
        have htv : (BitVec.ofNat 64 (h.val + 10)).truncate 16 = BitVec.ofNat 16 (h.val + 10) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          have := h.isLt; omega
        have hm7 : ((a6.setReg Reg.x31 (a6.getReg Reg.x0 + BitVec.ofNat 64 (↑h + 10))).setPC (a6.pc + 4#64)).mem = a6.mem := by
          rw [mem_setPC, mem_setReg]
        simp only [htv, show PAIR_BUF + 62 - (PAIR_BUF + 62) % 8 = PAIR_BUF + 56 by unfold PAIR_BUF; norm_num,
          show (PAIR_BUF + 62) % 8 / 2 = 3 by unfold PAIR_BUF; norm_num]
        unfold MachineState.setMem; dsimp only; funext x; by_cases hx : x = BitVec.ofNat 64 (PAIR_BUF + 56)
        · subst hx; simp only [show (BitVec.ofNat 64 (PAIR_BUF + 56) == BitVec.ofNat 64 (PAIR_BUF + 56)) = true by decide, ↓reduceIte, MachineState.getMem, mem_setPC, mem_setReg, show a6.getReg Reg.x0 = 0#64 from rfl, BitVec.zero_add, htv]
        · simp only [show (x == BitVec.ofNat 64 (PAIR_BUF + 56)) = false from beq_eq_false_iff_ne.mpr hx, ↓reduceIte]; exact congrFun hm7 x
      rw [hsh_mem]
      exact congrArg (fun x => extractByte x (byteOffset a)) (MachineState.getMem_setMem_ne hq56)
    rw [ha8_b]
    unfold MachineState.getByte
    have hne_sib : alignToDword a ≠ BitVec.ofNat 64 (sibBase + 24) := by
      dsimp only [sibBase]; split
      · exact hp24
      · exact hq56
    exact congrArg (fun x => extractByte x (byteOffset a)) ((ha6_mem (alignToDword a) hne_sib).trans (by simp only [MachineState.getMem, ha2_mem]))
  · -- Compose exact execution equation
    have hf11 : fetch cimg a11 = some (.base (.SD .x24 .x0 (BitVec.ofNat 12 32))) := by
      exact fetch_hard_arm_eq h 11 (by decide) _ a11 ha11_pc (by fin_cases h <;> rfl)
    have hf12 : fetch cimg (zstep a11 32) = some (.base (.SD .x24 .x0 (BitVec.ofNat 12 40))) :=
      fetch_hard_arm_eq h 12 (by decide) _ (zstep a11 32) (by dsimp only [zstep, execInstrBr]; rw [pc_setPC, ha11_pc, wordPC_add4]) (by fin_cases h <;> rfl)
    have hf13 : fetch cimg (zstep (zstep a11 32) 40) = some (.base (.SD .x24 .x0 (BitVec.ofNat 12 48))) :=
      fetch_hard_arm_eq h 13 (by decide) _ _ (by dsimp only [zstep, execInstrBr]; simp only [pc_setPC, ha11_pc, wordPC_add4]) (by fin_cases h <;> rfl)
    have hf14 : fetch cimg (zstep (zstep (zstep a11 32) 40) 48) = some (.base (.SD .x24 .x0 (BitVec.ofNat 12 56))) :=
      fetch_hard_arm_eq h 14 (by decide) _ _ (by dsimp only [zstep, execInstrBr]; simp only [pc_setPC, ha11_pc, wordPC_add4]) (by fin_cases h <;> rfl)
    have hf15 : fetch cimg a15 = some (.base (.ADDI .x31 .x0 (BitVec.ofNat 12 (h.val + 266)))) :=
      fetch_hard_arm_eq h 15 (by decide) _ a15 (by dsimp only [a15, zstep, execInstrBr]; simp only [pc_setPC, ha11_pc, wordPC_add4]) (by fin_cases h <;> rfl)
    have hf16 : fetch cimg a16 = some (.base (.SH .x24 .x31 (BitVec.ofNat 12 62))) :=
      fetch_hard_arm_eq h 16 (by decide) _ a16 (by dsimp only [a16, a15, zstep, execInstrBr]; simp only [pc_setPC, ha11_pc, wordPC_add4]) (by fin_cases h <;> rfl)
    have hf17 : fetch cimg a17 = some (.base (.ADDI .x7 .x0 (BitVec.ofNat 12 (k h - 1)))) :=
      fetch_hard_arm_eq h 17 (by decide) _ a17 (by dsimp only [a17, a16, a15, zstep, execInstrBr]; simp only [pc_setPC, ha11_pc, wordPC_add4]) (by fin_cases h <;> rfl)
    have h62_v : (BitVec.ofNat 64 PAIR_BUF + signExtend12 (BitVec.ofNat 12 62)).toNat = PAIR_BUF + 62 := by
      rw [se12_ofNat_lt 62 (by omega), ← BitVec.ofNat_add, BitVec.toNat_ofNat]; unfold PAIR_BUF; norm_num
    have ha7_24 : a7.getReg .x24 = BitVec.ofNat 64 PAIR_BUF := by
      dsimp only [a7, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31), ha6_x24]
    have ha16_24 : a16.getReg .x24 = BitVec.ofNat 64 PAIR_BUF := by
      dsimp only [a16, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31), ha15_x24]
    have h11_24 : a11.getReg .x24 = BitVec.ofNat 64 PAIR_BUF := (ha11_reg .x24).trans ((ha10_reg .x24 (by decide) (by decide) (by decide) (by decide)).trans hx24)
    rw [hbase_skip, a0run,
        show 23 + 11 * (k h - 1) + fuel = 1 + (1 + (4 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (11 * (k h - 1) + (5 + fuel)))))))))))))))) by omega,
        eval_record_step_one oracle a0 a1 _ _ hf0 (ord_addi a0 _ _ _),
        eval_record_step_one oracle a1 a2 _ _ hf1 (ord_bne a1 _ _ _),
        show checkEvaluation oracle (recordRows (execute cimg (4 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (11 * (k h - 1) + (5 + fuel))))))))))))))) a2 false)) =
          let rest := checkEvaluation oracle (recordRows (execute cimg (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (11 * (k h - 1) + (5 + fuel)))))))))))))) a6 false))
          ((rest.1.1.charge 4 0, rest.1.2), rest.2) from by
            rw [ha6_run _, record_rows_bind]
            simp only [check_evaluation_bind, record_rows_pure, check_evaluation_pure, List.append_nil, Nat.add_zero],
        eval_record_step_one oracle a6 a7 _ _ hf6 (ord_addi a6 _ _ _),
        eval_record_step_one oracle a7 a8 _ _ hf7 (ord_sh a7 _ _ _ (by rw [ha7_24, h62_v]; unfold PAIR_BUF; norm_num) (by rw [ha7_24, h62_v]; unfold PAIR_BUF MEM_CAP; norm_num)),
        eval_record_step_one oracle a8 a9 _ _ hf8 (ord_addi a8 _ _ _),
        eval_record_step_one oracle a9 a10 _ _ hf9 (ord_addi a9 _ _ _),
        eval_record_compress_ecall oracle a10 _ hf10 ((ha10_reg .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5)
          ha10_x10 ((ha10_reg .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11)
          ha10_x12 ((ha10_reg .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13)]
    have ha11_bind : checkEvaluation oracle (recordRows (execute cimg (1 + (1 + (1 + (1 + (1 + (1 + (1 + (11 * (k h - 1) + (5 + fuel))))))))) (writeBits a10 (BitVec.ofNat 64 OUT_BUF) (oracle.compression (readBuf64 a10 PAIR_BUF))) false)) =
        checkEvaluation oracle (recordRows (execute cimg (1 + (1 + (1 + (1 + (1 + (1 + (1 + (11 * (k h - 1) + (5 + fuel))))))))) a11 false)) := by
      rw [ha10_key]
    dsimp only
    rw [ha11_bind,
        eval_record_step_one oracle a11 (zstep a11 32) _ _ hf11 (ord_sd a11 _ _ _ (by rw [h11_24]; exact (buf_off_valid PAIR_BUF 32 (Or.inr rfl) (by simp)).2.1) (by rw [h11_24]; exact (buf_off_valid PAIR_BUF 32 (Or.inr rfl) (by simp)).2.2)),
        eval_record_step_one oracle _ _ _ _ hf12 (ord_sd _ _ _ _ (by dsimp only [zstep, execInstrBr]; rw [getReg_setPC, getReg_setMem, h11_24]; exact (buf_off_valid PAIR_BUF 40 (Or.inr rfl) (by simp)).2.1) (by dsimp only [zstep, execInstrBr]; rw [getReg_setPC, getReg_setMem, h11_24]; exact (buf_off_valid PAIR_BUF 40 (Or.inr rfl) (by simp)).2.2)),
        eval_record_step_one oracle _ _ _ _ hf13 (ord_sd _ _ _ _ (by dsimp only [zstep, execInstrBr]; simp only [getReg_setPC, getReg_setMem, h11_24]; exact (buf_off_valid PAIR_BUF 48 (Or.inr rfl) (by simp)).2.1) (by dsimp only [zstep, execInstrBr]; simp only [getReg_setPC, getReg_setMem, h11_24]; exact (buf_off_valid PAIR_BUF 48 (Or.inr rfl) (by simp)).2.2)),
        eval_record_step_one oracle _ _ _ _ hf14 (ord_sd _ _ _ _ (by dsimp only [zstep, execInstrBr]; simp only [getReg_setPC, getReg_setMem, h11_24]; exact (buf_off_valid PAIR_BUF 56 (Or.inr rfl) (by simp)).2.1) (by dsimp only [zstep, execInstrBr]; simp only [getReg_setPC, getReg_setMem, h11_24]; exact (buf_off_valid PAIR_BUF 56 (Or.inr rfl) (by simp)).2.2)),
        eval_record_step_one oracle a15 a16 _ _ hf15 (ord_addi a15 _ _ _),
        eval_record_step_one oracle a16 a17 _ _ hf16 (ord_sh a16 _ _ _ (by rw [ha16_24, h62_v]; unfold PAIR_BUF; norm_num) (by rw [ha16_24, h62_v]; unfold PAIR_BUF MEM_CAP; norm_num)),
        eval_record_step_one oracle a17 a18 _ _ hf17 (ord_addi a17 _ _ _),
        a29run, trun]
    cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
    | mk pq n =>
      rcases pq with ⟨⟨e0, e1, e2, e3⟩, rs⟩
      dsimp only [Execution.charge, instructionCycles, List.cons_append]
      rw [ha10_key, Nat.sub_zero]
      exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by rw [hcyc_arm]; ring, by simp only [Nat.zero_add, ← Nat.add_assoc, Nat.add_sub_cancel' (show 1 ≤ k h from Nat.le_trans (by decide) hk2)]⟩) rfl) (by dsimp only; rw [← Nat.add_assoc, Nat.add_sub_cancel' (show 1 ≤ k h from Nat.le_trans (by decide) hk2)])


#print axioms mask_tail_effect
#print axioms store_tag16_effect
#print axioms writeBits_readBuf32
#print axioms hard_cont_loop_run
#print axioms hard_dispatch_d15
#print axioms hard_dispatch_run
end CommitGolfCandidate.W64C7.CheckHard
