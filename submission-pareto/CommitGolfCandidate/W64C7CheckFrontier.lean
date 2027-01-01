import CommitGolfCandidate.W64C7CheckCode
import CommitGolfCandidate.W64C7CheckBits
import CommitGolfCandidate.W64C7CheckHard
import CommitGolfCandidate.W64C7CheckCap

/-! # W64-C7+d14+d8 `check.code` frontier walk (`ch[285..366]`, `ch[700..704]`, `ch[1163..1166]`)

Verifies the iterative post-order binary-tree walk over nodes `1..511`:
- Every marked internal node `p ∈ [1..255]` executes one compression `ECALL` on `(2*p, 2*p+1)`
  followed by `ch[700..703]` (`LHU; SLLI 50; SRLI 50; SW`) which masks the output to `238` bits
  (`narrowStore`, matching `StepAt rows .narrow`).
- Every marked `d=8` node `g ∈ [256..511]` gets a `Rows.Path (GradedStep rows) g 8 8 node_g root`.
- Total oracle calls equal `countMarkedInternal 1 ≤ min 255 (8 * ordered.length)`.
- `ch[344..359]` enforces `x21 = x22` and `node 1 = claim.root`, exiting `.success`.
-/
namespace CommitGolfCandidate.W64C7.CheckFrontier

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open CommitGolfCandidate.W64C7.OpenStream (checkDec)
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckCap
open CommitGolfCandidate.W64C7.Format
open GradedParent.C2.T GradedParent.C2.T.Rows
open GradedTwoPermutation.Sampling

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096

def frontierHeadInstrs : List Instr := [
  .ADDI .x13 .x0 (BitVec.ofNat 12 0),
  .ADDI .x6 .x0 (BitVec.ofNat 12 1),
  .SLLI .x7 .x6 (BitVec.ofNat 6 3),
  .ADD .x7 .x26 .x7,
  .LD .x28 .x7 (BitVec.ofNat 12 0),
  .BEQ .x28 .x0 (BitVec.ofNat 13 16),
  .BGEU .x6 .x27 (BitVec.ofNat 13 156),
  .SLLI .x6 .x6 (BitVec.ofNat 6 1),
  .JAL .x0 (BitVec.ofNat 21 2097128),
  .JAL .x0 (BitVec.ofNat 21 144)
]
theorem frontierHeadInstrs_len : frontierHeadInstrs.length = 10 := rfl
theorem frontierHeadInstrs_dec :
    checkDec ((List.range 10).map (fun j => cword (285 + j))) frontierHeadInstrs = true := by
  decide +kernel
theorem fetch_frontierHead (j : Nat) (hj : j < 10) (s : MachineState) (pc : s.pc = wordPC (285 + j)) :
    fetch cimg s = some (.base (frontierHeadInstrs.getD j .EBREAK)) :=
  fetch_from_slice 285 frontierHeadInstrs (by simp [frontierHeadInstrs_len]) frontierHeadInstrs_dec j
    (by rw [frontierHeadInstrs_len]; exact hj) s pc

def frontierTailInstrs : List Instr := [
  .ADDI .x7 .x0 (BitVec.ofNat 12 1),
  .BEQ .x6 .x7 (BitVec.ofNat 13 52),
  .ANDI .x7 .x6 (BitVec.ofNat 12 1),
  .BEQ .x7 .x0 (BitVec.ofNat 13 36),
  .SRLI .x6 .x6 (BitVec.ofNat 6 1),
  .SLLI .x10 .x6 (BitVec.ofNat 6 6),
  .ADD .x10 .x25 .x10,
  .SLLI .x12 .x6 (BitVec.ofNat 6 5),
  .ADD .x12 .x25 .x12,
  .ECALL,
  .JAL .x0 (BitVec.ofNat 21 1440),
  .JAL .x0 (BitVec.ofNat 21 2097108),
  .ADDI .x6 .x6 (BitVec.ofNat 12 1),
  .JAL .x0 (BitVec.ofNat 21 2096928),
  .BNE .x21 .x22 (BitVec.ofNat 13 80),
  .LD .x29 .x25 (BitVec.ofNat 12 32),
  .LD .x30 .x9 (BitVec.ofNat 12 0),
  .BNE .x29 .x30 (BitVec.ofNat 13 3264),
  .LD .x29 .x25 (BitVec.ofNat 12 40),
  .LD .x30 .x9 (BitVec.ofNat 12 8),
  .BNE .x29 .x30 (BitVec.ofNat 13 3252),
  .LD .x29 .x25 (BitVec.ofNat 12 48),
  .LD .x30 .x9 (BitVec.ofNat 12 16),
  .BNE .x29 .x30 (BitVec.ofNat 13 3240),
  .LD .x29 .x25 (BitVec.ofNat 12 56),
  .LD .x30 .x9 (BitVec.ofNat 12 24),
  .BNE .x29 .x30 (BitVec.ofNat 13 3228),
  .ADDI .x5 .x0 (BitVec.ofNat 12 1),
  .ADDI .x10 .x0 (BitVec.ofNat 12 0),
  .ECALL,
  .BNE .x17 .x0 (BitVec.ofNat 13 16),
  .ADDI .x5 .x0 (BitVec.ofNat 12 1),
  .ADDI .x10 .x0 (BitVec.ofNat 12 0),
  .ECALL,
  .ADDI .x5 .x0 (BitVec.ofNat 12 1),
  .ADDI .x10 .x0 (BitVec.ofNat 12 1),
  .ECALL
]
theorem frontierTailInstrs_len : frontierTailInstrs.length = 37 := rfl
theorem frontierTailInstrs_dec :
    checkDec ((List.range 37).map (fun j => cword (330 + j))) frontierTailInstrs = true := by
  decide +kernel
theorem fetch_frontierTail (j : Nat) (hj : j < 37) (s : MachineState) (pc : s.pc = wordPC (330 + j)) :
    fetch cimg s = some (.base (frontierTailInstrs.getD j .EBREAK)) :=
  fetch_from_slice 330 frontierTailInstrs (by simp [frontierTailInstrs_len]) frontierTailInstrs_dec j
    (by rw [frontierTailInstrs_len]; exact hj) s pc

def maskD7Instrs : List Instr := [
  .LHU .x31 .x12 (BitVec.ofNat 12 28),
  .SLLI .x31 .x31 (BitVec.ofNat 6 50),
  .SRLI .x31 .x31 (BitVec.ofNat 6 50),
  .SW .x12 .x31 (BitVec.ofNat 12 28),
  .JAL .x0 (BitVec.ofNat 21 2095700)
]
theorem maskD7Instrs_len : maskD7Instrs.length = 5 := rfl
theorem maskD7Instrs_dec :
    checkDec ((List.range 5).map (fun j => cword (700 + j))) maskD7Instrs = true := by
  decide +kernel
theorem fetch_maskD7 (j : Nat) (hj : j < 5) (s : MachineState) (pc : s.pc = wordPC (700 + j)) :
    fetch cimg s = some (.base (maskD7Instrs.getD j .EBREAK)) :=
  fetch_from_slice 700 maskD7Instrs (by simp [maskD7Instrs_len]) maskD7Instrs_dec j
    (by rw [maskD7Instrs_len]; exact hj) s pc

theorem hcyc_fh (j : Nat) (hj : j < 10) :
    instructionCycles (.base (frontierHeadInstrs.getD j .EBREAK)) = 1 := by
  interval_cases j <;> rfl

theorem hcyc_ft (j : Nat) (hj : j < 37) :
    instructionCycles (.base (frontierTailInstrs.getD j .EBREAK)) = 1 := by
  interval_cases j <;> rfl

theorem hcyc_md7 (j : Nat) (hj : j < 5) :
    instructionCycles (.base (maskD7Instrs.getD j .EBREAK)) = 1 := by
  interval_cases j <;> rfl

private theorem se21_neg (src dst imm : Nat) (hlt : imm < 2 ^ 21) (hge : 2 ^ 21 ≤ 2 * imm)
    (hsum : 4 * src + imm = 4 * dst + 2097152) (hsrc : 4096 + 4 * src < 2 ^ 64)
    (hdst : 4096 + 4 * dst < 2 ^ 64) :
    wordPC src + signExtend21 (BitVec.ofNat 21 imm) = wordPC dst := by
  have hval : signExtend21 (BitVec.ofNat 21 imm) = BitVec.ofNat 64 (2 ^ 64 - (2097152 - imm)) := by
    unfold signExtend21; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 21 imm).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hge
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  rw [hval]; unfold wordPC; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsrc, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - (2097152 - imm) < 2 ^ 64),
      Nat.mod_eq_of_lt hdst]; omega

private theorem se21_pos (src dst imm : Nat) (hlt : imm < 2 ^ 21) (hlo : 2 * imm < 2 ^ 21)
    (hsum : 4 * src + imm = 4 * dst) (hsrc : 4096 + 4 * src < 2 ^ 64)
    (hdst : 4096 + 4 * dst < 2 ^ 64) :
    wordPC src + signExtend21 (BitVec.ofNat 21 imm) = wordPC dst := by
  have hval : signExtend21 (BitVec.ofNat 21 imm) = BitVec.ofNat 64 imm := by
    unfold signExtend21; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 21 imm).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hlo
    rw [hmsb]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt]; simp
  rw [hval]; unfold wordPC; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsrc, Nat.mod_eq_of_lt (by omega : imm < 2 ^ 64), Nat.mod_eq_of_lt hdst]; omega

theorem se21_293_to_287 : wordPC 293 + signExtend21 (BitVec.ofNat 21 2097128) = wordPC 287 :=
  se21_neg 293 287 2097128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem se21_294_to_330 : wordPC 294 + signExtend21 (BitVec.ofNat 21 144) = wordPC 330 :=
  se21_pos 294 330 144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem se21_340_to_700 : wordPC 340 + signExtend21 (BitVec.ofNat 21 1440) = wordPC 700 :=
  se21_pos 340 700 1440 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem se21_341_to_330 : wordPC 341 + signExtend21 (BitVec.ofNat 21 2097108) = wordPC 330 :=
  se21_neg 341 330 2097108 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem se21_343_to_287 : wordPC 343 + signExtend21 (BitVec.ofNat 21 2096928) = wordPC 287 :=
  se21_neg 343 287 2096928 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem se21_704_to_341 : wordPC 704 + signExtend21 (BitVec.ofNat 21 2095700) = wordPC 341 :=
  se21_neg 704 341 2095700 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- General `ECALL` step for arbitrary aligned `inBuf` (64B) and `outBuf` (32B). -/
theorem compress_ecall_at (s : MachineState) (inBuf outBuf fuel : Nat)
    (hfetch : fetch cimg s = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 0)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 inBuf)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outBuf)
    (hx13 : s.getReg .x13 = 0)
    (hin_al : inBuf % 8 = 0) (hout_al : outBuf % 8 = 0)
    (hin_fit : inBuf + 64 ≤ MEMORY_BYTES) (hout_fit : outBuf + 32 ≤ MEMORY_BYTES) :
    execute cimg (1 + fuel) s false =
      (do
        let answer ← World.query (.inr (.inl (readBuffer s inBuf 64)))
        let z ← execute cimg fuel (writeBits s (BitVec.ofNat 64 outBuf) answer) false
        pure (z.charge COMPRESSION_CYCLES 1)) := by
  have hmb : MEMORY_BYTES = 2 ^ 36 := rfl
  have horacle : oracleInput s = some (.inl (readBuffer s inBuf 64)) := by
    unfold oracleInput
    rw [hx13, hx10, hx11, hx12]
    have hrv1 : rangeValid (BitVec.ofNat 64 inBuf) 64 = true := by
      unfold rangeValid; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp [show inBuf + 64 ≤ MEMORY_BYTES from hin_fit, show inBuf ≤ inBuf + 64 by omega]
    have hrv2 : rangeValid (BitVec.ofNat 64 outBuf) 32 = true := by
      unfold rangeValid; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp [show outBuf + 32 ≤ MEMORY_BYTES from hout_fit, show outBuf ≤ outBuf + 32 by omega]
    simp only [show (BitVec.ofNat 64 inBuf).toNat = inBuf by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
      show (BitVec.ofNat 64 outBuf).toNat = outBuf by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
      show (BitVec.ofNat 64 64).toNat = 64 by norm_num,
      show (0 : Word).toNat = 0 from rfl,
      ↓reduceIte, COMPRESSION_INPUT_LENGTH, COMPRESSION_OUTPUT_LENGTH,
      show (512 + 7) / 8 = 64 by norm_num, show (256 + 7) / 8 = 32 by norm_num,
      hin_al, hout_al, hrv1, hrv2, and_self, BitVec.setWidth_eq,
      Nat.zero_le, and_true]; simp
  rw [show 1 + fuel = fuel + 1 by omega]
  rw [execute]; rw [hfetch, hx5]; dsimp only [↓reduceIte]; rw [horacle]
  dsimp only [oracleCycles, writeOracleAnswer]; rw [hx12]; rfl

theorem eval_record_compress_at (oracle : Oracle) (s : MachineState) (inBuf outBuf fuel : Nat)
    (hfetch : fetch cimg s = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 0)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 inBuf)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outBuf)
    (hx13 : s.getReg .x13 = 0)
    (hin_al : inBuf % 8 = 0) (hout_al : outBuf % 8 = 0)
    (hin_fit : inBuf + 64 ≤ MEMORY_BYTES) (hout_fit : outBuf + 32 ≤ MEMORY_BYTES) :
    let key := readBuffer s inBuf 64
    let ans := oracle.compression key
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel (writeBits s (BitVec.ofNat 64 outBuf) ans) false))
    checkEvaluation oracle (recordRows (execute cimg (1 + fuel) s false)) =
      ((rest.1.1.charge COMPRESSION_CYCLES 1, PublicRow.compression key ans :: rest.1.2), 1 + rest.2) := by
  rw [compress_ecall_at s inBuf outBuf fuel hfetch hx5 hx10 hx11 hx12 hx13 hin_al hout_al hin_fit hout_fit,
      record_rows_query, check_evaluation_public_bind, check_evaluation_map, record_rows_bind]
  simp only [record_rows_pure, check_evaluation_bind, check_evaluation_pure, queryRows,
    List.singleton_append, List.append_nil]
  rfl

/-- Masking `buf + 28` via `LHU 28(x12); SLLI 50; SRLI 50; SW 28(x12)` yields `narrowStore`. -/
theorem mask_d7_effect (s : MachineState) (buf : Nat) (hbuf_al : buf % 8 = 0) (hfit : buf + 32 ≤ MEM_CAP)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 buf) :
    let t := execInstrBr
      (execInstrBr
        (execInstrBr
          (execInstrBr s (.LHU .x31 .x12 (BitVec.ofNat 12 28)))
          (.SLLI .x31 .x31 (BitVec.ofNat 6 50)))
        (.SRLI .x31 .x31 (BitVec.ofNat 6 50)))
      (.SW .x12 .x31 (BitVec.ofNat 12 28))
    readBuf32 t buf = narrowStore (readBuf32 s buf) ∧
    (∀ a, a ≠ BitVec.ofNat 64 (buf + 24) → t.getMem a = s.getMem a) ∧
    (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) := by
  intro t
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have ha_eq : s.getReg .x12 + signExtend12 (BitVec.ofNat 12 28) = BitVec.ofNat 64 (buf + 28) := by
    rw [hx12, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add]
  have hal : alignToDword (BitVec.ofNat 64 (buf + 28)) = BitVec.ofNat 64 (buf + 24) := by
    rw [alignToDword_ofNat_lt _ (by omega)]; congr 1; omega
  have hbo : byteOffset (BitVec.ofNat 64 (buf + 28)) = 4 := by
    rw [byteOffset_ofNat_lt _ (by omega)]; omega
  let w0 := s.getMem (BitVec.ofNat 64 (buf + 24))
  let h16 : BitVec 16 := extractHalfword w0 2
  let m32 : BitVec 32 := (((h16.zeroExtend 64) <<< 50) >>> 50).truncate 32
  have ht_mem : t.mem = (s.setMem (BitVec.ofNat 64 (buf + 24)) (replaceWord32 w0 1 m32)).mem := by
    let u1 := execInstrBr s (.LHU .x31 .x12 (BitVec.ofNat 12 28))
    let u2 := execInstrBr u1 (.SLLI .x31 .x31 (BitVec.ofNat 6 50))
    let u3 := execInstrBr u2 (.SRLI .x31 .x31 (BitVec.ofNat 6 50))
    have h12_1 : u1.getReg .x12 = BitVec.ofNat 64 buf := by
      dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x31), hx12]
    have h12_2 : u2.getReg .x12 = BitVec.ofNat 64 buf := by
      dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x31), h12_1]
    have h12_3 : u3.getReg .x12 = BitVec.ofNat 64 buf := by
      dsimp only [u3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x31), h12_2]
    have hm1 : u1.mem = s.mem := by dsimp only [u1, execInstrBr]; rw [mem_setPC, mem_setReg]
    have hm2 : u2.mem = s.mem := by dsimp only [u2, execInstrBr]; rw [mem_setPC, mem_setReg, hm1]
    have hm3 : u3.mem = s.mem := by dsimp only [u3, execInstrBr]; rw [mem_setPC, mem_setReg, hm2]
    have h31_1 : u1.getReg .x31 = h16.zeroExtend 64 := by
      dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), ha_eq, MachineState.getHalfword, hal, hbo]
    have h31_2 : u2.getReg .x31 = (h16.zeroExtend 64) <<< 50 := by
      dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), h31_1]; rfl
    have h31_3 : u3.getReg .x31 = ((h16.zeroExtend 64) <<< 50) >>> 50 := by
      dsimp only [u3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), h31_2]; rfl
    have hu_eq : t = execInstrBr u3 (.SW .x12 .x31 (BitVec.ofNat 12 28)) := rfl
    rw [hu_eq]; dsimp only [execInstrBr]; rw [mem_setPC]; unfold MachineState.setWord32; dsimp only
    rw [h12_3, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add, hal, hbo, h31_3]
    show (MachineState.setMem u3 _ _).mem = (s.setMem _ _).mem
    unfold MachineState.setMem; dsimp only; funext a
    by_cases ha : a = BitVec.ofNat 64 (buf + 24)
    · subst ha; simp only [beq_self_eq_true, ↓reduceIte, MachineState.getMem, hm3]; rfl
    · simp only [beq_eq_false_iff_ne.mpr ha, Bool.false_eq_true, ↓reduceIte, MachineState.getMem, hm3]
  refine ⟨?_, ?_, ?_⟩
  · -- Same 238-bit mask as mask_tail_effect with sh = 50 -> 224 + 14 = 238!
    unfold narrowStore swapW23
    apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
    by_cases hi256 : i < 256
    · rw [readBuf32, readBuffer_testBit t buf 32 i (by omega)]
      have hrhs : (BitVec.ofNat 256 (low 238 (readBuf32 s buf))).toNat.testBit i =
          if i < 238 then (readBuf32 s buf).toNat.testBit i else false := by
        dsimp only [low, swapW23]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num)), Nat.testBit_mod_two_pow]
        by_cases hk : i < 238 <;> simp [hk]
      have hnarrow_eq : ((0 : BitVec 18) ++ (readBuf32 s buf).extractLsb' 0 238 : BitVec 256) = BitVec.ofNat 256 (low 238 (readBuf32 s buf)) := by
        apply BitVec.eq_of_toNat_eq; dsimp only [low, swapW23]
        rw [BitVec.toNat_append, show (0 : BitVec 18).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or,
            BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num))]
      rw [show ((0 : BitVec 18) ++ (readBuf32 s buf).extractLsb' 0 238 : BitVec 256) = _ from hnarrow_eq, hrhs]
      by_cases hlt24 : i / 8 < 24
      · rw [ite_eq_left (by omega : i < 238), readBuf32, readBuffer_testBit s buf 32 i (by omega)]
        have hne_al : alignToDword (BitVec.ofNat 64 (buf + i / 8)) ≠ BitVec.ofNat 64 (buf + 24) := by
          rw [alignToDword_ofNat_lt _ (by omega)]; intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by omega)), Nat.mod_eq_of_lt (by omega)] at this; omega
        congr 1; unfold MachineState.getByte
        have hgm_ne : t.getMem (alignToDword (BitVec.ofNat 64 (buf + i / 8))) = s.getMem (alignToDword (BitVec.ofNat 64 (buf + i / 8))) := by
          unfold MachineState.getMem; rw [ht_mem]; exact MachineState.getMem_setMem_ne hne_al
        rw [hgm_ne]
      · have hal_i : alignToDword (BitVec.ofNat 64 (buf + i / 8)) = BitVec.ofNat 64 (buf + 24) := by
          rw [alignToDword_ofNat_lt _ (by omega)]; congr 1; omega
        have hbo_i : byteOffset (BitVec.ofNat 64 (buf + i / 8)) = i / 8 - 24 := by
          rw [byteOffset_ofNat_lt _ (by omega)]; omega
        have hgm : t.getMem (alignToDword (BitVec.ofNat 64 (buf + i / 8))) = replaceWord32 w0 1 m32 := by
          rw [hal_i]; unfold MachineState.getMem; rw [ht_mem]; exact getMem_setMem_self s _ _
        unfold MachineState.getByte; rw [hgm, hbo_i, extractByte_eq_testBit _ _ _ (by omega) (by omega), show 8 * (i / 8 - 24) + i % 8 = i - 192 by omega]
        rw [readBuf32, readBuffer_testBit s buf 32 i (by omega)]; unfold MachineState.getByte
        rw [hal_i, hbo_i, extractByte_eq_testBit _ _ _ (by omega) (by omega), show 8 * (i / 8 - 24) + i % 8 = i - 192 by omega]
        have hlsb64 : ∀ (x : Word) (k : Nat), x.toNat.testBit k = x.getLsbD k := fun _ _ => rfl
        have hlsb32 : ∀ (x : BitVec 32) (k : Nat), x.toNat.testBit k = x.getLsbD k := fun _ _ => rfl
        by_cases hb32 : i < 224
        · rw [ite_eq_left (by omega : i < 238), hlsb64, hlsb64]; unfold replaceWord32
          have h0x : (0xFFFFFFFF#64 : Word).getLsbD (i - 192) = true := by
            change (2 ^ 32 - 1).testBit (i - 192) = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
            show i - 192 < 32 by omega, show i - 192 < 64 by omega, decide_true, Bool.false_and,
            Bool.or_false, Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_true]; rfl
        · have hge32 : 32 ≤ i - 192 := by omega
          have h0x : (0xFFFFFFFF#64 : Word).getLsbD (i - 224) = true := by
            change (2 ^ 32 - 1).testBit (i - 224) = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          have hrw : (replaceWord32 w0 1 m32).toNat.testBit (i - 192) = m32.toNat.testBit (i - 224) := by
            rw [hlsb64, hlsb32]; unfold replaceWord32
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
              BitVec.getLsbD_setWidth, show ¬ (i - 192 < 32) by omega, show i - 192 < 64 by omega,
              show i - 192 - 32 = i - 224 by omega, show i - 224 < 32 by omega, decide_true, decide_false,
              Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_false, Bool.false_or]
            rw [show (4294967295#64 : Word).getLsbD (i - 224) = true from h0x,
                show decide (i - 224 < 64) = true from decide_eq_true (by omega)]
            simp
          rw [hrw]; dsimp only [m32, h16]
          rw [BitVec.toNat_setWidth, Nat.testBit_mod_two_pow, decide_eq_true (by omega : i - 224 < 32), Bool.true_and,
              BitVec.toNat_ushiftRight, Nat.testBit_shiftRight, BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow]
          by_cases hkeep : i < 238
          · rw [ite_eq_left hkeep, decide_eq_true (by omega : 50 + (i - 224) < 64), Bool.true_and,
                Nat.testBit_shiftLeft, decide_eq_true (by omega : 50 ≤ 50 + (i - 224)), Bool.true_and,
                show 50 + (i - 224) - 50 = i - 224 by omega, BitVec.toNat_setWidth, Nat.testBit_mod_two_pow,
                decide_eq_true (by omega : i - 224 < 64), Bool.true_and]
            unfold extractHalfword
            rw [BitVec.toNat_setWidth, Nat.testBit_mod_two_pow, decide_eq_true (by omega : i - 224 < 16), Bool.true_and,
                BitVec.toNat_ushiftRight, Nat.testBit_shiftRight, show 2 * 16 + (i - 224) = i - 192 by omega]
          · rw [ite_eq_right hkeep, decide_eq_false (by omega : ¬ 50 + (i - 224) < 64), Bool.false_and]
    · have h1 : (readBuf32 t buf).toNat.testBit i = false := by
        rw [readBuf32, readBuffer_toNat]; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBuffer_lt t buf 32) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have h2 : (((0 : BitVec 18) ++ (readBuf32 s buf).extractLsb' 0 238 : BitVec 256)).toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h1, h2]
  · intro a hne; unfold MachineState.getMem; rw [ht_mem]; exact MachineState.getMem_setMem_ne hne
  · intro r hr; dsimp only [t, execInstrBr]; unfold MachineState.setWord32
    simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ hr]

/-! ### `narrow_step_339`, `frontier_subtree_run`, `frontier_root_check_run`, `frontier_walk_run` -/

theorem writeBits_frame_byte (s : MachineState) (outBuf : Nat) (ans : BitVec 256) (a : Word)
    (hne : ∀ k < 32, alignToDword a ≠ alignToDword (BitVec.ofNat 64 (outBuf + k))) :
    (writeBits s (BitVec.ofNat 64 outBuf) ans).getByte a = s.getByte a := by
  unfold writeBits
  have aux : ∀ (l : List Nat) (st : MachineState),
      (∀ k ∈ l, alignToDword a ≠ alignToDword (BitVec.ofNat 64 (outBuf + k))) →
      (l.foldl (fun u i => u.setByte (BitVec.ofNat 64 outBuf + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * i)))) st).getByte a = st.getByte a := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons k ks ih =>
      intro st hk
      simp only [List.foldl_cons]
      have hstep : (st.setByte (BitVec.ofNat 64 outBuf + BitVec.ofNat 64 k)
          (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * k)))).getByte a = st.getByte a := by
        rw [← BitVec.ofNat_add]
        unfold MachineState.getByte MachineState.setByte
        rw [MachineState.getMem_setMem_ne (hk k (List.mem_cons_self))]
      exact (ih _ (fun m hm => hk m (List.mem_cons_of_mem _ hm))).trans hstep
  have hpc : ∀ (u : MachineState) (p : Word), (u.setPC p).getByte a = u.getByte a := fun _ _ => rfl
  rw [hpc, show (256 + 7) / 8 = 32 by norm_num]
  exact aux (List.range 32) s (fun k hk => hne k (List.mem_range.mp hk))

theorem writeBits_frame_mem (s : MachineState) (outBuf : Nat) (ans : BitVec 256) (a : Word)
    (hne : ∀ k < 32, alignToDword a ≠ alignToDword (BitVec.ofNat 64 (outBuf + k))) :
    (writeBits s (BitVec.ofNat 64 outBuf) ans).getMem a = s.getMem a := by
  unfold writeBits
  have aux : ∀ (l : List Nat) (st : MachineState),
      (∀ k ∈ l, alignToDword a ≠ alignToDword (BitVec.ofNat 64 (outBuf + k))) →
      (l.foldl (fun u i => u.setByte (BitVec.ofNat 64 outBuf + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * i)))) st).getMem a = st.getMem a := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons k ks ih =>
      intro st hk
      simp only [List.foldl_cons]
      have hstep : (st.setByte (BitVec.ofNat 64 outBuf + BitVec.ofNat 64 k)
          (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * k)))).getMem a = st.getMem a := by
        rw [← BitVec.ofNat_add]
        unfold MachineState.setByte
        by_cases heq : a = alignToDword (BitVec.ofNat 64 (outBuf + k))
        · exact absurd (by rw [heq]; unfold alignToDword; rw [BitVec.and_assoc]; simp) (hk k List.mem_cons_self)
        · exact MachineState.getMem_setMem_ne heq
      exact (ih _ (fun m hm => hk m (List.mem_cons_of_mem _ hm))).trans hstep
  have hpc : ∀ (u : MachineState) (p : Word), (u.setPC p).getMem a = u.getMem a := fun _ _ => rfl
  rw [hpc, show (256 + 7) / 8 = 32 by norm_num]
  exact aux (List.range 32) s (fun k hk => hne k (List.mem_range.mp hk))

theorem writeBits_getReg (s : MachineState) (outBuf : Nat) (ans : BitVec 256) (r : Reg) :
    (writeBits s (BitVec.ofNat 64 outBuf) ans).getReg r = s.getReg r := by
  unfold writeBits; rw [getReg_setPC]
  have aux : ∀ (l : List Nat) (st : MachineState),
      (l.foldl (fun w i => w.setByte (BitVec.ofNat 64 outBuf + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * i)))) st).getReg r = st.getReg r := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ _ ih => intro st; exact (ih _).trans (by simp [MachineState.setByte, MachineState.getReg, MachineState.setMem])
  exact aux _ _

theorem writeBits_readBuf32_at (s : MachineState) (outBuf : Nat) (ans : BitVec 256)
    (hal : outBuf % 8 = 0) (hfit : outBuf + 32 ≤ MEM_CAP) :
    readBuf32 (writeBits s (BitVec.ofNat 64 outBuf) ans) outBuf = ans := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  unfold writeBits readBuf32
  have aux : ∀ n ≤ 32, ∀ st : MachineState,
      let st' := (List.range n).foldl (fun u i => u.setByte (BitVec.ofNat 64 outBuf + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * i)))) st
      (∀ j < n, st'.getByte (BitVec.ofNat 64 (outBuf + j)) = BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * j))) := by
    intro n hn; induction n with
    | zero => intro _ _ hj; omega
    | succ n ih =>
      intro st; dsimp only; intro j hj
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← BitVec.ofNat_add]
      set u := (List.range n).foldl (fun u i => u.setByte (BitVec.ofNat 64 outBuf + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * i)))) st
      by_cases heq : j = n
      · subst heq; unfold MachineState.getByte MachineState.setByte; rw [getMem_setMem_self]
        apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 8
        · have hbo : byteOffset (BitVec.ofNat 64 (outBuf + j)) = j % 8 := by
            rw [byteOffset_ofNat_lt _ (by omega)]; omega
          rw [hbo, extractByte_eq_testBit _ _ _ (by omega) hk]
          change (replaceByte _ (j % 8) _).getLsbD (8 * (j % 8) + k) = _
          unfold replaceByte
          have h0x : (0xFF#64 : Word).getLsbD k = true := by
            change (2 ^ 8 - 1).testBit k = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
            show 8 * (j % 8) + k - j % 8 * 8 = k by omega,
            show ¬ (8 * (j % 8) + k < j % 8 * 8) by omega, show 8 * (j % 8) + k < 64 by omega,
            show k < 8 by omega, show k < 64 by omega, h0x, decide_true, decide_false,
            Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true,
            Bool.not_false, Bool.false_or, Bool.or_false]
          change (BitVec.zeroExtend 64 (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * j)))).getLsbD k =
            (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * j))).getLsbD k
          rw [BitVec.getLsbD_setWidth, decide_eq_true (by omega : k < 64), Bool.true_and]
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      · have hjlt : j < n := by omega
        by_cases hsame : alignToDword (BitVec.ofNat 64 (outBuf + j)) = alignToDword (BitVec.ofNat 64 (outBuf + n))
        · unfold MachineState.getByte MachineState.setByte; rw [hsame, getMem_setMem_self, ← ih (by omega) st j hjlt]
          apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < 8
          · have hbo_j : byteOffset (BitVec.ofNat 64 (outBuf + j)) = j % 8 := by rw [byteOffset_ofNat_lt _ (by omega)]; omega
            have hbo_n : byteOffset (BitVec.ofNat 64 (outBuf + n)) = n % 8 := by rw [byteOffset_ofNat_lt _ (by omega)]; omega
            have hne_bo : j % 8 ≠ n % 8 := by
              have := congrArg BitVec.toNat hsame
              rw [alignToDword_ofNat_lt _ (by omega), alignToDword_ofNat_lt _ (by omega),
                  BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by omega)),
                  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by omega))] at this; omega
            rw [hbo_j, extractByte_eq_testBit _ _ _ (by omega) hk,
                show (u.getByte (BitVec.ofNat 64 (outBuf + j))).toNat.testBit k =
                  (extractByte (u.getMem (alignToDword (BitVec.ofNat 64 (outBuf + j)))) (byteOffset (BitVec.ofNat 64 (outBuf + j)))).toNat.testBit k from rfl,
                hbo_j, extractByte_eq_testBit _ _ _ (by omega) hk, hsame, hbo_n]
            change (replaceByte _ (n % 8) _).getLsbD (8 * (j % 8) + k) = _
            unfold replaceByte
            rw [show n % 8 * 8 = 8 * (n % 8) by omega]
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
              show 8 * (j % 8) + k < 64 by omega, decide_true, Bool.true_and, Bool.and_true]
            by_cases hlt_n : 8 * (j % 8) + k < 8 * (n % 8)
            · simp only [hlt_n, decide_true, ↓reduceIte, Bool.false_and, Bool.and_false, Bool.or_false,
                Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_true]; rfl
            · have hge8 : 8 ≤ 8 * (j % 8) + k - 8 * (n % 8) := by omega
              have h0f : (0xFF#64 : Word).getLsbD (8 * (j % 8) + k - 8 * (n % 8)) = false := by
                change (2 ^ 8 - 1).testBit _ = false; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
              have hbf : (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * n))).getLsbD (8 * (j % 8) + k - 8 * (n % 8)) = false := by
                change (BitVec.ofNat 8 _).toNat.testBit _ = false
                exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) hge8))
              simp only [hlt_n, h0f, BitVec.getLsbD_setWidth, hbf, decide_false, Bool.false_and, Bool.and_false,
                Bool.or_false, Bool.not_false, Bool.true_and, Bool.false_or, decide_true, ↓reduceIte, Bool.and_true]; rfl
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega))),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
        · unfold MachineState.getByte MachineState.setByte; rw [MachineState.getMem_setMem_ne hsame]; exact ih (by omega) st j hjlt
  have hbytes := aux 32 (le_refl _) s
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 256
  · rw [readBuffer_testBit _ outBuf 32 i (by omega), show List.range ((256 + 7) / 8) = List.range 32 by rfl]
    have hgb : (((List.range 32).foldl (fun u i => u.setByte (BitVec.ofNat 64 outBuf + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * i)))) s).setPC (s.pc + 4)).getByte (BitVec.ofNat 64 (outBuf + i / 8)) =
        BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * (i / 8))) := by
      rw [show ∀ (st : MachineState) pc a, (st.setPC pc).getByte a = st.getByte a from fun _ _ _ => rfl]
      exact hbytes (i / 8) (by omega)
    rw [hgb, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, decide_eq_true (by omega : i % 8 < 8), Bool.true_and,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show 8 * (i / 8) + i % 8 = i by omega]
  · have hlt_lhs : (readBuffer (((List.range ((256 + 7) / 8)).foldl (fun st i => st.setByte (BitVec.ofNat 64 outBuf + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * i)))) s).setPC (s.pc + 4)) outBuf 32).toNat < 2 ^ i := by
      rw [readBuffer_toNat]; exact lt_of_lt_of_le (readBuffer_lt _ outBuf 32) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hlt_lhs,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ans.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

private theorem cyc_frontierTail (k : Nat) (hk : k < 37) :
    instructionCycles (.base (frontierTailInstrs.getD k .EBREAK)) = 1 := by
  interval_cases k <;> rfl

private theorem cyc_frontierHead (k : Nat) (hk : k < 10) :
    instructionCycles (.base (frontierHeadInstrs.getD k .EBREAK)) = 1 := by
  interval_cases k <;> rfl

private theorem cyc_maskD7 (k : Nat) (hk : k < 5) :
    instructionCycles (.base (maskD7Instrs.getD k .EBREAK)) = 1 := by
  interval_cases k <;> rfl

/-- Executes one narrow parent compression step (`ch[334..341) + ch[700..704)` → `wordPC 330`).
For odd right child `2*p + 1` (`1 ≤ p < 256`), hashes `(node (2*p), node (2*p+1))` into
`NODE_BUF + 32 * p`, masks to `238` bits (`narrowStore`), and emits `StepAt .narrow`. -/
private theorem canonical_tag_zero {v : State} (hcan : Canonical v) :
    (swapW23 v).extractLsb' 240 16 = 0 := by
  unfold Canonical at hcan
  have hv : swapW23 v = ((0 : BitVec 18) ++ c238 v : BitVec 256) :=
    (congrArg swapW23 hcan.symm).trans (swapW23_involutive _)
  rw [hv]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append]
  have hzero : (0 : BitVec 18).toNat = 0 := rfl
  rw [hzero, Nat.zero_shiftLeft, Nat.zero_or]
  have hlt : (c238 v).toNat < 2 ^ 240 :=
    lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  simp

theorem narrow_step_339 (oracle : Oracle) (s : MachineState) (p : Nat)
    (hp1 : 1 ≤ p) (hp256 : p < 256)
    (hpc : s.pc = wordPC 334)
    (hx5 : s.getReg .x5 = 0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (2 * p + 1))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hcan_nodes : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0) :
    let leftV := readBuf32 s (NODE_BUF + 32 * (2 * p))
    let rightV := readBuf32 s (NODE_BUF + 32 * (2 * p + 1))
    let key := pathPair (2 * p) leftV rightV
    let parentV := narrowStore (oracle.compression key)
    let row := PublicRow.compression key (oracle.compression key)
    ∃ t : MachineState,
      t.pc = wordPC 330 ∧
      t.getReg .x6 = BitVec.ofNat 64 p ∧
      readBuf32 t (NODE_BUF + 32 * p) = parentV ∧
      StepAt [row] .narrow (2 * p) leftV parentV ∧
      StepAt [row] .narrow (2 * p + 1) rightV parentV ∧
      Canonical parentV ∧
      (∀ n, n < 512 → n ≠ p → readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
      (∀ n, 1 ≤ n → n < 512 → t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n))) ∧
      (∀ addr, addr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ addr → addr + 32 ≤ MEM_CAP →
        readBuf32 t addr = readBuf32 s addr) ∧
      (∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ fuel,
        let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
        checkEvaluation oracle (recordRows (execute cimg (13 + fuel) s false)) =
          ((rest.1.1.charge (12 + COMPRESSION_CYCLES) 1, row :: rest.1.2), 1 + rest.2)) := by
  intro leftV rightV key parentV row
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hmb : MEMORY_BYTES = 2 ^ 36 := rfl
  have hnv_p := node_addr_valid p (by omega)
  let s1 := execInstrBr s (.SRLI .x6 .x6 (BitVec.ofNat 6 1))
  let s2 := execInstrBr s1 (.SLLI .x10 .x6 (BitVec.ofNat 6 6))
  let s3 := execInstrBr s2 (.ADD .x10 .x25 .x10)
  let s4 := execInstrBr s3 (.SLLI .x12 .x6 (BitVec.ofNat 6 5))
  let s5 := execInstrBr s4 (.ADD .x12 .x25 .x12)
  have hp1' : s1.pc = wordPC 335 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have hp2' : s2.pc = wordPC 336 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, hp1', wordPC_add4]
  have hp3' : s3.pc = wordPC 337 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, hp2', wordPC_add4]
  have hp4' : s4.pc = wordPC 338 := by dsimp only [s4, execInstrBr]; rw [pc_setPC, hp3', wordPC_add4]
  have hp5' : s5.pc = wordPC 339 := by dsimp only [s5, execInstrBr]; rw [pc_setPC, hp4', wordPC_add4]
  have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 p := by
    dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), hx6]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, show 1 % 2 ^ 6 = 1 by norm_num,
        Nat.mod_eq_of_lt (by omega : 2 * p + 1 < 2 ^ 64), Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 by norm_num,
        Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)]
    omega
  have hs5_6 : s5.getReg .x6 = BitVec.ofNat 64 p := by
    dsimp only [s5, s4, s3, s2, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x12),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x10), hs1_6]
  have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 (NODE_BUF + 64 * p) := by
    have h10_2 : s2.getReg .x10 = BitVec.ofNat 64 (64 * p) := by
      dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), hs1_6]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 6 % 2 ^ 6 = 6 by norm_num,
          Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.shiftLeft_eq, show 2 ^ 6 = 64 by norm_num,
          Nat.mod_eq_of_lt (by omega : p * 64 < 2 ^ 64),
          Nat.mod_eq_of_lt (show 64 * p < 2 ^ 64 by omega)]
      omega
    have h25_2 : s2.getReg .x25 = BitVec.ofNat 64 NODE_BUF := by
      dsimp only [s2, s1, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x10), getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x6), hx25]
    dsimp only [s5, s4, s3, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x12), getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), h25_2, h10_2, ← BitVec.ofNat_add]
  have hs5_12 : s5.getReg .x12 = BitVec.ofNat 64 (NODE_BUF + 32 * p) := by
    have h6_3 : s3.getReg .x6 = BitVec.ofNat 64 p := by
      dsimp only [s3, s2, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x10), hs1_6]
    have h12_4 : s4.getReg .x12 = BitVec.ofNat 64 (32 * p) := by
      dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), h6_3]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 5 % 2 ^ 6 = 5 by norm_num,
          Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.shiftLeft_eq, show 2 ^ 5 = 32 by norm_num,
          Nat.mod_eq_of_lt (by omega : p * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (show 32 * p < 2 ^ 64 by omega)]
      omega
    have h25_4 : s4.getReg .x25 = BitVec.ofNat 64 NODE_BUF := by
      dsimp only [s4, s3, s2, s1, execInstrBr]
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x12),
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x10), getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x6), hx25]
    dsimp only [s5, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), h25_4, h12_4, ← BitVec.ofNat_add]
  have hs5_reg : ∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → s5.getReg r = s.getReg r := fun r h6 h10 h12 => by
    dsimp only [s5, s4, s3, s2, s1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h12, getReg_setReg_ne _ _ _ _ h10, getReg_setReg_ne _ _ _ _ h6]
  have hs5_mem : s5.mem = s.mem := rfl
  have hs5_key : readBuffer s5 (NODE_BUF + 64 * p) 64 = key := by
    change readBuf64 s5 (NODE_BUF + 64 * p) = key
    rw [readBuffer_split64 s5 (NODE_BUF + 64 * p)]
    have hlo : readBuf32 s5 (NODE_BUF + 64 * p) = leftV := by
      rw [show NODE_BUF + 64 * p = NODE_BUF + 32 * (2 * p) by omega]; apply readBuffer_congr; intro _ _; simp [MachineState.getByte, MachineState.getMem, hs5_mem]
    have hhi : readBuf32 s5 (NODE_BUF + 64 * p + 32) = rightV := by
      rw [show NODE_BUF + 64 * p + 32 = NODE_BUF + 32 * (2 * p + 1) by omega]; apply readBuffer_congr; intro _ _; simp [MachineState.getByte, MachineState.getMem, hs5_mem]
    rw [hlo, hhi]; dsimp only [key, pathPair]; simp [show (2 * p) % 2 = 0 by omega]
  let ans := oracle.compression key
  let s6 := writeBits s5 (BitVec.ofNat 64 (NODE_BUF + 32 * p)) ans
  have hs6_pc : s6.pc = wordPC 340 := by dsimp only [s6, writeBits]; rw [pc_setPC, hp5', wordPC_add4]
  have hs6_out : readBuf32 s6 (NODE_BUF + 32 * p) = ans :=
    writeBits_readBuf32_at s5 (NODE_BUF + 32 * p) ans (by unfold NODE_BUF; omega) (by unfold NODE_BUF; omega)
  let s7 := execInstrBr s6 (.JAL .x0 (BitVec.ofNat 21 1440))
  have hp7' : s7.pc = wordPC 700 := by dsimp only [s7, execInstrBr]; rw [pc_setPC, hs6_pc]; exact se21_340_to_700
  have hs7_12 : s7.getReg .x12 = BitVec.ofNat 64 (NODE_BUF + 32 * p) := by
    have : s7.getReg .x12 = s6.getReg .x12 := by dsimp only [s7, execInstrBr]; rw [getReg_setPC]; simp [MachineState.setReg, MachineState.getReg]
    exact this.trans ((writeBits_getReg s5 (NODE_BUF + 32 * p) ans .x12).trans hs5_12)
  have hm := mask_d7_effect s7 (NODE_BUF + 32 * p) (by unfold NODE_BUF; omega) (by unfold NODE_BUF; omega) hs7_12
  let m1 := execInstrBr s7 (.LHU .x31 .x12 (BitVec.ofNat 12 28))
  let m2 := execInstrBr m1 (.SLLI .x31 .x31 (BitVec.ofNat 6 50))
  let m3 := execInstrBr m2 (.SRLI .x31 .x31 (BitVec.ofNat 6 50))
  let m4 := execInstrBr m3 (.SW .x12 .x31 (BitVec.ofNat 12 28))
  let s8 := execInstrBr m4 (.JAL .x0 (BitVec.ofNat 21 2095700))
  let t := execInstrBr s8 (.JAL .x0 (BitVec.ofNat 21 2097108))
  have hp_m1 : m1.pc = wordPC 701 := by dsimp only [m1, execInstrBr]; rw [pc_setPC, hp7', wordPC_add4]
  have hp_m2 : m2.pc = wordPC 702 := by dsimp only [m2, execInstrBr]; rw [pc_setPC, hp_m1, wordPC_add4]
  have hp_m3 : m3.pc = wordPC 703 := by dsimp only [m3, execInstrBr]; rw [pc_setPC, hp_m2, wordPC_add4]
  have hp_m4 : m4.pc = wordPC 704 := by dsimp only [m4, execInstrBr]; rw [pc_setPC, hp_m3, wordPC_add4]
  have hp_s8 : s8.pc = wordPC 341 := by dsimp only [s8, execInstrBr]; rw [pc_setPC, hp_m4]; exact se21_704_to_341
  have ht_pc : t.pc = wordPC 330 := by dsimp only [t, execInstrBr]; rw [pc_setPC, hp_s8]; exact se21_341_to_330
  have ht_mem : t.mem = m4.mem := by dsimp only [t, s8, execInstrBr]; rw [mem_setPC, mem_setReg, mem_setPC, mem_setReg]
  have ht_out : readBuf32 t (NODE_BUF + 32 * p) = parentV := by
    have : readBuf32 t (NODE_BUF + 32 * p) = readBuf32 m4 (NODE_BUF + 32 * p) :=
      readBuffer_congr t m4 _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht_mem])
    rw [this, hm.1]
    have : readBuf32 s7 (NODE_BUF + 32 * p) = readBuf32 s6 (NODE_BUF + 32 * p) :=
      readBuffer_congr s7 s6 _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem]; rfl)
    rw [this, hs6_out]
  have ht_reg : ∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → t.getReg r = s.getReg r := fun r h6 h10 h12 h31 => by
    have h0 : ∀ (st : MachineState) v, (st.setReg .x0 v).getReg r = st.getReg r := fun st v => by simp [MachineState.setReg, MachineState.getReg]
    have h1 : t.getReg r = m4.getReg r := by dsimp only [t, s8, execInstrBr]; rw [getReg_setPC, h0, getReg_setPC, h0]
    have h2 : s7.getReg r = s6.getReg r := by dsimp only [s7, execInstrBr]; rw [getReg_setPC, h0]
    exact h1.trans ((hm.2.2 r h31).trans (h2.trans ((writeBits_getReg s5 (NODE_BUF + 32 * p) ans r).trans (hs5_reg r h6 h10 h12))))
  have ht_x6 : t.getReg .x6 = BitVec.ofNat 64 p := by
    have h0 : ∀ (st : MachineState) v, (st.setReg .x0 v).getReg .x6 = st.getReg .x6 := fun st v => by simp [MachineState.setReg, MachineState.getReg]
    have h1 : t.getReg .x6 = m4.getReg .x6 := by dsimp only [t, s8, execInstrBr]; rw [getReg_setPC, h0, getReg_setPC, h0]
    have h2 : s7.getReg .x6 = s6.getReg .x6 := by dsimp only [s7, execInstrBr]; rw [getReg_setPC, h0]
    exact h1.trans ((hm.2.2 .x6 (by decide)).trans (h2.trans ((writeBits_getReg s5 (NODE_BUF + 32 * p) ans .x6).trans hs5_6)))
  have hu_key : U key := by
    unfold U tag rightHalf
    dsimp only [key, pathPair]
    simp only [show (2 * p) % 2 = 0 by omega, ↓reduceIte, BitVec.extractLsb'_append_eq_left]
    exact hcan_nodes (2 * p + 1) (by omega) (by omega)
  have hstep_l : StepAt [row] .narrow (2 * p) leftV parentV :=
    ⟨rightV, ans, List.Mem.head _, hu_key, rfl⟩
  have hstep_r : StepAt [row] .narrow (2 * p + 1) rightV parentV := by
    have hp_eq : pathPair (2 * p + 1) rightV leftV = key := by
      dsimp only [key, pathPair]
      simp [show (2 * p) % 2 = 0 by omega, show (2 * p + 1) % 2 = 1 by omega]
    refine ⟨leftV, ans, ?_, ?_, rfl⟩
    · rw [hp_eq]; exact List.Mem.head _
    · rw [hp_eq]; exact hu_key
  have hm4_addr : (s7.getReg .x12 + signExtend12 (BitVec.ofNat 12 28)).toNat = NODE_BUF + 32 * p + 28 := by
    rw [hs7_12, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add, BitVec.toNat_ofNat]; unfold NODE_BUF; omega
  have hm3_addr : (m3.getReg .x12 + signExtend12 (BitVec.ofNat 12 28)).toNat = NODE_BUF + 32 * p + 28 := by
    have : m3.getReg .x12 = s7.getReg .x12 := by
      dsimp only [m3, m2, m1, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x31)]
    rw [this, hm4_addr]
  refine ⟨t, ht_pc, ht_x6, ht_out, hstep_l, hstep_r, narrowStore_canonical _, ?_, ?_, ?_, ht_reg, ?_⟩
  · intro n hn hnp; apply readBuffer_congr; intro i hi
    have hne_p24 : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * p + 24) := by
      rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold NODE_BUF; omega)),
          Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this; omega
    have hne_pk : ∀ k < 32, alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * p + k)) := by
      intro k hk heq; rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega), alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)] at heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold NODE_BUF; omega)),
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold NODE_BUF; omega))] at this; omega
    have hgb_t : t.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) = s7.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) := by
      unfold MachineState.getByte
      exact congrArg (fun w => extractByte w (byteOffset _)) (by unfold MachineState.getMem; rw [ht_mem]; exact hm.2.1 _ hne_p24)
    have hgb_7 : s7.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) = s6.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) := by
      dsimp only [s7, execInstrBr]; simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg]
    exact hgb_t.trans (hgb_7.trans ((writeBits_frame_byte s5 (NODE_BUF + 32 * p) ans _ hne_pk).trans (by
      simp [MachineState.getByte, MachineState.getMem, hs5_mem])))
  · intro n hn1 hn2
    have hne_p24 : BitVec.ofNat 64 (MARK_BUF + 8 * n) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * p + 24) := by
      intro heq; have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MARK_BUF; omega),
          Nat.mod_eq_of_lt (by unfold NODE_BUF; omega)] at this
      unfold MARK_BUF NODE_BUF at this; omega
    have hne_pk : ∀ k < 32, alignToDword (BitVec.ofNat 64 (MARK_BUF + 8 * n)) ≠ alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * p + k)) := by
      intro k hk heq; rw [alignToDword_ofNat_lt _ (by unfold MARK_BUF; omega), alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)] at heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold MARK_BUF; omega)),
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold NODE_BUF; omega))] at this
      unfold MARK_BUF NODE_BUF at this; omega
    have hgm_t : t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s7.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) := by
      unfold MachineState.getMem; rw [ht_mem]; exact hm.2.1 _ hne_p24
    have hgm_7 : s7.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s6.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) := by
      dsimp only [s7, execInstrBr]; simp only [MachineState.getMem, mem_setPC, mem_setReg]
    exact hgm_t.trans (hgm_7.trans ((writeBits_frame_mem s5 (NODE_BUF + 32 * p) ans _ hne_pk).trans (by
      simp [MachineState.getMem, hs5_mem])))
  · intro addr hout hfit; apply readBuffer_congr; intro i hi
    have hne_p24 : alignToDword (BitVec.ofNat 64 (addr + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * p + 24) := by
      rw [alignToDword_ofNat_lt _ (by omega)]; intro heq; have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show (addr + i) - (addr + i) % 8 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show NODE_BUF + 32 * p + 24 < 2 ^ 64 by unfold NODE_BUF; omega)] at this; omega
    have hne_pk : ∀ k < 32, alignToDword (BitVec.ofNat 64 (addr + i)) ≠ alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * p + k)) := by
      intro k hk heq; rw [alignToDword_ofNat_lt _ (by omega), alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)] at heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show (addr + i) - (addr + i) % 8 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show (NODE_BUF + 32 * p + k) - (NODE_BUF + 32 * p + k) % 8 < 2 ^ 64 by unfold NODE_BUF; omega)] at this; omega
    have hgb_t : t.getByte (BitVec.ofNat 64 (addr + i)) = s7.getByte (BitVec.ofNat 64 (addr + i)) := by
      unfold MachineState.getByte
      exact congrArg (fun w => extractByte w (byteOffset _)) (by unfold MachineState.getMem; rw [ht_mem]; exact hm.2.1 _ hne_p24)
    have hgb_7 : s7.getByte (BitVec.ofNat 64 (addr + i)) = s6.getByte (BitVec.ofNat 64 (addr + i)) := by
      dsimp only [s7, execInstrBr]; simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg]
    exact hgb_t.trans (hgb_7.trans ((writeBits_frame_byte s5 (NODE_BUF + 32 * p) ans _ hne_pk).trans (by
      simp [MachineState.getByte, MachineState.getMem, hs5_mem])))
  · intro fuel
    rw [show 13 + fuel = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + fuel)))))))))))) by omega,
        eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 4 (by decide) s (by rw [hpc])) (ord_srli s _ _ _),
        eval_record_step_one oracle s1 s2 _ _ (fetch_frontierTail 5 (by decide) s1 (by rw [hp1'])) (ord_slli s1 _ _ _),
        eval_record_step_one oracle s2 s3 _ _ (fetch_frontierTail 6 (by decide) s2 (by rw [hp2'])) (ord_add s2 _ _ _),
        eval_record_step_one oracle s3 s4 _ _ (fetch_frontierTail 7 (by decide) s3 (by rw [hp3'])) (ord_slli s3 _ _ _),
        eval_record_step_one oracle s4 s5 _ _ (fetch_frontierTail 8 (by decide) s4 (by rw [hp4'])) (ord_add s4 _ _ _),
        eval_record_compress_at oracle s5 (NODE_BUF + 64 * p) (NODE_BUF + 32 * p) _
          (fetch_frontierTail 9 (by decide) s5 (by rw [hp5']))
          ((hs5_reg .x5 (by decide) (by decide) (by decide)).trans hx5) hs5_10
          ((hs5_reg .x11 (by decide) (by decide) (by decide)).trans hx11) hs5_12
          ((hs5_reg .x13 (by decide) (by decide) (by decide)).trans hx13)
          (by unfold NODE_BUF; omega) (by unfold NODE_BUF; omega) (by unfold NODE_BUF; omega) (by unfold NODE_BUF; omega)]
    have hpost : checkEvaluation oracle (recordRows (execute cimg (7 + fuel) s6 false)) =
        (((checkEvaluation oracle (recordRows (execute cimg fuel t false))).1.1.charge 7 0,
          (checkEvaluation oracle (recordRows (execute cimg fuel t false))).1.2),
         (checkEvaluation oracle (recordRows (execute cimg fuel t false))).2) := by
      rw [show 7 + fuel = 1 + (1 + (1 + (1 + (1 + (1 + (1 + fuel)))))) by omega,
          eval_record_step_one oracle s6 s7 _ _ (fetch_frontierTail 10 (by decide) s6 (by rw [hs6_pc])) (ord_jal s6 _ _),
          eval_record_step_one oracle s7 m1 _ _ (fetch_maskD7 0 (by decide) s7 (by rw [hp7'])) (ord_lhu s7 _ _ _ (by rw [hm4_addr]; omega) (by rw [hm4_addr]; unfold NODE_BUF; omega)),
          eval_record_step_one oracle m1 m2 _ _ (fetch_maskD7 1 (by decide) m1 (by rw [hp_m1])) (ord_slli m1 _ _ _),
          eval_record_step_one oracle m2 m3 _ _ (fetch_maskD7 2 (by decide) m2 (by rw [hp_m2])) (ord_srli m2 _ _ _),
          eval_record_step_one oracle m3 m4 _ _ (fetch_maskD7 3 (by decide) m3 (by rw [hp_m3])) (ord_sw m3 _ _ _ (by rw [hm3_addr]; omega) (by rw [hm3_addr]; unfold NODE_BUF; omega)),
          eval_record_step_one oracle m4 s8 _ _ (fetch_maskD7 4 (by decide) m4 (by rw [hp_m4])) (ord_jal m4 _ _),
          eval_record_step_one oracle s8 t _ _ (fetch_frontierTail 11 (by decide) s8 (by rw [hp_s8])) (ord_jal s8 _ _)]
      cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
      | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, Nat.add_zero, Nat.zero_add, cyc_frontierTail 10 (by decide), cyc_frontierTail 11 (by decide), cyc_maskD7 0 (by decide), cyc_maskD7 1 (by decide), cyc_maskD7 2 (by decide), cyc_maskD7 3 (by decide), cyc_maskD7 4 (by decide), Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; omega
    rw [show readBuffer s5 (NODE_BUF + 64 * p) 64 = key from hs5_key]
    rw [show s6 = writeBits s5 (BitVec.ofNat 64 (NODE_BUF + 32 * p)) (oracle.compression key) from rfl] at hpost
    rw [show 1 + (1 + (1 + (1 + (1 + (1 + (1 + fuel)))))) = 7 + fuel by omega, hpost]
    cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
    | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, Nat.add_zero, Nat.zero_add, cyc_frontierTail 4 (by decide), cyc_frontierTail 5 (by decide), cyc_frontierTail 6 (by decide), cyc_frontierTail 7 (by decide), cyc_frontierTail 8 (by decide), Prod.mk.injEq, Execution.mk.injEq, true_and, and_true, show row = PublicRow.compression key (oracle.compression key) from rfl]; omega

def subtreeSize : Nat → Nat
  | p => if p < 256 then 1 + 2 * (256 - p) else 1

def inSubtree (p n : Nat) : Prop :=
  ∃ d : Nat, n / 2 ^ d = p

theorem inSubtree_self (p : Nat) : inSubtree p p := ⟨0, by simp⟩

theorem inSubtree_child {p n : Nat} (h : inSubtree (2 * p) n ∨ inSubtree (2 * p + 1) n) :
    inSubtree p n := by
  rcases h with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact ⟨d + 1, by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hd]; omega⟩
  · exact ⟨d + 1, by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hd]; omega⟩

def countMarkedInternal (ordered : List Index) (p : Nat) : Nat :=
  if hp : p < 256 then
    if p = 0 then 0
    else if markOf ordered p then
      1 + countMarkedInternal ordered (2 * p) + countMarkedInternal ordered (2 * p + 1)
    else 0
  else 0
termination_by 512 - p
decreasing_by all_goals omega

def countInternal (p : Nat) : Nat :=
  if hp : p < 256 then
    if p = 0 then 0 else 1 + countInternal (2 * p) + countInternal (2 * p + 1)
  else 0
termination_by 512 - p
decreasing_by all_goals omega

theorem countMarkedInternal_le_internal (ordered : List Index) (p : Nat) (hp1 : 1 ≤ p) :
    countMarkedInternal ordered p ≤ countInternal p := by
  unfold countMarkedInternal countInternal
  by_cases hp : p < 256
  · simp only [hp, ↓reduceDIte]
    have h0 : p ≠ 0 := by omega
    simp only [h0, ↓reduceIte]
    by_cases hm : markOf ordered p = true
    · simp only [hm, ↓reduceIte]
      have h1 := countMarkedInternal_le_internal ordered (2 * p) (by omega)
      have h2 := countMarkedInternal_le_internal ordered (2 * p + 1) (by omega)
      omega
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
  · simp only [hp, ↓reduceDIte]; exact le_refl 0
termination_by 512 - p
decreasing_by all_goals omega

theorem countInternal_eq (p : Nat) (hp1 : 1 ≤ p) (hp512 : p < 512) :
    countInternal p = 2 ^ (8 - Nat.log2 p) - 1 := by
  unfold countInternal
  split_ifs with hp h0
  · omega
  · have hlog_l : Nat.log2 (2 * p) = Nat.log2 p + 1 := by
      have := Nat.log2_two_mul (by omega : p ≠ 0); simpa [Nat.add_comm] using this
    have hlog_r : Nat.log2 (2 * p + 1) = Nat.log2 p + 1 := by
      have hge : 2 ^ (Nat.log2 p + 1) ≤ 2 * p + 1 := by
        have := Nat.log2_self_le (by omega : p ≠ 0); rw [Nat.pow_succ]; omega
      have hlt : 2 * p + 1 < 2 ^ (Nat.log2 p + 2) := by
        have := Nat.lt_log2_self (n := p); rw [Nat.pow_succ, Nat.pow_succ]; omega
      exact le_antisymm (Nat.le_of_lt_succ (Nat.log2_lt (by omega) |>.mpr hlt))
        ((Nat.le_log2 (by omega)).mpr hge)
    have hlog_lt : Nat.log2 p < 8 := by
      have := Nat.log2_lt (by omega : p ≠ 0) |>.mpr (show p < 2 ^ 8 by omega); exact this
    rw [countInternal_eq (2 * p) (by omega) (by omega),
        countInternal_eq (2 * p + 1) (by omega) (by omega), hlog_l, hlog_r]
    have hpow : 2 ^ (8 - Nat.log2 p) = 2 * 2 ^ (8 - (Nat.log2 p + 1)) := by
      rw [show 8 - Nat.log2 p = (8 - (Nat.log2 p + 1)) + 1 by omega, Nat.pow_succ]; omega
    have hpos : 1 ≤ 2 ^ (8 - (Nat.log2 p + 1)) := Nat.one_le_two_pow
    omega
  · have hlog_ge : 8 ≤ Nat.log2 p := (Nat.le_log2 (by omega)).mpr (by omega)
    rw [show 8 - Nat.log2 p = 0 by omega]; rfl
termination_by 512 - p
decreasing_by all_goals omega

theorem countMarkedInternal_le_255 (ordered : List Index) :
    countMarkedInternal ordered 1 ≤ 255 := by
  have h1 := countMarkedInternal_le_internal ordered 1 (le_refl 1)
  have h2 := countInternal_eq 1 (le_refl 1) (by decide)
  rw [h2] at h1; simpa using h1

open Classical in
theorem countMarkedInternal_eq_card (ordered : List Index) (p : Nat) (hp1 : 1 ≤ p) (hp512 : p < 512) :
    countMarkedInternal ordered p =
      ((Finset.Ico 1 256).filter (fun q => inSubtree p q ∧ markOf ordered q = true)).card := by
  classical
  unfold countMarkedInternal
  split_ifs with hp h0 hm
  · omega
  · have hpart :
        (Finset.Ico 1 256).filter (fun q => inSubtree p q ∧ markOf ordered q = true) =
        insert p
          (((Finset.Ico 1 256).filter (fun q => inSubtree (2 * p) q ∧ markOf ordered q = true)) ∪
           ((Finset.Ico 1 256).filter (fun q => inSubtree (2 * p + 1) q ∧ markOf ordered q = true))) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨hq, ⟨d, hd⟩, hmq⟩
        cases d with
        | zero => left; simpa only [Nat.pow_zero, Nat.div_one] using hd
        | succ d' =>
          right
          have hstep : (q / 2 ^ d') / 2 = p := by
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; exact hd
          by_cases hev : (q / 2 ^ d') % 2 = 0
          · left; exact ⟨hq, ⟨d', by omega⟩, hmq⟩
          · right; exact ⟨hq, ⟨d', by omega⟩, hmq⟩
      · intro h
        rcases h with rfl | ⟨hq, hsub, hmq⟩ | ⟨hq, hsub, hmq⟩
        · exact ⟨⟨hp1, hp⟩, inSubtree_self q, hm⟩
        · exact ⟨hq, inSubtree_child (Or.inl hsub), hmq⟩
        · exact ⟨hq, inSubtree_child (Or.inr hsub), hmq⟩
    have hnot_mem : p ∉
        (((Finset.Ico 1 256).filter (fun q => inSubtree (2 * p) q ∧ markOf ordered q = true)) ∪
         ((Finset.Ico 1 256).filter (fun q => inSubtree (2 * p + 1) q ∧ markOf ordered q = true))) := by
      simp only [Finset.mem_union, Finset.mem_filter]
      rintro (⟨_, ⟨d, hd⟩, _⟩ | ⟨_, ⟨d, hd⟩, _⟩) <;>
        (have := Nat.div_le_self p (2 ^ d); omega)
    have hdisj : Disjoint
        ((Finset.Ico 1 256).filter (fun q => inSubtree (2 * p) q ∧ markOf ordered q = true))
        ((Finset.Ico 1 256).filter (fun q => inSubtree (2 * p + 1) q ∧ markOf ordered q = true)) := by
      rw [Finset.disjoint_left]; intro q hl hr
      simp only [Finset.mem_filter] at hl hr
      obtain ⟨⟨d1, hd1⟩, _⟩ := hl.2; obtain ⟨⟨d2, hd2⟩, _⟩ := hr.2
      have hord : d1 = d2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : q / 2 ^ d2 ≤ (q / 2 ^ d1) / 2 := by
            rw [show d2 = d1 + (1 + (d2 - d1 - 1)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one,
                ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_self _ _
          omega
        · have : q / 2 ^ d1 ≤ (q / 2 ^ d2) / 2 := by
            rw [show d1 = d2 + (1 + (d1 - d2 - 1)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one,
                ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_self _ _
          omega
      subst hord; omega
    rw [hpart, Finset.card_insert_of_notMem hnot_mem, Finset.card_union_of_disjoint hdisj,
        countMarkedInternal_eq_card ordered (2 * p) (by omega) (by omega),
        countMarkedInternal_eq_card ordered (2 * p + 1) (by omega) (by omega)]
    omega
  · have hempty : (Finset.Ico 1 256).filter (fun q => inSubtree p q ∧ markOf ordered q = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro q hq ⟨⟨d, hd⟩, hmq⟩
      have hmark_anc : ∀ (x k : Nat), 1 ≤ x / 2 ^ k → x < 512 → markOf ordered x = true →
          markOf ordered (x / 2 ^ k) = true := by
        intro x k; induction k generalizing x with
        | zero => intro _ _ hx; simpa using hx
        | succ k ih =>
          intro hge hx512 hmx
          have hx2 : x / 2 ≠ 0 := by
            have : 1 ≤ (x / 2) / 2 ^ k := by rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hge
            have hle := Nat.div_le_self (x / 2) (2 ^ k)
            omega
          have hhalf : markOf ordered (x / 2) = true := by
            unfold markOf at hmx ⊢; rw [List.any_eq_true] at hmx ⊢
            obtain ⟨i, hi, hmatch⟩ := hmx; refine ⟨i, hi, ?_⟩
            have hlog_x : Nat.log2 x ≤ 8 := by
              have hx0 : x ≠ 0 := by omega
              have := (Nat.log2_lt hx0).mpr (show x < 2 ^ 9 by omega); omega
            have h1 : 1 ≤ Nat.log2 x := (Nat.le_log2 (by omega)).mpr (by omega)
            have hlog_x2 : Nat.log2 (x / 2) = Nat.log2 x - 1 := by
              have hlo : 2 ^ (Nat.log2 x - 1) ≤ x / 2 := by
                have := Nat.log2_self_le (by omega : x ≠ 0)
                rw [show Nat.log2 x = (Nat.log2 x - 1) + 1 by omega, Nat.pow_succ] at this; omega
              have hhi : x / 2 < 2 ^ ((Nat.log2 x - 1) + 1) := by
                rw [show (Nat.log2 x - 1) + 1 = Nat.log2 x by omega]
                have := Nat.lt_log2_self (n := x); rw [Nat.pow_succ] at this; omega
              exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt hx2).mpr hhi)) ((Nat.le_log2 hx2).mpr hlo)
            simp only [hlog_x, ↓reduceIte, beq_iff_eq] at hmatch
            simp only [show Nat.log2 (x / 2) ≤ 8 by omega, ↓reduceIte, beq_iff_eq, hlog_x2]
            rw [show 8 - (Nat.log2 x - 1) = (8 - Nat.log2 x) + 1 by omega, Nat.shiftRight_eq_div_pow,
                Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.shiftRight_eq_div_pow, hmatch]
            rw [if_pos (by omega), beq_self_eq_true]
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hge ⊢
          exact ih (x / 2) hge (by omega) hhalf
      have hq_lt : q < 512 := by have := (Finset.mem_Ico.mp hq).2; omega
      have := hmark_anc q d (by rw [hd]; exact hp1) hq_lt hmq
      rw [hd] at this; exact absurd this hm
    rw [hempty, Finset.card_empty]
  · have hempty : (Finset.Ico 1 256).filter (fun q => inSubtree p q ∧ markOf ordered q = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro q hq ⟨⟨d, hd⟩, _⟩
      rw [Finset.mem_Ico] at hq
      have hqp : p ≤ q := by rw [← hd]; exact Nat.div_le_self q (2 ^ d)
      omega
    rw [hempty, Finset.card_empty]
termination_by 512 - p
decreasing_by all_goals omega

theorem countMarkedInternal_le_8K (ordered : List Index) :
    countMarkedInternal ordered 1 ≤ 8 * ordered.length := by
  classical
  rw [countMarkedInternal_eq_card ordered 1 (le_refl 1) (by decide)]
  let anc : Index → Finset Nat := fun i =>
    (Finset.range 8).image (fun d => (256 + i.val / 65536) >>> (8 - d))
  have hsub : (Finset.Ico 1 256).filter (fun q => inSubtree 1 q ∧ markOf ordered q = true) ⊆
      ordered.toFinset.biUnion anc := by
    intro q hq; simp only [Finset.mem_filter, Finset.mem_Ico] at hq
    have hmq := hq.2.2; unfold markOf at hmq; rw [List.any_eq_true] at hmq
    obtain ⟨i, hi, hmatch⟩ := hmq
    have hlog_lt : Nat.log2 q < 8 := (Nat.log2_lt (by omega)).mpr (show q < 2 ^ 8 by omega)
    simp only [show Nat.log2 q ≤ 8 by omega, ↓reduceIte, beq_iff_eq] at hmatch
    rw [Finset.mem_biUnion]; refine ⟨i, List.mem_toFinset.mpr hi, ?_⟩
    rw [Finset.mem_image]; exact ⟨Nat.log2 q, Finset.mem_range.mpr hlog_lt, hmatch⟩
  calc ((Finset.Ico 1 256).filter (fun q => inSubtree 1 q ∧ markOf ordered q = true)).card
      ≤ (ordered.toFinset.biUnion anc).card := Finset.card_le_card hsub
    _ ≤ ordered.toFinset.sum (fun i => (anc i).card) := Finset.card_biUnion_le
    _ ≤ ordered.toFinset.sum (fun _ => 8) := Finset.sum_le_sum (fun i _ => le_trans Finset.card_image_le (by simp))
    _ = 8 * ordered.toFinset.card := by simp [Nat.mul_comm]
    _ ≤ 8 * ordered.length := Nat.mul_le_mul_left 8 (List.toFinset_card_le ordered)

theorem Path.snoc {step : Nat → Nat → State → State → Prop}
    {node height len : Nat} {a b c : State}
    (hp : Rows.Path step node height len a b)
    (hs : step (node / 2 ^ len) (height + len) b c) :
    Rows.Path step node height (len + 1) a c := by
  induction hp with
  | done n h v =>
    simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero] at hs
    exact Rows.Path.next hs (Rows.Path.done _ _ _)
  | @next n h l ch par root hstep htail ih =>
    have hs' : step ((n / 2) / 2 ^ l) ((h + 1) + l) root c := by
      rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ', show (h + 1) + l = h + (l + 1) by omega]
    exact Rows.Path.next hstep (ih hs')

theorem markOf_ancestor (ordered : List Index) (x k : Nat) (hge : 1 ≤ x / 2 ^ k) (hx512 : x < 512)
    (hmx : markOf ordered x = true) : markOf ordered (x / 2 ^ k) = true := by
  induction k generalizing x with
  | zero => simpa using hmx
  | succ k ih =>
    have hx2 : x / 2 ≠ 0 := by
      have : 1 ≤ (x / 2) / 2 ^ k := by rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hge
      have hle := Nat.div_le_self (x / 2) (2 ^ k)
      omega
    have hhalf : markOf ordered (x / 2) = true := by
      unfold markOf at hmx ⊢; rw [List.any_eq_true] at hmx ⊢
      obtain ⟨i, hi, hmatch⟩ := hmx; refine ⟨i, hi, ?_⟩
      have hlog_x : Nat.log2 x ≤ 8 := by
        have hx0 : x ≠ 0 := by omega
        have := (Nat.log2_lt hx0).mpr (show x < 2 ^ 9 by omega); omega
      have h1 : 1 ≤ Nat.log2 x := (Nat.le_log2 (by omega)).mpr (by omega)
      have hlog_x2 : Nat.log2 (x / 2) = Nat.log2 x - 1 := by
        have hlo : 2 ^ (Nat.log2 x - 1) ≤ x / 2 := by
          have := Nat.log2_self_le (by omega : x ≠ 0)
          rw [show Nat.log2 x = (Nat.log2 x - 1) + 1 by omega, Nat.pow_succ] at this; omega
        have hhi : x / 2 < 2 ^ ((Nat.log2 x - 1) + 1) := by
          rw [show (Nat.log2 x - 1) + 1 = Nat.log2 x by omega]
          have := Nat.lt_log2_self (n := x); rw [Nat.pow_succ] at this; omega
        exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt hx2).mpr hhi)) ((Nat.le_log2 hx2).mpr hlo)
      simp only [hlog_x, ↓reduceIte, beq_iff_eq] at hmatch
      simp only [show Nat.log2 (x / 2) ≤ 8 by omega, ↓reduceIte, beq_iff_eq, hlog_x2]
      rw [show 8 - (Nat.log2 x - 1) = (8 - Nat.log2 x) + 1 by omega, Nat.shiftRight_eq_div_pow,
          Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.shiftRight_eq_div_pow, hmatch]
      rw [if_pos (by omega), beq_self_eq_true]
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hge ⊢
    exact ih (x / 2) hge (by omega) hhalf

set_option maxHeartbeats 800000 in
theorem frontier_subtree_run (oracle : Oracle) (ordered : List Index) (s : MachineState) (p : Nat)
    (hp1 : 1 ≤ p) (hp512 : p < 512)
    (hpc : s.pc = wordPC 287)
    (hx5 : s.getReg .x5 = 0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 p)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 256)
    (hmarks : ∀ n, 1 ≤ n → n < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0)
    (hmark_parent : ∀ n, 1 ≤ n → n < 256 → markOf ordered n = true →
      markOf ordered (2 * n) = true ∨ markOf ordered (2 * n + 1) = true)
    (hcan_nodes : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0) :
    let m := countMarkedInternal ordered p
    ∃ t : MachineState, ∃ rows : List PublicRow, ∃ cyc : Nat,
      t.pc = wordPC 330 ∧
      t.getReg .x6 = BitVec.ofNat 64 p ∧
      rows.length = m ∧
      (markOf ordered p = true →
        (∀ g, 256 ≤ g → g < 512 → inSubtree p g → markOf ordered g = true →
          Rows.Path (GradedStep rows) g 14 (8 - Nat.log2 p)
            (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 t (NODE_BUF + 32 * p)))) ∧
      (∀ q, (∃ k : Nat, q = 2 * (2 ^ k * (p + 1) - 1)) → q < 512 → markOf ordered q = true →
        ∀ g, 256 ≤ g → g < 512 → inSubtree q g → markOf ordered g = true →
          Rows.Path (GradedStep rows) g 14 (8 - Nat.log2 q)
            (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 t (NODE_BUF + 32 * q))) ∧
      (∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 t (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0) ∧
      (∀ n, n < 512 → ¬ (inSubtree p n ∧ n < 256) →
        readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
      (∀ n, 1 ≤ n → n < 512 →
        t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0) ∧
      (∀ addr, addr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ addr → addr + 32 ≤ MEM_CAP →
        readBuf32 t addr = readBuf32 s addr) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      cyc ≤ 30 * (2 ^ (9 - Nat.log2 p) - 1) ∧
      (∀ fuel,
        let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
        checkEvaluation oracle (recordRows (execute cimg (cyc + m + fuel) s false)) =
          ((rest.1.1.charge (cyc + m * COMPRESSION_CYCLES) m, rows ++ rest.1.2), m + rest.2)) := by
  intro m
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hp_av := mark_addr_valid p hp512
  -- Common prefix 287..290: SLLI x7,x6,3; ADD x7,x26,x7; LD x28,0(x7); BEQ x28,x0,+16 (-> 294)
  let s1 := execInstrBr s (.SLLI .x7 .x6 (BitVec.ofNat 6 3))
  let s2 := execInstrBr s1 (.ADD .x7 .x26 .x7)
  let s3 := execInstrBr s2 (.LD .x28 .x7 (BitVec.ofNat 12 0))
  let s4 := execInstrBr s3 (.BEQ .x28 .x0 (BitVec.ofNat 13 16))
  have p1 : s1.pc = wordPC 288 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 289 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 290 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  have h7_2 : s2.getReg .x7 = BitVec.ofNat 64 (MARK_BUF + 8 * p) := by
    have h7_1 : s1.getReg .x7 = BitVec.ofNat 64 (8 * p) := by
      dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hx6]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 3 % 2 ^ 6 = 3 by norm_num,
          Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.shiftLeft_eq, show 2 ^ 3 = 8 by norm_num,
          Nat.mod_eq_of_lt (by omega : p * 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * p < 2 ^ 64)]; omega
    have h26_1 : s1.getReg .x26 = BitVec.ofNat 64 MARK_BUF := by
      dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x7), hx26]
    dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h26_1, h7_1, ← BitVec.ofNat_add]
  have h28_3 : s3.getReg .x28 = if markOf ordered p then 1 else 0 := by
    dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h7_2, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
    exact hmarks p hp1 hp512
  have hpre4 : ∀ f',
      let rest := checkEvaluation oracle (recordRows (execute cimg f' s4 false))
      checkEvaluation oracle (recordRows (execute cimg (4 + f') s false)) =
        ((rest.1.1.charge 4 0, rest.1.2), rest.2) := fun f' => by
    rw [show 4 + f' = 1 + (1 + (1 + (1 + f'))) by omega,
        eval_record_step_one oracle s s1 _ _ (fetch_frontierHead 2 (by decide) s (by rw [hpc])) (ord_slli s _ _ _),
        eval_record_step_one oracle s1 s2 _ _ (fetch_frontierHead 3 (by decide) s1 (by rw [p1])) (ord_add s1 _ _ _),
        eval_record_step_one oracle s2 s3 _ _ (fetch_frontierHead 4 (by decide) s2 (by rw [p2]))
          (ord_ld s2 _ _ _ (by rw [h7_2, se12_ofNat_lt 0 (by omega), BitVec.add_zero]; exact hp_av.2.1)
                           (by rw [h7_2, se12_ofNat_lt 0 (by omega), BitVec.add_zero]; exact hp_av.2.2)),
        eval_record_step_one oracle s3 s4 _ _ (fetch_frontierHead 5 (by decide) s3 (by rw [p3])) (ord_beq s3 _ _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f' s4 false)) with
    | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, Nat.add_zero, Nat.zero_add, cyc_frontierHead 2 (by decide), cyc_frontierHead 3 (by decide), cyc_frontierHead 4 (by decide), cyc_frontierHead 5 (by decide), Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; try omega
  have hreg4 : ∀ r, r ≠ .x7 → r ≠ .x28 → s4.getReg r = s.getReg r := fun r h7 h28 => by
    have : s4.getReg r = s3.getReg r := by dsimp only [s4, execInstrBr]; split <;> rfl
    rw [this]; dsimp only [s3, s2, s1, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h28, getReg_setReg_ne _ _ _ _ h7]
  have hmem4 : s4.mem = s.mem := by dsimp only [s4, execInstrBr]; split <;> rfl
  by_cases hmp : markOf ordered p = false
  · -- Unmarked node: BEQ taken -> 294 -> JAL -> 330 (5 cycles, 0 calls)
    have hm_eq : m = 0 := by
      dsimp only [m]; unfold countMarkedInternal; split_ifs <;> simp_all
    have hbeq : (s3.getReg .x28 == s3.getReg .x0) = true := beq_iff_eq.mpr (by rw [h28_3, hmp]; rfl)
    have hs4_eq : s4 = s3.setPC (s3.pc + signExtend13 (BitVec.ofNat 13 16)) := by dsimp only [s4, execInstrBr]; exact ite_eq_left hbeq
    have p4 : s4.pc = wordPC 294 := by rw [hs4_eq, pc_setPC, p3, se13_ofNat_lt 16 (by omega)]; exact wordPC_add_words 290 4 (by norm_num)
    let t := execInstrBr s4 (.JAL .x0 (BitVec.ofNat 21 144))
    have ht_pc : t.pc = wordPC 330 := by dsimp only [t, execInstrBr]; rw [pc_setPC, p4]; exact se21_294_to_330
    have ht_mem : t.mem = s.mem := by rw [show t.mem = s4.mem by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg], hmem4]
    have ht_reg : ∀ r, r ≠ .x7 → r ≠ .x28 → t.getReg r = s.getReg r := fun r h7 h28 => by
      have : t.getReg r = s4.getReg r := by dsimp only [t, execInstrBr]; rw [getReg_setPC]; simp [MachineState.setReg, MachineState.getReg]
      rw [this, hreg4 r h7 h28]
    refine ⟨t, [], 5, ht_pc, (ht_reg .x6 (by decide) (by decide)).trans hx6, by simp [hm_eq],
      fun h => absurd h (by simp [hmp]),
      fun q ⟨k, hk⟩ hq512 hmq g hg1 hg2 hsub hmg => by
        have hinc : ∀ j m : Nat, 1 ≤ m → 2 ^ j * (m + 1) - 1 < 512 → inSubtree m (2 ^ j * (m + 1) - 1) := by
          intro j; induction j with
          | zero => intro m _ _; exact ⟨0, by simp⟩
          | succ j ih =>
            intro m hm1 hlt
            have hstep : (2 ^ (j + 1) * (m + 1) - 1) / 2 = 2 ^ j * (m + 1) - 1 := by
              rw [Nat.pow_succ', mul_assoc]; have : 1 ≤ 2 ^ j * (m + 1) := Nat.mul_pos Nat.one_le_two_pow (by omega); omega
            obtain ⟨d, hd⟩ := ih m hm1 (by omega)
            exact ⟨d + 1, by rw [show (2 ^ (j + 1) * (m + 1) - 1) / 2 ^ (d + 1) = ((2 ^ (j + 1) * (m + 1) - 1) / 2) / 2 ^ d by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'], hstep]; exact hd⟩
        have hsub_p : inSubtree p q := by
          have hq_div : q / 2 = 2 ^ k * (p + 1) - 1 := by omega
          obtain ⟨d, hd⟩ := hinc k p hp1 (by omega)
          exact ⟨d + 1, by rw [show q / 2 ^ (d + 1) = (q / 2) / 2 ^ d by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'], hq_div]; exact hd⟩
        obtain ⟨d1, hd1⟩ := hsub_p
        have hmp' : markOf ordered p = true := hd1 ▸ markOf_ancestor ordered q d1 (by omega) hq512 hmq
        exact absurd hmp' (by simp [hmp]),
      fun n h1 h2 => by
        rw [show readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n) from readBuffer_congr t s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht_mem])]
        exact hcan_nodes n h1 h2,
      fun _ _ _ => readBuffer_congr t s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht_mem]),
      fun n h1 h2 => by rw [show t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, ht_mem]]; exact hmarks n h1 h2,
      fun _ _ _ => readBuffer_congr t s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht_mem]),
      fun r _ h7 _ _ h28 _ => ht_reg r h7 h28,
      by
        have hlog_le : Nat.log2 p ≤ 8 :=
          Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (show p < 2 ^ 9 by omega))
        have hpow : 2 ≤ 2 ^ (9 - Nat.log2 p) := by
          have : 2 ^ 1 ≤ 2 ^ (9 - Nat.log2 p) := Nat.pow_le_pow_right (by norm_num) (by omega)
          simpa using this
        omega, fun fuel => ?_⟩
    rw [hm_eq, show 5 + 0 + fuel = 4 + (1 + fuel) by omega, hpre4 _,
        eval_record_step_one oracle s4 t _ _ (fetch_frontierHead 9 (by decide) s4 (by rw [p4])) (ord_jal s4 _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
    | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, cyc_frontierHead 9 (by decide), List.nil_append, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; omega
  · -- Marked node
    have hmp_t : markOf ordered p = true := Bool.eq_true_of_not_eq_false hmp
    have hnb : ¬ ((s3.getReg .x28 == s3.getReg .x0) = true) := by
      rw [beq_iff_eq, h28_3, hmp_t]; show ¬ (1 : Word) = 0; decide
    have hs4_eq : s4 = s3.setPC (s3.pc + 4) := by dsimp only [s4, execInstrBr]; exact ite_eq_right hnb
    have p4 : s4.pc = wordPC 291 := by rw [hs4_eq, pc_setPC, p3, wordPC_add4]
    let s5 := execInstrBr s4 (.BGEU .x6 .x27 (BitVec.ofNat 13 156))
    have hs4_6 : s4.getReg .x6 = BitVec.ofNat 64 p := (hreg4 .x6 (by decide) (by decide)).trans hx6
    have hs4_27 : s4.getReg .x27 = BitVec.ofNat 64 256 := (hreg4 .x27 (by decide) (by decide)).trans hx27
    by_cases hleaf : 256 ≤ p
    · -- d = 8 leaf of frontier walk: BGEU taken -> 330 (5 cycles, 0 calls, Path.done)
      have hm_eq : m = 0 := by dsimp only [m]; unfold countMarkedInternal; split_ifs with hp <;> omega
      have hge_b : (s4.getReg .x6).ult (s4.getReg .x27) = false := by
        rw [hs4_6, hs4_27, BitVec.ult]; simp [Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)]; omega
      have hs5_eq : s5 = s4.setPC (s4.pc + signExtend13 (BitVec.ofNat 13 156)) := by
        dsimp only [s5, execInstrBr]; simp [hge_b]
      have p5 : s5.pc = wordPC 330 := by rw [hs5_eq, pc_setPC, p4, se13_ofNat_lt 156 (by omega)]; exact wordPC_add_words 291 39 (by norm_num)
      have hs5_mem : s5.mem = s.mem := by rw [hs5_eq]; exact hmem4
      have hs5_reg : ∀ r, r ≠ .x7 → r ≠ .x28 → s5.getReg r = s.getReg r := fun r h7 h28 => by
        rw [hs5_eq, getReg_setPC]; exact hreg4 r h7 h28
      have hlog : Nat.log2 p = 8 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (show p < 2 ^ 9 by omega)))
          ((Nat.le_log2 (by omega)).mpr (show 2 ^ 8 ≤ p by omega))
      refine ⟨s5, [], 5, p5, (hs5_reg .x6 (by decide) (by decide)).trans hx6, by simp [hm_eq],
        fun _ g hg1 hg2 ⟨d, hd⟩ _ => by
          have hg_eq : g = p := by
            cases d with
            | zero => simpa using hd
            | succ d' =>
              have hle : g / 2 ^ (d' + 1) ≤ g / 2 := by
                rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
                exact Nat.div_le_self (g / 2) (2 ^ d')
              omega
          subst hg_eq; rw [hlog, Nat.sub_self]
          have heq_buf : readBuf32 s5 (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g) :=
            readBuffer_congr s5 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs5_mem])
          rw [heq_buf]; exact Rows.Path.done _ _ _,
        fun _ ⟨k, hk⟩ hq512 _ _ _ _ _ _ => by
          have : p + 1 ≤ 2 ^ k * (p + 1) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
          omega,
        fun n h1 h2 => by
          rw [show readBuf32 s5 (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n) from readBuffer_congr s5 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs5_mem])]
          exact hcan_nodes n h1 h2,
        fun _ _ _ => readBuffer_congr s5 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs5_mem]),
        fun n h1 h2 => by rw [show s5.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, hs5_mem]]; exact hmarks n h1 h2,
        fun _ _ _ => readBuffer_congr s5 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs5_mem]),
        fun r _ h7 _ _ h28 _ => hs5_reg r h7 h28,
        by rw [hlog]; norm_num, fun fuel => ?_⟩
      rw [hm_eq, show 5 + 0 + fuel = 4 + (1 + fuel) by omega, hpre4 _,
          eval_record_step_one oracle s4 s5 _ _ (fetch_frontierHead 6 (by decide) s4 (by rw [p4])) (ord_bgeu s4 _ _ _)]
      cases hres : checkEvaluation oracle (recordRows (execute cimg fuel s5 false)) with
      | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, cyc_frontierHead 6 (by decide), List.nil_append, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; omega
    · -- Internal marked node `1 ≤ p < 256`: descend 2p, step to 2p+1, descend 2p+1, narrow_step_339!
      have hp256 : p < 256 := by omega
      have h0 : p ≠ 0 := by omega
      have hm_eq : m = 1 + countMarkedInternal ordered (2 * p) + countMarkedInternal ordered (2 * p + 1) := by
        dsimp only [m]
        rw [countMarkedInternal]
        rw [dif_pos hp256, if_neg h0, if_pos hmp_t]
      have hge_f : (s4.getReg .x6).ult (s4.getReg .x27) = true := by
        rw [hs4_6, hs4_27, BitVec.ult]; simp [Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)]; omega
      have hs5_eq : s5 = s4.setPC (s4.pc + 4) := by dsimp only [s5, execInstrBr]; simp [hge_f]
      have p5 : s5.pc = wordPC 292 := by rw [hs5_eq, pc_setPC, p4, wordPC_add4]
      let s6 := execInstrBr s5 (.SLLI .x6 .x6 (BitVec.ofNat 6 1))
      let s7 := execInstrBr s6 (.JAL .x0 (BitVec.ofNat 21 2097128))
      have p6 : s6.pc = wordPC 293 := by dsimp only [s6, execInstrBr]; rw [pc_setPC, p5, wordPC_add4]
      have p7 : s7.pc = wordPC 287 := by dsimp only [s7, execInstrBr]; rw [pc_setPC, p6]; exact se21_293_to_287
      have hs7_6 : s7.getReg .x6 = BitVec.ofNat 64 (2 * p) := by
        have h6_6 : s6.getReg .x6 = BitVec.ofNat 64 (2 * p) := by
          dsimp only [s6, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), hs5_eq, getReg_setPC, hs4_6]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 1 % 2 ^ 6 = 1 by norm_num,
              Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.shiftLeft_eq, show 2 ^ 1 = 2 by norm_num,
              Nat.mod_eq_of_lt (by omega : p * 2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * p < 2 ^ 64)]; omega
        have : s7.getReg .x6 = s6.getReg .x6 := by
          dsimp only [s7, execInstrBr]; rw [getReg_setPC]; simp [MachineState.setReg, MachineState.getReg]
        exact this.trans h6_6
      have hs7_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → s7.getReg r = s.getReg r := fun r h6 h7 h28 => by
        have h0 : ∀ (st : MachineState) v, (st.setReg .x0 v).getReg r = st.getReg r := fun st v => by simp [MachineState.setReg, MachineState.getReg]
        dsimp only [s7, s6, execInstrBr]; rw [getReg_setPC, h0, getReg_setPC, getReg_setReg_ne _ _ _ _ h6, hs5_eq, getReg_setPC, hreg4 r h7 h28]
      have hs7_mem : s7.mem = s.mem := by dsimp only [s7, s6, execInstrBr]; rw [mem_setPC, mem_setReg, mem_setPC, mem_setReg, hs5_eq]; exact hmem4
      have hdisj_lr : ∀ n, inSubtree (2 * p) n → ¬ inSubtree (2 * p + 1) n := by
        rintro n ⟨d1, hd1⟩ ⟨d2, hd2⟩
        have hord : d1 = d2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : n / 2 ^ d2 ≤ (n / 2 ^ d1) / 2 := by
              rw [show d2 = d1 + (1 + (d2 - d1 - 1)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one,
                  ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
            omega
          · have : n / 2 ^ d1 ≤ (n / 2 ^ d2) / 2 := by
              rw [show d1 = d2 + (1 + (d1 - d2 - 1)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one,
                  ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
            omega
        subst hord; omega
      have hlog_l : Nat.log2 (2 * p) = Nat.log2 p + 1 := by
        have := Nat.log2_two_mul (by omega : p ≠ 0); simpa [Nat.add_comm] using this
      have hlog_r : Nat.log2 (2 * p + 1) = Nat.log2 p + 1 := by
        have hge : 2 ^ (Nat.log2 p + 1) ≤ 2 * p + 1 := by
          have := Nat.log2_self_le (by omega : p ≠ 0); rw [Nat.pow_succ]; omega
        have hlt : 2 * p + 1 < 2 ^ (Nat.log2 p + 2) := by
          have := Nat.lt_log2_self (n := p); rw [Nat.pow_succ, Nat.pow_succ]; omega
        exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr hlt)) ((Nat.le_log2 (by omega)).mpr hge)
      have hlog_lt : Nat.log2 p < 8 := (Nat.log2_lt (by omega)).mpr (show p < 2 ^ 8 by omega)
      -- Recursive call 1: left child `2 * p`
      -- (We use `c_l`, `c_r`, and `narrow_step_339`!)
      -- Actually compose with existential `fuel_l`/`fuel_r` by rewriting `checkEvaluation` directly!
      -- Step 330..333, 342..343 (6 cycles): `2*p` -> `2*p + 1` at `wordPC 287`
      have hstep_to_r : ∀ (u : MachineState),
          u.pc = wordPC 330 → u.getReg .x6 = BitVec.ofNat 64 (2 * p) →
          ∃ v : MachineState, v.pc = wordPC 287 ∧ v.getReg .x6 = BitVec.ofNat 64 (2 * p + 1) ∧
            v.mem = u.mem ∧ (∀ r, r ≠ .x6 → r ≠ .x7 → v.getReg r = u.getReg r) ∧
            (∀ f',
              let rest := checkEvaluation oracle (recordRows (execute cimg f' v false))
              checkEvaluation oracle (recordRows (execute cimg (6 + f') u false)) =
                ((rest.1.1.charge 6 0, rest.1.2), rest.2)) := fun u upc ux6 => by
        let v1 := execInstrBr u (.ADDI .x7 .x0 (BitVec.ofNat 12 1))
        let v2 := execInstrBr v1 (.BEQ .x6 .x7 (BitVec.ofNat 13 52))
        let v3 := execInstrBr v2 (.ANDI .x7 .x6 (BitVec.ofNat 12 1))
        let v4 := execInstrBr v3 (.BEQ .x7 .x0 (BitVec.ofNat 13 36))
        let v5 := execInstrBr v4 (.ADDI .x6 .x6 (BitVec.ofNat 12 1))
        let v6 := execInstrBr v5 (.JAL .x0 (BitVec.ofNat 21 2096928))
        have hv1_pc : v1.pc = wordPC 331 := by dsimp only [v1, execInstrBr]; rw [pc_setPC, upc, wordPC_add4]
        have hv1_7 : v1.getReg .x7 = 1 := by dsimp only [v1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
        have hv1_6 : v1.getReg .x6 = BitVec.ofNat 64 (2 * p) := by dsimp only [v1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), ux6]
        have hne1 : ¬ ((v1.getReg .x6 == v1.getReg .x7) = true) := by
          rw [beq_iff_eq, hv1_6, hv1_7]; intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * p < 2 ^ 64)] at this; change 2 * p = 1 at this; omega
        have hv2_eq : v2 = v1.setPC (v1.pc + 4) := by dsimp only [v2, execInstrBr]; exact ite_eq_right hne1
        have hv2_pc : v2.pc = wordPC 332 := by rw [hv2_eq, pc_setPC, hv1_pc, wordPC_add4]
        have hv3_pc : v3.pc = wordPC 333 := by dsimp only [v3, execInstrBr]; rw [pc_setPC, hv2_pc, wordPC_add4]
        have hv3_7 : v3.getReg .x7 = 0 := by
          dsimp only [v3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hv2_eq, getReg_setPC, hv1_6, se12_ofNat_lt 1 (by omega)]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * p < 2 ^ 64), show (1#64).toNat = 1 by rfl, show (1 : Nat) = 2 ^ 1 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, show (0 : Word).toNat = 0 from rfl]; omega
        have heq0 : (v3.getReg .x7 == v3.getReg .x0) = true := beq_iff_eq.mpr hv3_7
        have hv4_eq : v4 = v3.setPC (v3.pc + signExtend13 (BitVec.ofNat 13 36)) := by dsimp only [v4, execInstrBr]; exact ite_eq_left heq0
        have hv4_pc : v4.pc = wordPC 342 := by rw [hv4_eq, pc_setPC, hv3_pc, se13_ofNat_lt 36 (by omega)]; exact wordPC_add_words 333 9 (by norm_num)
        have hv5_pc : v5.pc = wordPC 343 := by dsimp only [v5, execInstrBr]; rw [pc_setPC, hv4_pc, wordPC_add4]
        have hv6_pc : v6.pc = wordPC 287 := by dsimp only [v6, execInstrBr]; rw [pc_setPC, hv5_pc]; exact se21_343_to_287
        have hv6_6 : v6.getReg .x6 = BitVec.ofNat 64 (2 * p + 1) := by
          have : v6.getReg .x6 = v5.getReg .x6 := by dsimp only [v6, execInstrBr]; rw [getReg_setPC]; simp [MachineState.setReg, MachineState.getReg]
          rw [this]; dsimp only [v5, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), hv4_eq, getReg_setPC]
          dsimp only [v3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), hv2_eq, getReg_setPC, hv1_6, se12_ofNat_lt 1 (by omega), ← BitVec.ofNat_add]
        have hv6_mem : v6.mem = u.mem := by
          dsimp only [v6, v5, execInstrBr]; rw [mem_setPC, mem_setReg, mem_setPC, mem_setReg, hv4_eq, mem_setPC]
          dsimp only [v3, execInstrBr]; rw [mem_setPC, mem_setReg, hv2_eq, mem_setPC]; rfl
        have hv6_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → v6.getReg r = u.getReg r := fun r h6 h7 => by
          have h0 : ∀ (st : MachineState) v, (st.setReg .x0 v).getReg r = st.getReg r := fun st v => by simp [MachineState.setReg, MachineState.getReg]
          dsimp only [v6, v5, execInstrBr]; rw [getReg_setPC, h0]
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6, hv4_eq, getReg_setPC]
          dsimp only [v3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7, hv2_eq, getReg_setPC]
          dsimp only [v1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
        refine ⟨v6, hv6_pc, hv6_6, hv6_mem, hv6_reg, fun f' => ?_⟩
        rw [show 6 + f' = 1 + (1 + (1 + (1 + (1 + (1 + f'))))) by omega,
            eval_record_step_one oracle u v1 _ _ (fetch_frontierTail 0 (by decide) u (by rw [upc])) (ord_addi u _ _ _),
            eval_record_step_one oracle v1 v2 _ _ (fetch_frontierTail 1 (by decide) v1 (by rw [hv1_pc])) (ord_beq v1 _ _ _),
            eval_record_step_one oracle v2 v3 _ _ (fetch_frontierTail 2 (by decide) v2 (by rw [hv2_pc])) (ord_andi v2 _ _ _),
            eval_record_step_one oracle v3 v4 _ _ (fetch_frontierTail 3 (by decide) v3 (by rw [hv3_pc])) (ord_beq v3 _ _ _),
            eval_record_step_one oracle v4 v5 _ _ (fetch_frontierTail 12 (by decide) v4 (by rw [hv4_pc])) (ord_addi v4 _ _ _),
            eval_record_step_one oracle v5 v6 _ _ (fetch_frontierTail 13 (by decide) v5 (by rw [hv5_pc])) (ord_jal v5 _ _)]
        cases hres : checkEvaluation oracle (recordRows (execute cimg f' v6 false)) with
        | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, Nat.add_zero, Nat.zero_add, cyc_frontierTail 0 (by decide), cyc_frontierTail 1 (by decide), cyc_frontierTail 2 (by decide), cyc_frontierTail 3 (by decide), cyc_frontierTail 12 (by decide), cyc_frontierTail 13 (by decide), Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; try omega
      -- Step 330..333 (4 cycles) for odd child `2 * p + 1` -> `334`
      have hstep_to_ec : ∀ (u : MachineState),
          u.pc = wordPC 330 → u.getReg .x6 = BitVec.ofNat 64 (2 * p + 1) →
          ∃ v : MachineState, v.pc = wordPC 334 ∧ v.getReg .x6 = BitVec.ofNat 64 (2 * p + 1) ∧
            v.mem = u.mem ∧ (∀ r, r ≠ .x7 → v.getReg r = u.getReg r) ∧
            (∀ f',
              let rest := checkEvaluation oracle (recordRows (execute cimg f' v false))
              checkEvaluation oracle (recordRows (execute cimg (4 + f') u false)) =
                ((rest.1.1.charge 4 0, rest.1.2), rest.2)) := fun u upc ux6 => by
        let v1 := execInstrBr u (.ADDI .x7 .x0 (BitVec.ofNat 12 1))
        let v2 := execInstrBr v1 (.BEQ .x6 .x7 (BitVec.ofNat 13 52))
        let v3 := execInstrBr v2 (.ANDI .x7 .x6 (BitVec.ofNat 12 1))
        let v4 := execInstrBr v3 (.BEQ .x7 .x0 (BitVec.ofNat 13 36))
        have hv1_pc : v1.pc = wordPC 331 := by dsimp only [v1, execInstrBr]; rw [pc_setPC, upc, wordPC_add4]
        have hv1_7 : v1.getReg .x7 = 1 := by dsimp only [v1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
        have hv1_6 : v1.getReg .x6 = BitVec.ofNat 64 (2 * p + 1) := by dsimp only [v1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), ux6]
        have hne1 : ¬ ((v1.getReg .x6 == v1.getReg .x7) = true) := by
          rw [beq_iff_eq, hv1_6, hv1_7]; intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * p + 1 < 2 ^ 64)] at this; change 2 * p + 1 = 1 at this; omega
        have hv2_eq : v2 = v1.setPC (v1.pc + 4) := by dsimp only [v2, execInstrBr]; exact ite_eq_right hne1
        have hv2_pc : v2.pc = wordPC 332 := by rw [hv2_eq, pc_setPC, hv1_pc, wordPC_add4]
        have hv3_pc : v3.pc = wordPC 333 := by dsimp only [v3, execInstrBr]; rw [pc_setPC, hv2_pc, wordPC_add4]
        have hv3_7 : v3.getReg .x7 = 1 := by
          dsimp only [v3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hv2_eq, getReg_setPC, hv1_6, se12_ofNat_lt 1 (by omega)]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * p + 1 < 2 ^ 64), show (1#64).toNat = 1 by rfl, show (1 : Nat) = 2 ^ 1 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, show (1 : Word).toNat = 1 by rfl]; omega
        have hne0 : ¬ ((v3.getReg .x7 == v3.getReg .x0) = true) := by
          rw [beq_iff_eq, hv3_7]; show ¬ (1 : Word) = 0; decide
        have hv4_eq : v4 = v3.setPC (v3.pc + 4) := by dsimp only [v4, execInstrBr]; exact ite_eq_right hne0
        have hv4_pc : v4.pc = wordPC 334 := by rw [hv4_eq, pc_setPC, hv3_pc, wordPC_add4]
        have hv4_mem : v4.mem = u.mem := by rw [hv4_eq, mem_setPC]; dsimp only [v3, execInstrBr]; rw [mem_setPC, mem_setReg, hv2_eq, mem_setPC]; rfl
        have hv4_reg : ∀ r, r ≠ .x7 → v4.getReg r = u.getReg r := fun r h7 => by
          rw [hv4_eq, getReg_setPC]; dsimp only [v3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7, hv2_eq, getReg_setPC]
          dsimp only [v1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
        refine ⟨v4, hv4_pc, (hv4_reg .x6 (by decide)).trans ux6, hv4_mem, hv4_reg, fun f' => ?_⟩
        rw [show 4 + f' = 1 + (1 + (1 + (1 + f'))) by omega,
            eval_record_step_one oracle u v1 _ _ (fetch_frontierTail 0 (by decide) u (by rw [upc])) (ord_addi u _ _ _),
            eval_record_step_one oracle v1 v2 _ _ (fetch_frontierTail 1 (by decide) v1 (by rw [hv1_pc])) (ord_beq v1 _ _ _),
            eval_record_step_one oracle v2 v3 _ _ (fetch_frontierTail 2 (by decide) v2 (by rw [hv2_pc])) (ord_andi v2 _ _ _),
            eval_record_step_one oracle v3 v4 _ _ (fetch_frontierTail 3 (by decide) v3 (by rw [hv3_pc])) (ord_beq v3 _ _ _)]
        cases hres : checkEvaluation oracle (recordRows (execute cimg f' v4 false)) with
        | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, Nat.add_zero, Nat.zero_add, cyc_frontierTail 0 (by decide), cyc_frontierTail 1 (by decide), cyc_frontierTail 2 (by decide), cyc_frontierTail 3 (by decide), Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; try omega
      -- Chain s -> s7 (7) -> tl (cl) -> r0 (6) -> tr (cr) -> ec (4) -> t (13) using exact `∀ fuel`!
      have hmarks7 : ∀ n, 1 ≤ n → n < 512 → s7.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0 :=
        fun n h1 h2 => by rw [show s7.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, hs7_mem]]; exact hmarks n h1 h2
      have hcan7 : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s7 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 :=
        fun n h1 h2 => by
          rw [show readBuf32 s7 (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n) from readBuffer_congr s7 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs7_mem])]
          exact hcan_nodes n h1 h2
      obtain ⟨tl, rows_l, cl, htl_pc, htl_6, hrl_len, htl_paths, _, htl_can, htl_fr, htl_mk, htl_out_fr, htl_reg, hcl_le, htl_run⟩ :=
        frontier_subtree_run oracle ordered s7 (2 * p) (by omega) (by omega) p7
          ((hs7_reg .x5 (by decide) (by decide) (by decide)).trans hx5) hs7_6
          ((hs7_reg .x11 (by decide) (by decide) (by decide)).trans hx11)
          ((hs7_reg .x13 (by decide) (by decide) (by decide)).trans hx13)
          ((hs7_reg .x25 (by decide) (by decide) (by decide)).trans hx25)
          ((hs7_reg .x26 (by decide) (by decide) (by decide)).trans hx26)
          ((hs7_reg .x27 (by decide) (by decide) (by decide)).trans hx27)
          hmarks7 hmark_parent hcan7
      obtain ⟨r0, hr0_pc, hr0_6, hr0_mem, hr0_reg, hr0_run⟩ := hstep_to_r tl htl_pc htl_6
      have hmarks_r0 : ∀ n, 1 ≤ n → n < 512 → r0.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0 :=
        fun n h1 h2 => by rw [show r0.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = tl.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, hr0_mem]]; exact htl_mk n h1 h2
      have hcan_r0 : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 r0 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 :=
        fun n h1 h2 => by
          rw [show readBuf32 r0 (NODE_BUF + 32 * n) = readBuf32 tl (NODE_BUF + 32 * n) from readBuffer_congr r0 tl _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hr0_mem])]
          exact htl_can n h1 h2
      obtain ⟨tr, rows_r, cr, htr_pc, htr_6, hrr_len, htr_paths, htr_qpaths, htr_can, htr_fr, htr_mk, htr_out_fr, htr_reg, hcr_le, htr_run⟩ :=
        frontier_subtree_run oracle ordered r0 (2 * p + 1) (by omega) (by omega) hr0_pc
          ((hr0_reg .x5 (by decide) (by decide)).trans ((htl_reg .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hs7_reg .x5 (by decide) (by decide) (by decide)).trans hx5)))
          hr0_6
          ((hr0_reg .x11 (by decide) (by decide)).trans ((htl_reg .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hs7_reg .x11 (by decide) (by decide) (by decide)).trans hx11)))
          ((hr0_reg .x13 (by decide) (by decide)).trans ((htl_reg .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hs7_reg .x13 (by decide) (by decide) (by decide)).trans hx13)))
          ((hr0_reg .x25 (by decide) (by decide)).trans ((htl_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hs7_reg .x25 (by decide) (by decide) (by decide)).trans hx25)))
          ((hr0_reg .x26 (by decide) (by decide)).trans ((htl_reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hs7_reg .x26 (by decide) (by decide) (by decide)).trans hx26)))
          ((hr0_reg .x27 (by decide) (by decide)).trans ((htl_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hs7_reg .x27 (by decide) (by decide) (by decide)).trans hx27)))
          hmarks_r0 hmark_parent hcan_r0
      obtain ⟨ec, hec_pc, hec_6, hec_mem, hec_reg, hec_run⟩ := hstep_to_ec tr htr_pc htr_6
      have hreg_ec : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x31 → ec.getReg r = s.getReg r :=
        fun r h6 h7 h10 h12 h28 h31 =>
          (hec_reg r h7).trans ((htr_reg r h6 h7 h10 h12 h28 h31).trans
            ((hr0_reg r h6 h7).trans ((htl_reg r h6 h7 h10 h12 h28 h31).trans (hs7_reg r h6 h7 h28))))
      have hcan_ec : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 ec (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 :=
        fun n h1 h2 => by
          rw [show readBuf32 ec (NODE_BUF + 32 * n) = readBuf32 tr (NODE_BUF + 32 * n) from readBuffer_congr ec tr _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hec_mem])]
          exact htr_can n h1 h2
      obtain ⟨t, ht_pc, ht_6, ht_out, hstep_l, hstep_r, ht_canon, ht_fr, ht_mk, ht_out_fr, ht_reg, ht_run⟩ :=
        narrow_step_339 oracle ec p hp1 hp256 hec_pc
          ((hreg_ec .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5)
          hec_6
          ((hreg_ec .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
          ((hreg_ec .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
          ((hreg_ec .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25)
          (hcan_ec)
      let row := PublicRow.compression
        (pathPair (2 * p) (readBuf32 ec (NODE_BUF + 32 * (2 * p))) (readBuf32 ec (NODE_BUF + 32 * (2 * p + 1))))
        (oracle.compression (pathPair (2 * p) (readBuf32 ec (NODE_BUF + 32 * (2 * p))) (readBuf32 ec (NODE_BUF + 32 * (2 * p + 1)))))
      have hmarks_t : ∀ n, 1 ≤ n → n < 512 →
          t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0 := by
        intro n h1 h2; rw [ht_mk n h1 h2, show ec.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = tr.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, hec_mem]]
        exact htr_mk n h1 h2
      have hcan_t : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 t (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 := by
        intro n h1 h2
        by_cases hnp : n = p
        · subst hnp; rw [ht_out]; exact canonical_tag_zero ht_canon
        · rw [ht_fr n h2 hnp]; exact hcan_ec n h1 h2
      have hcyc_le : 7 + cl + 6 + cr + 4 + 12 ≤ 30 * (2 ^ (9 - Nat.log2 p) - 1) := by
        rw [hlog_l] at hcl_le
        rw [hlog_r] at hcr_le
        have hlog_le : Nat.log2 p ≤ 7 :=
          Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (show p < 2 ^ 8 by omega))
        have heq_sub : 9 - (Nat.log2 p + 1) = 8 - Nat.log2 p := by omega
        rw [heq_sub] at hcl_le hcr_le
        have heq_pow : 2 ^ (9 - Nat.log2 p) = 2 * 2 ^ (8 - Nat.log2 p) := by
          rw [show 9 - Nat.log2 p = (8 - Nat.log2 p) + 1 by omega, Nat.pow_succ]; omega
        have hpos : 1 ≤ 2 ^ (8 - Nat.log2 p) := Nat.one_le_pow _ _ (by norm_num)
        rw [heq_pow]; omega
      have hgrade_narrow : grade (14 + (8 - (Nat.log2 p + 1)) + 1) = .narrow := by
        unfold grade; rw [dif_neg (by omega)]
      refine ⟨t, rows_l ++ rows_r ++ [row], 7 + cl + 6 + cr + 4 + 12, ht_pc, ht_6,
        by simp [hrl_len, hrr_len, hm_eq]; omega, ?_, ?_, hcan_t, ?_, hmarks_t, ?_, ?_, hcyc_le, ?_⟩
      · intro _ g hg1 hg2 hsub hmg
        have hlen_eq : 8 - Nat.log2 p = (8 - (Nat.log2 p + 1)) + 1 := by omega
        rw [hlen_eq]
        have hstep_split : inSubtree (2 * p) g ∨ inSubtree (2 * p + 1) g := by
          obtain ⟨d, hd⟩ := hsub
          cases d with
          | zero => simp at hd; omega
          | succ d' =>
            have hdiv : (g / 2 ^ d') / 2 = p := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; exact hd
            by_cases hev : (g / 2 ^ d') % 2 = 0
            · left; exact ⟨d', by omega⟩
            · right; exact ⟨d', by omega⟩
        have h_g7 : readBuf32 s7 (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g) :=
          readBuffer_congr s7 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs7_mem])
        rcases hstep_split with hl | hr
        · obtain ⟨dl, hdl⟩ := hl
          have hml_t : markOf ordered (2 * p) = true := hdl ▸ markOf_ancestor ordered g dl (by omega) hg2 hmg
          have h_nleft : readBuf32 ec (NODE_BUF + 32 * (2 * p)) = readBuf32 tl (NODE_BUF + 32 * (2 * p)) := by
            rw [show readBuf32 ec _ = readBuf32 tr _ from readBuffer_congr ec tr _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hec_mem]),
                htr_fr (2 * p) (by omega) (fun ⟨h1, _⟩ => hdisj_lr (2 * p) (inSubtree_self _) h1),
                show readBuf32 r0 _ = readBuf32 tl _ from readBuffer_congr r0 tl _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hr0_mem])]
          have hpl := htl_paths hml_t g hg1 hg2 ⟨dl, hdl⟩ hmg
          rw [h_g7, hlog_l] at hpl
          have hpl' : Rows.Path (GradedStep (rows_l ++ rows_r ++ [row])) g 14 (8 - (Nat.log2 p + 1)) (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 ec (NODE_BUF + 32 * (2 * p))) := by
            rw [h_nleft]; exact Path.mono_step (fun _ _ _ _ => gradedStep_mono (fun v hv => by simp [hv])) hpl
          have hdl_eq : dl = 8 - (Nat.log2 p + 1) := by
            have hlog_g : Nat.log2 g = 8 :=
              le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (show g < 2 ^ 9 by omega)))
                ((Nat.le_log2 (by omega)).mpr (show 2 ^ 8 ≤ g by omega))
            have hsub_log : Nat.log2 (g / 2 ^ dl) = 8 - dl := by
              have h1 : 2 ^ (8 - dl) ≤ g / 2 ^ dl := by
                have := Nat.log2_self_le (by omega : g ≠ 0); rw [hlog_g] at this
                have hdl8 : dl ≤ 8 := by by_contra hgt; have : g < 2 ^ dl := lt_of_lt_of_le (show g < 2 ^ 9 by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)); rw [Nat.div_eq_of_lt this] at hdl; omega
                rw [show 2 ^ 8 = 2 ^ (8 - dl) * 2 ^ dl by rw [← Nat.pow_add]; congr 1; omega] at this
                exact (Nat.le_div_iff_mul_le (by positivity)).mpr this
              have h2 : g / 2 ^ dl < 2 ^ (8 - dl + 1) := by
                have hdl8 : dl ≤ 8 := by by_contra hgt; have : g < 2 ^ dl := lt_of_lt_of_le (show g < 2 ^ 9 by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)); rw [Nat.div_eq_of_lt this] at hdl; omega
                exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show dl + (8 - dl + 1) = 9 by omega]; omega)
              exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr h2)) ((Nat.le_log2 (by omega)).mpr h1)
            rw [hdl, hlog_l] at hsub_log; omega
          have hlast : GradedStep (rows_l ++ rows_r ++ [row]) (g / 2 ^ (8 - (Nat.log2 p + 1))) (14 + (8 - (Nat.log2 p + 1))) (readBuf32 ec (NODE_BUF + 32 * (2 * p))) (readBuf32 t (NODE_BUF + 32 * p)) := by
            have hg_eq : g / 2 ^ (8 - (Nat.log2 p + 1)) = 2 * p := by rw [← hdl_eq, hdl]
            rw [hg_eq, ht_out]
            unfold GradedStep; rw [hgrade_narrow]
            exact stepAt_mono (fun v hv => List.mem_append_right _ hv) hstep_l
          exact Path.snoc hpl' hlast
        · obtain ⟨dr, hdr⟩ := hr
          have hmr_t : markOf ordered (2 * p + 1) = true := hdr ▸ markOf_ancestor ordered g dr (by omega) hg2 hmg
          have h_g0 : readBuf32 r0 (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g) := by
            rw [show readBuf32 r0 _ = readBuf32 tl _ from readBuffer_congr r0 tl _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hr0_mem]),
                htl_fr g (by omega) (fun ⟨h1, _⟩ => by omega), h_g7]
          have h_nright : readBuf32 ec (NODE_BUF + 32 * (2 * p + 1)) = readBuf32 tr (NODE_BUF + 32 * (2 * p + 1)) :=
            readBuffer_congr ec tr _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hec_mem])
          have hpr := htr_paths hmr_t g hg1 hg2 ⟨dr, hdr⟩ hmg
          rw [h_g0, hlog_r] at hpr
          have hpr' : Rows.Path (GradedStep (rows_l ++ rows_r ++ [row])) g 14 (8 - (Nat.log2 p + 1)) (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 ec (NODE_BUF + 32 * (2 * p + 1))) := by
            rw [h_nright]; exact Path.mono_step (fun _ _ _ _ => gradedStep_mono (fun v hv => by simp [hv])) hpr
          have hdr_eq : dr = 8 - (Nat.log2 p + 1) := by
            have hlog_g : Nat.log2 g = 8 :=
              le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (show g < 2 ^ 9 by omega)))
                ((Nat.le_log2 (by omega)).mpr (show 2 ^ 8 ≤ g by omega))
            have hsub_log : Nat.log2 (g / 2 ^ dr) = 8 - dr := by
              have hdr8 : dr ≤ 8 := by by_contra hgt; have : g < 2 ^ dr := lt_of_lt_of_le (show g < 2 ^ 9 by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)); rw [Nat.div_eq_of_lt this] at hdr; omega
              have h1 : 2 ^ (8 - dr) ≤ g / 2 ^ dr := by
                have := Nat.log2_self_le (by omega : g ≠ 0); rw [hlog_g] at this
                rw [show 2 ^ 8 = 2 ^ (8 - dr) * 2 ^ dr by rw [← Nat.pow_add]; congr 1; omega] at this
                exact (Nat.le_div_iff_mul_le (by positivity)).mpr this
              have h2 : g / 2 ^ dr < 2 ^ (8 - dr + 1) :=
                Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show dr + (8 - dr + 1) = 9 by omega]; omega)
              exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr h2)) ((Nat.le_log2 (by omega)).mpr h1)
            rw [hdr, hlog_r] at hsub_log; omega
          have hlast : GradedStep (rows_l ++ rows_r ++ [row]) (g / 2 ^ (8 - (Nat.log2 p + 1))) (14 + (8 - (Nat.log2 p + 1))) (readBuf32 ec (NODE_BUF + 32 * (2 * p + 1))) (readBuf32 t (NODE_BUF + 32 * p)) := by
            have hg_eq : g / 2 ^ (8 - (Nat.log2 p + 1)) = 2 * p + 1 := by rw [← hdr_eq, hdr]
            rw [hg_eq, ht_out]
            unfold GradedStep; rw [hgrade_narrow]
            exact stepAt_mono (fun v hv => List.mem_append_right _ hv) hstep_r
          exact Path.snoc hpr' hlast
      · intro q ⟨k, hk⟩ hq512 hmq g hg1 hg2 hsub hmg
        have h_g7 : readBuf32 s7 (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g) :=
          readBuffer_congr s7 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs7_mem])
        cases k with
        | zero =>
          have hq_eq : q = 2 * p := by simp at hk; omega
          subst hq_eq
          have hpl := htl_paths hmq g hg1 hg2 hsub hmg
          rw [h_g7] at hpl
          have hq_fr : readBuf32 t (NODE_BUF + 32 * (2 * p)) = readBuf32 tl (NODE_BUF + 32 * (2 * p)) := by
            rw [ht_fr (2 * p) (by omega) (by omega),
                show readBuf32 ec _ = readBuf32 tr _ from readBuffer_congr ec tr _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hec_mem]),
                htr_fr (2 * p) (by omega) (fun ⟨h1, _⟩ => hdisj_lr (2 * p) (inSubtree_self _) h1),
                show readBuf32 r0 _ = readBuf32 tl _ from readBuffer_congr r0 tl _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hr0_mem])]
          rw [hq_fr]
          exact Path.mono_step (fun _ _ _ _ => gradedStep_mono (fun v hv => by simp [hv])) hpl
        | succ j =>
          have hq_eq : q = 2 * (2 ^ j * ((2 * p + 1) + 1) - 1) := by
            rw [hk, Nat.pow_succ']; ring_nf
          have hpr := htr_qpaths q ⟨j, hq_eq⟩ hq512 hmq g hg1 hg2 hsub hmg
          have h_g0 : readBuf32 r0 (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g) := by
            rw [show readBuf32 r0 _ = readBuf32 tl _ from readBuffer_congr r0 tl _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hr0_mem]),
                htl_fr g (by omega) (fun ⟨_, h2⟩ => by omega), h_g7]
          have hqp_ne : q ≠ p := by
            have : (2 * p + 1) + 1 ≤ 2 ^ j * ((2 * p + 1) + 1) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
            omega
          have hq_fr : readBuf32 t (NODE_BUF + 32 * q) = readBuf32 tr (NODE_BUF + 32 * q) := by
            rw [ht_fr q hq512 hqp_ne,
                show readBuf32 ec _ = readBuf32 tr _ from readBuffer_congr ec tr _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hec_mem])]
          rw [h_g0] at hpr; rw [hq_fr]
          exact Path.mono_step (fun _ _ _ _ => gradedStep_mono (fun v hv => by simp [hv])) hpr
      · intro n hn hnot
        have hnp : n ≠ p := fun heq => hnot ⟨heq ▸ inSubtree_self p, heq ▸ hp256⟩
        have hnl : ¬ (inSubtree (2 * p) n ∧ n < 256) := fun ⟨h1, h2⟩ => hnot ⟨inSubtree_child (Or.inl h1), h2⟩
        have hnr : ¬ (inSubtree (2 * p + 1) n ∧ n < 256) := fun ⟨h1, h2⟩ => hnot ⟨inSubtree_child (Or.inr h1), h2⟩
        rw [ht_fr n hn hnp,
            show readBuf32 ec _ = readBuf32 tr _ from readBuffer_congr ec tr _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hec_mem]),
            htr_fr n hn hnr,
            show readBuf32 r0 _ = readBuf32 tl _ from readBuffer_congr r0 tl _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hr0_mem]),
            htl_fr n hn hnl,
            show readBuf32 s7 _ = readBuf32 s _ from readBuffer_congr s7 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs7_mem])]
      · intro addr hout hfit
        rw [ht_out_fr addr hout hfit,
            show readBuf32 ec addr = readBuf32 tr addr from readBuffer_congr ec tr _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hec_mem]),
            htr_out_fr addr hout hfit,
            show readBuf32 r0 addr = readBuf32 tl addr from readBuffer_congr r0 tl _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hr0_mem]),
            htl_out_fr addr hout hfit,
            show readBuf32 s7 addr = readBuf32 s addr from readBuffer_congr s7 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs7_mem])]
      · intro r h6 h7 h10 h12 h28 h31
        exact (ht_reg r h6 h10 h12 h31).trans (hreg_ec r h6 h7 h10 h12 h28 h31)
      · intro fuel
        have hstep_s7 : ∀ f',
            let rest := checkEvaluation oracle (recordRows (execute cimg f' s7 false))
            checkEvaluation oracle (recordRows (execute cimg (7 + f') s false)) =
              ((rest.1.1.charge 7 0, rest.1.2), rest.2) := fun f' => by
          rw [show 7 + f' = 4 + (1 + (1 + (1 + f'))) by omega,
              hpre4 _,
              eval_record_step_one oracle s4 s5 _ _ (fetch_frontierHead 6 (by decide) s4 (by rw [p4])) (ord_bgeu s4 _ _ _),
              eval_record_step_one oracle s5 s6 _ _ (fetch_frontierHead 7 (by decide) s5 (by rw [p5])) (ord_slli s5 _ _ _),
              eval_record_step_one oracle s6 s7 _ _ (fetch_frontierHead 8 (by decide) s6 (by rw [p6])) (ord_jal s6 _ _)]
          cases hres : checkEvaluation oracle (recordRows (execute cimg f' s7 false)) with
          | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, Nat.add_zero, Nat.zero_add, cyc_frontierHead 6 (by decide), cyc_frontierHead 7 (by decide), cyc_frontierHead 8 (by decide), Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; omega
        rw [hm_eq, show (7 + cl + 6 + cr + 4 + 12) + (1 + countMarkedInternal ordered (2 * p) + countMarkedInternal ordered (2 * p + 1)) + fuel = 7 + (cl + countMarkedInternal ordered (2 * p) + (6 + (cr + countMarkedInternal ordered (2 * p + 1) + (4 + (13 + fuel))))) by omega,
            hstep_s7,
            htl_run, hr0_run, htr_run, hec_run, ht_run]
        cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
        | mk pq n =>
          cases pq with
          | mk ex rs =>
            cases ex
            simp only [Execution.charge, List.append_assoc, List.singleton_append, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add]
            exact congrArg₂ Prod.mk (congrArg₂ Prod.mk (congrArg₂ (Execution.mk _ _) (by omega) (by omega)) rfl) (by omega)
termination_by 512 - p
decreasing_by all_goals omega

theorem ecall_exit_step (oracle : Oracle) (s : MachineState) (code : Nat) (fuel : Nat)
    (hfetch : fetch cimg s = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 1)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 code)
    (hcode_lt : code < 2 ^ 64 := by omega) :
    let ex : Execution := ⟨if code = 0 then .success else .failure, s, 1, 0⟩
    checkEvaluation oracle (recordRows (execute cimg (1 + fuel) s false)) = ((ex, []), 0) := by
  intro ex
  rw [show 1 + fuel = fuel + 1 by omega]
  have hcode : (s.getReg .x10 = 0) ↔ (code = 0) := by
    rw [hx10]; constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcode_lt] at this; exact this
    · intro h; subst h; rfl
  have hite : (if s.getReg .x10 = 0 then Exit.success else Exit.failure) =
      (if code = 0 then Exit.success else Exit.failure) := by
    by_cases h : code = 0 <;> simp only [hcode, h, ↓reduceIte]
  simp only [execute, hfetch, hx5, show ¬ (1 : Word) = 0 by decide, ↓reduceIte,
             hite, record_rows_pure, check_evaluation_pure]; rfl

/-- Empty-proof check (`ch[360..366]`): exits `.success` iff `x17 = 0`, `.failure` otherwise (`≤ 4` cycles, `0` oracle calls). -/
theorem empty_check_run (oracle : Oracle) (s : MachineState) (proofLen fuel : Nat)
    (hpc : s.pc = wordPC 360)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hpl_lt : proofLen < 2 ^ 64) :
    ∃ ex : Execution,
      checkEvaluation oracle (recordRows (execute cimg (4 + fuel) s false)) = ((ex, []), 0) ∧
      ex.exit = (if proofLen = 0 then .success else .failure) ∧
      ex.cycles ≤ 4 ∧ ex.oracleCalls = 0 := by
  let s1 := execInstrBr s (.BNE .x17 .x0 (BitVec.ofNat 13 16))
  by_cases hz : proofLen = 0
  · have hnb : ¬ ((s.getReg .x17 != s.getReg .x0) = true) := by
      rw [bne_iff_ne, not_not, hx17, hz]; rfl
    have hs1_eq : s1 = s.setPC (s.pc + 4) := by dsimp only [s1, execInstrBr]; exact ite_eq_right hnb
    have p1 : s1.pc = wordPC 361 := by rw [hs1_eq, pc_setPC, hpc, wordPC_add4]
    let s2 := execInstrBr s1 (.ADDI .x5 .x0 (BitVec.ofNat 12 1))
    let s3 := execInstrBr s2 (.ADDI .x10 .x0 (BitVec.ofNat 12 0))
    have p2 : s2.pc = wordPC 362 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
    have p3 : s3.pc = wordPC 363 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
    have h3_5 : s3.getReg .x5 = 1 := by
      dsimp only [s3, s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x10), getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x5 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
    have h3_10 : s3.getReg .x10 = BitVec.ofNat 64 0 := by
      dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), se12_ofNat_lt 0 (by omega)]; rfl
    refine ⟨⟨.success, s3, 4, 0⟩, ?_, by simp [hz], le_refl 4, rfl⟩
    rw [show 4 + fuel = 1 + (1 + (1 + (1 + fuel))) by omega,
        eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 30 (by decide) s (by rw [hpc])) (ord_bne s _ _ _),
        eval_record_step_one oracle s1 s2 _ _ (fetch_frontierTail 31 (by decide) s1 (by rw [p1])) (ord_addi s1 _ _ _),
        eval_record_step_one oracle s2 s3 _ _ (fetch_frontierTail 32 (by decide) s2 (by rw [p2])) (ord_addi s2 _ _ _),
        ecall_exit_step oracle s3 0 fuel (fetch_frontierTail 33 (by decide) s3 (by rw [p3])) h3_5 h3_10]
    simp only [Execution.charge, cyc_frontierTail 30 (by decide), cyc_frontierTail 31 (by decide), cyc_frontierTail 32 (by decide), ↓reduceIte]
  · have hb : (s.getReg .x17 != s.getReg .x0) = true := by
      rw [bne_iff_ne, hx17]; intro heq; apply hz
      have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpl_lt] at this; exact this
    have hs1_eq : s1 = s.setPC (s.pc + signExtend13 (BitVec.ofNat 13 16)) := by dsimp only [s1, execInstrBr]; exact ite_eq_left hb
    have p1 : s1.pc = wordPC 364 := by rw [hs1_eq, pc_setPC, hpc, se13_ofNat_lt 16 (by omega)]; exact wordPC_add_words 360 4 (by norm_num)
    let s2 := execInstrBr s1 (.ADDI .x5 .x0 (BitVec.ofNat 12 1))
    let s3 := execInstrBr s2 (.ADDI .x10 .x0 (BitVec.ofNat 12 1))
    have p2 : s2.pc = wordPC 365 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
    have p3 : s3.pc = wordPC 366 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
    have h3_5 : s3.getReg .x5 = 1 := by
      dsimp only [s3, s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x10), getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x5 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
    have h3_10 : s3.getReg .x10 = BitVec.ofNat 64 1 := by
      dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
    refine ⟨⟨.failure, s3, 4, 0⟩, ?_, by simp [hz], le_refl 4, rfl⟩
    rw [show 4 + fuel = 1 + (1 + (1 + (1 + fuel))) by omega,
        eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 30 (by decide) s (by rw [hpc])) (ord_bne s _ _ _),
        eval_record_step_one oracle s1 s2 _ _ (fetch_frontierTail 34 (by decide) s1 (by rw [p1])) (ord_addi s1 _ _ _),
        eval_record_step_one oracle s2 s3 _ _ (fetch_frontierTail 35 (by decide) s2 (by rw [p2])) (ord_addi s2 _ _ _),
        ecall_exit_step oracle s3 1 fuel (fetch_frontierTail 36 (by decide) s3 (by rw [p3])) h3_5 h3_10]
    simp only [Execution.charge, cyc_frontierTail 30 (by decide), cyc_frontierTail 34 (by decide), cyc_frontierTail 35 (by decide), show ¬ (1 : Nat) = 0 by decide, ↓reduceIte]

/-- Root check (`ch[344..359]`): accepts (`.success`, `16` cycles, `0` calls) iff
`x21 = x22` and all 4 doublewords of `NODE_BUF + 32` match `0(x9)..24(x9)`. -/
theorem root_check_accept_run (oracle : Oracle) (s : MachineState) (rootPtr fuel : Nat)
    (hpc : s.pc = wordPC 344)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 rootPtr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx2122 : s.getReg .x21 = s.getReg .x22)
    (hroot_al : rootPtr % 8 = 0) (hroot_fit : rootPtr + 32 ≤ MEM_CAP)
    (hroot_eq : ∀ kw < 4, s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) =
      s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw))) :
    ∃ t : MachineState,
      checkEvaluation oracle (recordRows (execute cimg (16 + fuel) s false)) =
        ((⟨.success, t, 16, 0⟩, []), 0) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  let s1 := execInstrBr s (.BNE .x21 .x22 (BitVec.ofNat 13 80))
  have hnb : ¬ ((s.getReg .x21 != s.getReg .x22) = true) := by rw [bne_iff_ne, not_not]; exact hx2122
  have hs1_eq : s1 = s.setPC (s.pc + 4) := by dsimp only [s1, execInstrBr]; exact ite_eq_right hnb
  have p1 : s1.pc = wordPC 345 := by rw [hs1_eq, pc_setPC, hpc, wordPC_add4]
  have hchk : ∀ (u : MachineState) (kw f : Nat), kw < 4 →
      u.pc = wordPC (345 + 3 * kw) → u.getReg .x9 = BitVec.ofNat 64 rootPtr →
      u.getReg .x25 = BitVec.ofNat 64 NODE_BUF → u.mem = s.mem →
      ∃ v : MachineState, v.pc = wordPC (345 + 3 * kw + 3) ∧ v.mem = s.mem ∧
        (∀ r, r ≠ .x29 → r ≠ .x30 → v.getReg r = u.getReg r) ∧
        (let rest := checkEvaluation oracle (recordRows (execute cimg f v false))
         checkEvaluation oracle (recordRows (execute cimg (3 + f) u false)) =
           ((rest.1.1.charge 3 0, rest.1.2), rest.2)) := fun u kw f hkw upc u9 u25 umem => by
    let u1 := execInstrBr u (.LD .x29 .x25 (BitVec.ofNat 12 (32 + 8 * kw)))
    let u2 := execInstrBr u1 (.LD .x30 .x9 (BitVec.ofNat 12 (8 * kw)))
    let imm : Nat := 3264 - 12 * kw
    let u3 := execInstrBr u2 (.BNE .x29 .x30 (BitVec.ofNat 13 imm))
    have hp1' : u1.pc = wordPC (345 + 3 * kw + 1) := by dsimp only [u1, execInstrBr]; rw [pc_setPC, upc, wordPC_add4]
    have hp2' : u2.pc = wordPC (345 + 3 * kw + 2) := by dsimp only [u2, execInstrBr]; rw [pc_setPC, hp1', wordPC_add4]
    have hn_addr : u.getReg .x25 + signExtend12 (BitVec.ofNat 12 (32 + 8 * kw)) = BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw) := by
      rw [u25, se12_ofNat_lt (32 + 8 * kw) (by omega), ← BitVec.ofNat_add]; congr 1; omega
    have hr_addr : u1.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * kw)) = BitVec.ofNat 64 (rootPtr + 8 * kw) := by
      have : u1.getReg .x9 = BitVec.ofNat 64 rootPtr := by dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x9 ≠ .x29), u9]
      rw [this, se12_ofNat_lt (8 * kw) (by omega), ← BitVec.ofNat_add]
    have h29_2 : u2.getReg .x29 = s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) := by
      dsimp only [u2, u1, execInstrBr]
      rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x30),
          getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), hn_addr]
      simp [MachineState.getMem, umem]
    have h30_2 : u2.getReg .x30 = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw)) := by
      dsimp only [u2, execInstrBr]
      rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x30 ≠ .x0), hr_addr]
      simp only [MachineState.getMem, u1, execInstrBr, mem_setPC, mem_setReg, umem]
    have hnb' : ¬ ((u2.getReg .x29 != u2.getReg .x30) = true) := by
      rw [bne_iff_ne, not_not, h29_2, h30_2]; exact hroot_eq kw hkw
    have hu3_eq : u3 = u2.setPC (u2.pc + 4) := by dsimp only [u3, execInstrBr]; exact ite_eq_right hnb'
    have hfa : fetch cimg u = some (.base (.LD .x29 .x25 (BitVec.ofNat 12 (32 + 8 * kw)))) := by
      have hf := fetch_frontierTail (15 + 3 * kw) (by omega) u (by rw [upc]; congr 1; omega)
      interval_cases kw <;> simpa [frontierTailInstrs] using hf
    have hfb : fetch cimg u1 = some (.base (.LD .x30 .x9 (BitVec.ofNat 12 (8 * kw)))) := by
      have hf := fetch_frontierTail (15 + 3 * kw + 1) (by omega) u1 (by rw [hp1']; congr 1; omega)
      interval_cases kw <;> simpa [frontierTailInstrs] using hf
    have hfc : fetch cimg u2 = some (.base (.BNE .x29 .x30 (BitVec.ofNat 13 imm))) := by
      have hf := fetch_frontierTail (15 + 3 * kw + 2) (by omega) u2 (by rw [hp2']; congr 1; omega)
      dsimp only [imm] at hf ⊢; interval_cases kw <;> simpa [frontierTailInstrs] using hf
    refine ⟨u3, by rw [hu3_eq, pc_setPC, hp2', wordPC_add4], by rw [hu3_eq]; exact umem,
      fun r h29 h30 => by rw [hu3_eq, getReg_setPC]; dsimp only [u2, u1, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h30, getReg_setReg_ne _ _ _ _ h29], ?_⟩
    rw [show 3 + f = 1 + (1 + (1 + f)) by omega,
        eval_record_step_one oracle u u1 _ _ hfa (ord_ld u _ _ _ (by rw [hn_addr, BitVec.toNat_ofNat]; unfold NODE_BUF; omega) (by rw [hn_addr, BitVec.toNat_ofNat]; unfold NODE_BUF; omega)),
        eval_record_step_one oracle u1 u2 _ _ hfb (ord_ld u1 _ _ _ (by rw [hr_addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rootPtr + 8 * kw < 2 ^ 64 by omega)]; omega) (by rw [hr_addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rootPtr + 8 * kw < 2 ^ 64 by omega)]; omega)),
        eval_record_step_one oracle u2 u3 _ _ hfc (ord_bne u2 _ _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f u3 false)) with
    | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, instructionCycles, Nat.add_zero, Nat.zero_add, Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; omega
  have h1_9 : s1.getReg .x9 = BitVec.ofNat 64 rootPtr := by rw [hs1_eq, getReg_setPC, hx9]
  have h1_25 : s1.getReg .x25 = BitVec.ofNat 64 NODE_BUF := by rw [hs1_eq, getReg_setPC, hx25]
  have h1_mem : s1.mem = s.mem := by rw [hs1_eq, mem_setPC]
  obtain ⟨c1, pc1, m1, r1, run1⟩ := hchk s1 0 (12 + fuel) (by decide) p1 h1_9 h1_25 h1_mem
  obtain ⟨c2, pc2, m2, r2, run2⟩ := hchk c1 1 (9 + fuel) (by decide) pc1 ((r1 .x9 (by decide) (by decide)).trans h1_9) ((r1 .x25 (by decide) (by decide)).trans h1_25) m1
  obtain ⟨c3, pc3, m3, r3, run3⟩ := hchk c2 2 (6 + fuel) (by decide) pc2 ((r2 .x9 (by decide) (by decide)).trans ((r1 .x9 (by decide) (by decide)).trans h1_9)) ((r2 .x25 (by decide) (by decide)).trans ((r1 .x25 (by decide) (by decide)).trans h1_25)) m2
  obtain ⟨c4, pc4, _, _, run4⟩ := hchk c3 3 (3 + fuel) (by decide) pc3 ((r3 .x9 (by decide) (by decide)).trans ((r2 .x9 (by decide) (by decide)).trans ((r1 .x9 (by decide) (by decide)).trans h1_9))) ((r3 .x25 (by decide) (by decide)).trans ((r2 .x25 (by decide) (by decide)).trans ((r1 .x25 (by decide) (by decide)).trans h1_25))) m3
  let e1 := execInstrBr c4 (.ADDI .x5 .x0 (BitVec.ofNat 12 1))
  let e2 := execInstrBr e1 (.ADDI .x10 .x0 (BitVec.ofNat 12 0))
  have pe1 : e1.pc = wordPC 358 := by dsimp only [e1, execInstrBr]; rw [pc_setPC, pc4, wordPC_add4]
  have pe2 : e2.pc = wordPC 359 := by dsimp only [e2, execInstrBr]; rw [pc_setPC, pe1, wordPC_add4]
  have he2_5 : e2.getReg .x5 = 1 := by
    dsimp only [e2, e1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x10), getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x5 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
  have he2_10 : e2.getReg .x10 = BitVec.ofNat 64 0 := by
    dsimp only [e2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), se12_ofNat_lt 0 (by omega)]; rfl
  refine ⟨e2, ?_⟩
  rw [show 16 + fuel = 1 + (15 + fuel) by omega,
      eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 14 (by decide) s (by rw [hpc])) (ord_bne s _ _ _),
      show 15 + fuel = 3 + (12 + fuel) by omega, run1,
      show 12 + fuel = 3 + (9 + fuel) by omega, run2,
      show 9 + fuel = 3 + (6 + fuel) by omega, run3,
      show 6 + fuel = 3 + (3 + fuel) by omega, run4,
      show 3 + fuel = 1 + (1 + (1 + fuel)) by omega,
      eval_record_step_one oracle c4 e1 _ _ (fetch_frontierTail 27 (by decide) c4 (by rw [pc4])) (ord_addi c4 _ _ _),
      eval_record_step_one oracle e1 e2 _ _ (fetch_frontierTail 28 (by decide) e1 (by rw [pe1])) (ord_addi e1 _ _ _),
      ecall_exit_step oracle e2 0 fuel (fetch_frontierTail 29 (by decide) e2 (by rw [pe2])) he2_5 he2_10]
  simp only [Execution.charge, cyc_frontierTail 14 (by decide), cyc_frontierTail 27 (by decide), cyc_frontierTail 28 (by decide), ↓reduceIte]

/-! ### Reject tail (`ch[1163..1166]`) and soundness of root check + full frontier walk -/

def rejTailInstrs : List Instr := [
  .LUI .x7 (BitVec.ofNat 20 0x67002),
  .ADDI .x7 .x7 (BitVec.ofNat 12 1352),
  .SLLI .x7 .x7 (BitVec.ofNat 6 3),
  .BNE .x22 .x7 (BitVec.ofNat 13 4984)
]
theorem rejTailInstrs_len : rejTailInstrs.length = 4 := rfl
theorem rejTailInstrs_dec :
    checkDec ((List.range 4).map (fun j => cword (1163 + j))) rejTailInstrs = true := by
  decide +kernel
theorem fetch_rejTail (j : Nat) (hj : j < 4) (s : MachineState) (pc : s.pc = wordPC (1163 + j)) :
    fetch cimg s = some (.base (rejTailInstrs.getD j .EBREAK)) :=
  fetch_from_slice 1163 rejTailInstrs (by simp [rejTailInstrs_len]) rejTailInstrs_dec j
    (by rw [rejTailInstrs_len]; exact hj) s pc

theorem se13_1166_to_364 :
    wordPC 1166 + signExtend13 (BitVec.ofNat 13 4984) = wordPC 364 := by
  unfold wordPC signExtend13; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hm : (BitVec.ofNat 13 4984).msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat]; norm_num
  rw [hm]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem se13_344_to_364 :
    wordPC 344 + signExtend13 (BitVec.ofNat 13 80) = wordPC 364 := by
  rw [se13_ofNat_lt 80 (by omega)]; exact wordPC_add_words 344 20 (by norm_num)

theorem se13_347_to_1163 (kw : Nat) (hkw : kw < 4) :
    wordPC (345 + 3 * kw + 2) + signExtend13 (BitVec.ofNat 13 (3264 - 12 * kw)) = wordPC 1163 := by
  rw [se13_ofNat_lt (3264 - 12 * kw) (by omega)]
  have h := wordPC_add_words (345 + 3 * kw + 2) (816 - 3 * kw) (by omega)
  simpa only [show 4 * (816 - 3 * kw) = 3264 - 12 * kw by omega,
              show 345 + 3 * kw + 2 + (816 - 3 * kw) = 1163 by omega] using h

theorem se13_331_to_344 :
    wordPC 331 + signExtend13 (BitVec.ofNat 13 52) = wordPC 344 := by
  rw [se13_ofNat_lt 52 (by omega)]; exact wordPC_add_words 331 13 (by norm_num)

/-- Shared reject stub `ch[364..366]`: always exits `.failure` in `3` cycles with `0` oracle calls. -/
theorem reject_364_run (oracle : Oracle) (s : MachineState) (fuel : Nat)
    (hpc : s.pc = wordPC 364) :
    ∃ t : MachineState,
      checkEvaluation oracle (recordRows (execute cimg (3 + fuel) s false)) =
        ((⟨.failure, t, 3, 0⟩, []), 0) := by
  let s1 := execInstrBr s (.ADDI .x5 .x0 (BitVec.ofNat 12 1))
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 (BitVec.ofNat 12 1))
  have p1 : s1.pc = wordPC 365 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 366 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have h2_5 : s2.getReg .x5 = 1 := by
    dsimp only [s2, s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x10), getReg_setPC,
        getReg_setReg_eq _ _ _ (by decide : Reg.x5 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
  have h2_10 : s2.getReg .x10 = BitVec.ofNat 64 1 := by
    dsimp only [s2, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
  refine ⟨s2, ?_⟩
  rw [show 3 + fuel = 1 + (1 + (1 + fuel)) by omega,
      eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 34 (by decide) s (by rw [hpc])) (ord_addi s _ _ _),
      eval_record_step_one oracle s1 s2 _ _ (fetch_frontierTail 35 (by decide) s1 (by rw [p1])) (ord_addi s1 _ _ _),
      ecall_exit_step oracle s2 1 fuel (fetch_frontierTail 36 (by decide) s2 (by rw [p2])) h2_5 h2_10]
  simp only [Execution.charge, cyc_frontierTail 34 (by decide), cyc_frontierTail 35 (by decide), show ¬ (1 : Nat) = 0 by decide, ↓reduceIte]

/-- Dead fallback `ch[1163..1166]`: whenever `x22 ≠ 13824502336` (`PROOF_ADDRESS + 72160`),
exits `.failure` in `7` cycles with `0` oracle calls. -/
theorem rej_tail_run (oracle : Oracle) (s : MachineState) (fuel : Nat)
    (hpc : s.pc = wordPC 1163)
    (hx22 : s.getReg .x22 ≠ BitVec.ofNat 64 13824502336) :
    ∃ t : MachineState,
      checkEvaluation oracle (recordRows (execute cimg (7 + fuel) s false)) =
        ((⟨.failure, t, 7, 0⟩, []), 0) := by
  let s1 := execInstrBr s (.LUI .x7 (BitVec.ofNat 20 0x67002))
  let s2 := execInstrBr s1 (.ADDI .x7 .x7 (BitVec.ofNat 12 1352))
  let s3 := execInstrBr s2 (.SLLI .x7 .x7 (BitVec.ofNat 6 3))
  have p1 : s1.pc = wordPC 1164 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 1165 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 1166 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  have hs3_22 : s3.getReg .x22 = s.getReg .x22 := by
    dsimp only [s3, s2, s1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x7)]
  have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 13824502336 := by
    dsimp only [s3, s2, s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0)]
    decide
  have hbr : (s3.getReg .x22 != s3.getReg .x7) = true := by
    rw [bne_iff_ne, hs3_22, hs3_7]; exact hx22
  let s4 := execInstrBr s3 (.BNE .x22 .x7 (BitVec.ofNat 13 4984))
  have p4 : s4.pc = wordPC 364 := by
    dsimp only [s4, execInstrBr]; rw [ite_eq_left hbr, pc_setPC, p3]; exact se13_1166_to_364
  obtain ⟨t, ht⟩ := reject_364_run oracle s4 fuel p4
  refine ⟨t, ?_⟩
  have hcycr : ∀ k < 4, instructionCycles (.base (rejTailInstrs.getD k .EBREAK)) = 1 := by
    intro k hk; interval_cases k <;> rfl
  rw [show 7 + fuel = 1 + (1 + (1 + (1 + (3 + fuel)))) by omega,
      eval_record_step_one oracle s s1 _ _ (fetch_rejTail 0 (by decide) s (by rw [hpc])) (ord_lui s _ _),
      eval_record_step_one oracle s1 s2 _ _ (fetch_rejTail 1 (by decide) s1 (by rw [p1])) (ord_addi s1 _ _ _),
      eval_record_step_one oracle s2 s3 _ _ (fetch_rejTail 2 (by decide) s2 (by rw [p2])) (ord_slli s2 _ _ _),
      eval_record_step_one oracle s3 s4 _ _ (fetch_rejTail 3 (by decide) s3 (by rw [p3])) (ord_bne s3 _ _ _),
      ht]
  simp only [Execution.charge, hcycr 0 (by decide), hcycr 1 (by decide), hcycr 2 (by decide), hcycr 3 (by decide)]

set_option maxHeartbeats 800000 in
/-- Soundness of root check (`ch[344..359]`): assuming `x22 ≠ 13824502336`,
it halts in `≤ 20` cycles with `0` oracle calls, and exits `.success` iff
`x21 = x22` and all 4 doublewords of `NODE_BUF + 32` equal `rootPtr + 8 * kw`. -/
theorem root_check_sound (oracle : Oracle) (s : MachineState) (rootPtr fuel : Nat)
    (hpc : s.pc = wordPC 344)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 rootPtr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx22_ne : s.getReg .x22 ≠ BitVec.ofNat 64 13824502336)
    (hroot_al : rootPtr % 8 = 0) (hroot_fit : rootPtr + 32 ≤ MEM_CAP) :
    ∃ (ex : Execution) (cyc : Nat),
      cyc ≤ 20 ∧
      checkEvaluation oracle (recordRows (execute cimg (cyc + fuel) s false)) = ((ex, []), 0) ∧
      ex.cycles = cyc ∧ ex.oracleCalls = 0 ∧
      ex.exit ≠ .unfinished ∧
      (ex.exit = .success ↔
        s.getReg .x21 = s.getReg .x22 ∧
        readBuf32 s (NODE_BUF + 32) = readBuf32 s rootPtr) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  let s1 := execInstrBr s (.BNE .x21 .x22 (BitVec.ofNat 13 80))
  by_cases hx2122 : s.getReg .x21 = s.getReg .x22
  · have hnb : ¬ ((s.getReg .x21 != s.getReg .x22) = true) := by rw [bne_iff_ne, not_not]; exact hx2122
    have hs1_eq : s1 = s.setPC (s.pc + 4) := by dsimp only [s1, execInstrBr]; exact ite_eq_right hnb
    have p1 : s1.pc = wordPC 345 := by rw [hs1_eq, pc_setPC, hpc, wordPC_add4]
    have h1_9 : s1.getReg .x9 = BitVec.ofNat 64 rootPtr := by rw [hs1_eq, getReg_setPC, hx9]
    have h1_22 : s1.getReg .x22 ≠ BitVec.ofNat 64 13824502336 := by rw [hs1_eq, getReg_setPC]; exact hx22_ne
    have h1_25 : s1.getReg .x25 = BitVec.ofNat 64 NODE_BUF := by rw [hs1_eq, getReg_setPC, hx25]
    have h1_mem : s1.mem = s.mem := by rw [hs1_eq, mem_setPC]
    by_cases hall : ∀ kw < 4, s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) =
        s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw))
    · obtain ⟨t, ht⟩ := root_check_accept_run oracle s rootPtr fuel hpc hx9 hx25 hx2122 hroot_al hroot_fit hall
      have hbuf : readBuf32 s (NODE_BUF + 32) = readBuf32 s rootPtr := by
        apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < 256
        · rw [readBuf32, readBuf32, readBuffer_testBit s (NODE_BUF + 32) 32 i (by omega),
              readBuffer_testBit s rootPtr 32 i (by omega)]
          have hkw : i / 8 / 8 < 4 := by omega
          have hn_al : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 + i / 8)) = BitVec.ofNat 64 (NODE_BUF + 32 + 8 * (i / 8 / 8)) := by
            rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; congr 1; unfold NODE_BUF; omega
          have hr_al : alignToDword (BitVec.ofNat 64 (rootPtr + i / 8)) = BitVec.ofNat 64 (rootPtr + 8 * (i / 8 / 8)) := by
            rw [alignToDword_ofNat_lt _ (by omega)]; congr 1; omega
          have hn_bo : byteOffset (BitVec.ofNat 64 (NODE_BUF + 32 + i / 8)) = i / 8 % 8 := by
            rw [byteOffset_ofNat_lt _ (by unfold NODE_BUF; omega)]; unfold NODE_BUF; omega
          have hr_bo : byteOffset (BitVec.ofNat 64 (rootPtr + i / 8)) = i / 8 % 8 := by
            rw [byteOffset_ofNat_lt _ (by omega)]; omega
          have hgb : s.getByte (BitVec.ofNat 64 (NODE_BUF + 32 + i / 8)) = s.getByte (BitVec.ofNat 64 (rootPtr + i / 8)) := by
            unfold MachineState.getByte
            rw [hn_al, hr_al, hn_bo, hr_bo, hall (i / 8 / 8) hkw]
          rw [hgb]
        · rw [readBuf32, readBuf32, readBuffer_toNat, readBuffer_toNat,
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBuffer_lt s (NODE_BUF + 32) 32) (Nat.pow_le_pow_right (by norm_num) (by omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBuffer_lt s rootPtr 32) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      exact ⟨⟨.success, t, 16, 0⟩, 16, by omega, ht, rfl, rfl, nofun, by simp [hx2122, hbuf]⟩
    · -- Some doubleword kw < 4 disagrees -> jumps to 1163 -> 364 -> .failure in ≤ 20 cycles!
      have hex_ne : ∃ kw < 4, s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) ≠
          s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw)) := by
        by_contra h; push_neg at h; exact hall h
      have hchk_step : ∀ (u : MachineState) (kw f : Nat), kw < 4 →
          u.pc = wordPC (345 + 3 * kw) → u.getReg .x9 = BitVec.ofNat 64 rootPtr →
          u.getReg .x22 ≠ BitVec.ofNat 64 13824502336 →
          u.getReg .x25 = BitVec.ofNat 64 NODE_BUF → u.mem = s.mem →
          (s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw)) →
            ∃ v : MachineState, v.pc = wordPC (345 + 3 * kw + 3) ∧ v.mem = s.mem ∧
              (∀ r, r ≠ .x29 → r ≠ .x30 → v.getReg r = u.getReg r) ∧
              (let rest := checkEvaluation oracle (recordRows (execute cimg f v false))
               checkEvaluation oracle (recordRows (execute cimg (3 + f) u false)) =
                 ((rest.1.1.charge 3 0, rest.1.2), rest.2))) ∧
          (s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) ≠ s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw)) →
            ∃ t : MachineState,
              checkEvaluation oracle (recordRows (execute cimg (10 + f) u false)) =
                ((⟨.failure, t, 10, 0⟩, []), 0)) := fun u kw f hkw upc u9 u22 u25 umem => by
        let u1 := execInstrBr u (.LD .x29 .x25 (BitVec.ofNat 12 (32 + 8 * kw)))
        let u2 := execInstrBr u1 (.LD .x30 .x9 (BitVec.ofNat 12 (8 * kw)))
        let imm : Nat := 3264 - 12 * kw
        let u3 := execInstrBr u2 (.BNE .x29 .x30 (BitVec.ofNat 13 imm))
        have hp1' : u1.pc = wordPC (345 + 3 * kw + 1) := by dsimp only [u1, execInstrBr]; rw [pc_setPC, upc, wordPC_add4]
        have hp2' : u2.pc = wordPC (345 + 3 * kw + 2) := by dsimp only [u2, execInstrBr]; rw [pc_setPC, hp1', wordPC_add4]
        have hn_addr : u.getReg .x25 + signExtend12 (BitVec.ofNat 12 (32 + 8 * kw)) = BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw) := by
          rw [u25, se12_ofNat_lt (32 + 8 * kw) (by omega), ← BitVec.ofNat_add]; congr 1; omega
        have hr_addr : u1.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * kw)) = BitVec.ofNat 64 (rootPtr + 8 * kw) := by
          have : u1.getReg .x9 = BitVec.ofNat 64 rootPtr := by dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x9 ≠ .x29), u9]
          rw [this, se12_ofNat_lt (8 * kw) (by omega), ← BitVec.ofNat_add]
        have h29_2 : u2.getReg .x29 = s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) := by
          dsimp only [u2, u1, execInstrBr]
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x30),
              getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), hn_addr]
          simp [MachineState.getMem, umem]
        have h30_2 : u2.getReg .x30 = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw)) := by
          dsimp only [u2, execInstrBr]
          rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x30 ≠ .x0), hr_addr]
          simp only [MachineState.getMem, u1, execInstrBr, mem_setPC, mem_setReg, umem]
        have hfa : fetch cimg u = some (.base (.LD .x29 .x25 (BitVec.ofNat 12 (32 + 8 * kw)))) := by
          have hf := fetch_frontierTail (15 + 3 * kw) (by omega) u (by rw [upc]; congr 1; omega)
          interval_cases kw <;> simpa [frontierTailInstrs] using hf
        have hfb : fetch cimg u1 = some (.base (.LD .x30 .x9 (BitVec.ofNat 12 (8 * kw)))) := by
          have hf := fetch_frontierTail (15 + 3 * kw + 1) (by omega) u1 (by rw [hp1']; congr 1; omega)
          interval_cases kw <;> simpa [frontierTailInstrs] using hf
        have hfc : fetch cimg u2 = some (.base (.BNE .x29 .x30 (BitVec.ofNat 13 imm))) := by
          have hf := fetch_frontierTail (15 + 3 * kw + 2) (by omega) u2 (by rw [hp2']; congr 1; omega)
          dsimp only [imm] at hf ⊢; interval_cases kw <;> simpa [frontierTailInstrs] using hf
        have hrun_ld : ∀ (g : Nat) (next : MachineState), next = u3 →
            let rest := checkEvaluation oracle (recordRows (execute cimg g next false))
            checkEvaluation oracle (recordRows (execute cimg (3 + g) u false)) =
              ((rest.1.1.charge 3 0, rest.1.2), rest.2) := by
          intro g next hnext; subst hnext
          rw [show 3 + g = 1 + (1 + (1 + g)) by omega,
              eval_record_step_one oracle u u1 _ _ hfa (ord_ld u _ _ _ (by rw [hn_addr, BitVec.toNat_ofNat]; unfold NODE_BUF; omega) (by rw [hn_addr, BitVec.toNat_ofNat]; unfold NODE_BUF; omega)),
              eval_record_step_one oracle u1 u2 _ _ hfb (ord_ld u1 _ _ _ (by rw [hr_addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rootPtr + 8 * kw < 2 ^ 64 by omega)]; omega) (by rw [hr_addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rootPtr + 8 * kw < 2 ^ 64 by omega)]; omega)),
              eval_record_step_one oracle u2 u3 _ _ hfc (ord_bne u2 _ _ _)]
          cases hres : checkEvaluation oracle (recordRows (execute cimg g u3 false)) with
          | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, instructionCycles, Nat.add_zero, Nat.zero_add, Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; omega
        constructor
        · intro heq
          have hnb' : ¬ ((u2.getReg .x29 != u2.getReg .x30) = true) := by rw [bne_iff_ne, not_not, h29_2, h30_2]; exact heq
          have hu3_eq : u3 = u2.setPC (u2.pc + 4) := by dsimp only [u3, execInstrBr]; exact ite_eq_right hnb'
          refine ⟨u3, by rw [hu3_eq, pc_setPC, hp2', wordPC_add4], by rw [hu3_eq, mem_setPC]; exact umem,
            fun r h29 h30 => by rw [hu3_eq, getReg_setPC]; dsimp only [u2, u1, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h30, getReg_setReg_ne _ _ _ _ h29],
            hrun_ld f u3 rfl⟩
        · intro hne
          have hb' : (u2.getReg .x29 != u2.getReg .x30) = true := by rw [bne_iff_ne, h29_2, h30_2]; exact hne
          have hu3_eq : u3 = u2.setPC (u2.pc + signExtend13 (BitVec.ofNat 13 imm)) := by dsimp only [u3, execInstrBr]; exact ite_eq_left hb'
          have hp3' : u3.pc = wordPC 1163 := by rw [hu3_eq, pc_setPC, hp2']; exact se13_347_to_1163 kw hkw
          have h3_22 : u3.getReg .x22 ≠ BitVec.ofNat 64 13824502336 := by
            rw [hu3_eq, getReg_setPC]; dsimp only [u2, u1, execInstrBr]
            simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x30),
                       getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x29)]; exact u22
          obtain ⟨t, ht⟩ := rej_tail_run oracle u3 f hp3' h3_22
          refine ⟨t, ?_⟩
          rw [show 10 + f = 3 + (7 + f) by omega, hrun_ld (7 + f) u3 rfl, ht]
          simp only [Execution.charge, Nat.zero_add]
      have hnbuf : readBuf32 s (NODE_BUF + 32) ≠ readBuf32 s rootPtr := by
        intro heq; obtain ⟨kw, hkw, hne⟩ := hex_ne; apply hne
        apply BitVec.eq_of_toNat_eq
        have : ∀ i < 64, (s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw))).toNat.testBit i =
            (s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw))).toNat.testBit i := fun i hi => by
          have hb_lt : i / 8 < 8 := by omega
          have hbyte_eq : s.getByte (BitVec.ofNat 64 (NODE_BUF + 32 + (8 * kw + i / 8))) =
              s.getByte (BitVec.ofNat 64 (rootPtr + (8 * kw + i / 8))) := by
            have h1 := readBuffer_testBit s (NODE_BUF + 32) 32
            have h2 := readBuffer_testBit s rootPtr 32
            apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 8
            · have ha := h1 (8 * (8 * kw + i / 8) + k) (by omega)
              have hb := h2 (8 * (8 * kw + i / 8) + k) (by omega)
              have hc := congrArg (fun x : BitVec 256 => x.toNat.testBit (8 * (8 * kw + i / 8) + k)) heq
              rw [show (8 * (8 * kw + i / 8) + k) / 8 = 8 * kw + i / 8 by omega,
                  show (8 * (8 * kw + i / 8) + k) % 8 = k by omega] at ha hb
              exact ha.symm.trans (hc.trans hb)
            · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))).trans
                (Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
          have htest := congrArg (fun y : BitVec 8 => y.toNat.testBit (i % 8)) hbyte_eq
          have hn_al : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 + (8 * kw + i / 8))) = BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw) := by
            rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; congr 1; unfold NODE_BUF; omega
          have hr_al : alignToDword (BitVec.ofNat 64 (rootPtr + (8 * kw + i / 8))) = BitVec.ofNat 64 (rootPtr + 8 * kw) := by
            rw [alignToDword_ofNat_lt _ (by omega)]; congr 1; omega
          have hn_bo : byteOffset (BitVec.ofNat 64 (NODE_BUF + 32 + (8 * kw + i / 8))) = i / 8 := by
            rw [byteOffset_ofNat_lt _ (by unfold NODE_BUF; omega)]; unfold NODE_BUF; omega
          have hr_bo : byteOffset (BitVec.ofNat 64 (rootPtr + (8 * kw + i / 8))) = i / 8 := by
            rw [byteOffset_ofNat_lt _ (by omega)]; omega
          unfold MachineState.getByte at htest
          rw [hn_al, hr_al, hn_bo, hr_bo,
              extractByte_eq_testBit _ _ _ (by omega) (by omega),
              extractByte_eq_testBit _ _ _ (by omega) (by omega),
              show 8 * (i / 8) + i % 8 = i by omega] at htest
          exact htest
        apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < 64
        · exact this i hi
        · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))).trans
            (Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
      by_cases h0 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * 0)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * 0))
      · by_cases h1 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * 1)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * 1))
        · by_cases h2 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * 2)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * 2))
          · have h3 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * 3)) ≠ s.getMem (BitVec.ofNat 64 (rootPtr + 8 * 3)) := by
              intro h3; obtain ⟨kw, hkw, hne⟩ := hex_ne
              have hcases : kw = 0 ∨ kw = 1 ∨ kw = 2 ∨ kw = 3 := by omega
              rcases hcases with rfl | rfl | rfl | rfl
              · exact hne h0
              · exact hne h1
              · exact hne h2
              · exact hne h3
            obtain ⟨c1, pc1, m1, r1, run1⟩ := (hchk_step s1 0 (3 + (3 + (10 + fuel))) (by decide) p1 h1_9 h1_22 h1_25 h1_mem).1 h0
            have r1_9 := (r1 .x9 (by decide) (by decide)).trans h1_9
            have r1_22 := fun heq => h1_22 ((r1 .x22 (by decide) (by decide)).symm.trans heq)
            have r1_25 := (r1 .x25 (by decide) (by decide)).trans h1_25
            obtain ⟨c2, pc2, m2, r2, run2⟩ := (hchk_step c1 1 (3 + (10 + fuel)) (by decide) pc1 r1_9 r1_22 r1_25 m1).1 h1
            have r2_9 := (r2 .x9 (by decide) (by decide)).trans r1_9
            have r2_22 := fun heq => r1_22 ((r2 .x22 (by decide) (by decide)).symm.trans heq)
            have r2_25 := (r2 .x25 (by decide) (by decide)).trans r1_25
            obtain ⟨c3, pc3, m3, r3, run3⟩ := (hchk_step c2 2 (10 + fuel) (by decide) pc2 r2_9 r2_22 r2_25 m2).1 h2
            have r3_9 := (r3 .x9 (by decide) (by decide)).trans r2_9
            have r3_22 := fun heq => r2_22 ((r3 .x22 (by decide) (by decide)).symm.trans heq)
            have r3_25 := (r3 .x25 (by decide) (by decide)).trans r2_25
            obtain ⟨t, ht⟩ := (hchk_step c3 3 fuel (by decide) pc3 r3_9 r3_22 r3_25 m3).2 h3
            refine ⟨⟨.failure, t, 20, 0⟩, 20, le_refl 20, ?_, rfl, rfl, nofun, by simp [hnbuf]⟩
            rw [show 20 + fuel = 1 + (3 + (3 + (3 + (10 + fuel)))) by omega,
                eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 14 (by decide) s (by rw [hpc])) (ord_bne s _ _ _),
                run1, run2, run3, ht]
            simp only [Execution.charge, cyc_frontierTail 14 (by decide), Nat.zero_add]
          · obtain ⟨c1, pc1, m1, r1, run1⟩ := (hchk_step s1 0 (3 + (10 + fuel)) (by decide) p1 h1_9 h1_22 h1_25 h1_mem).1 h0
            have r1_9 := (r1 .x9 (by decide) (by decide)).trans h1_9
            have r1_22 := fun heq => h1_22 ((r1 .x22 (by decide) (by decide)).symm.trans heq)
            have r1_25 := (r1 .x25 (by decide) (by decide)).trans h1_25
            obtain ⟨c2, pc2, m2, r2, run2⟩ := (hchk_step c1 1 (10 + fuel) (by decide) pc1 r1_9 r1_22 r1_25 m1).1 h1
            have r2_9 := (r2 .x9 (by decide) (by decide)).trans r1_9
            have r2_22 := fun heq => r1_22 ((r2 .x22 (by decide) (by decide)).symm.trans heq)
            have r2_25 := (r2 .x25 (by decide) (by decide)).trans r1_25
            obtain ⟨t, ht⟩ := (hchk_step c2 2 fuel (by decide) pc2 r2_9 r2_22 r2_25 m2).2 h2
            refine ⟨⟨.failure, t, 17, 0⟩, 17, by omega, ?_, rfl, rfl, nofun, by simp [hnbuf]⟩
            rw [show 17 + fuel = 1 + (3 + (3 + (10 + fuel))) by omega,
                eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 14 (by decide) s (by rw [hpc])) (ord_bne s _ _ _),
                run1, run2, ht]
            simp only [Execution.charge, cyc_frontierTail 14 (by decide), Nat.zero_add]
        · obtain ⟨c1, pc1, m1, r1, run1⟩ := (hchk_step s1 0 (10 + fuel) (by decide) p1 h1_9 h1_22 h1_25 h1_mem).1 h0
          have r1_9 := (r1 .x9 (by decide) (by decide)).trans h1_9
          have r1_22 := fun heq => h1_22 ((r1 .x22 (by decide) (by decide)).symm.trans heq)
          have r1_25 := (r1 .x25 (by decide) (by decide)).trans h1_25
          obtain ⟨t, ht⟩ := (hchk_step c1 1 fuel (by decide) pc1 r1_9 r1_22 r1_25 m1).2 h1
          refine ⟨⟨.failure, t, 14, 0⟩, 14, by omega, ?_, rfl, rfl, nofun, by simp [hnbuf]⟩
          rw [show 14 + fuel = 1 + (3 + (10 + fuel)) by omega,
              eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 14 (by decide) s (by rw [hpc])) (ord_bne s _ _ _),
              run1, ht]
          simp only [Execution.charge, cyc_frontierTail 14 (by decide), Nat.zero_add]
      · obtain ⟨t, ht⟩ := (hchk_step s1 0 fuel (by decide) p1 h1_9 h1_22 h1_25 h1_mem).2 h0
        refine ⟨⟨.failure, t, 11, 0⟩, 11, by omega, ?_, rfl, rfl, nofun, by simp [hnbuf]⟩
        rw [show 11 + fuel = 1 + (10 + fuel) by omega,
            eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 14 (by decide) s (by rw [hpc])) (ord_bne s _ _ _),
            ht]
        simp only [Execution.charge, cyc_frontierTail 14 (by decide), Nat.zero_add]
  · have hb : (s.getReg .x21 != s.getReg .x22) = true := by rw [bne_iff_ne]; exact hx2122
    have hs1_eq : s1 = s.setPC (s.pc + signExtend13 (BitVec.ofNat 13 80)) := by dsimp only [s1, execInstrBr]; exact ite_eq_left hb
    have p1 : s1.pc = wordPC 364 := by rw [hs1_eq, pc_setPC, hpc]; exact se13_344_to_364
    obtain ⟨t, ht⟩ := reject_364_run oracle s1 fuel p1
    refine ⟨⟨.failure, t, 4, 0⟩, 4, by omega, ?_, rfl, rfl, nofun, by simp [hx2122]⟩
    rw [show 4 + fuel = 1 + (3 + fuel) by omega,
        eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 14 (by decide) s (by rw [hpc])) (ord_bne s _ _ _),
        ht]
    simp only [Execution.charge, cyc_frontierTail 14 (by decide), Nat.zero_add]

/-- Full frontier walk (`ch[285..286]`, `frontier_subtree_run 1`, `ch[330..331]`, `root_check_sound`):
starts at `wordPC 285`, halts in `≤ 15384` instruction cycles and `m ≤ min 255 (8 * ordered.length)`
compression calls, and exits `.success` iff `x21 = x22` and `NODE_BUF + 32 = rootPtr`.
When `markOf ordered 1 = true`, every marked `d=8` node `g ∈ [256..511]` gets a `Rows.Path (GradedStep rows) g 14 8`
to `readBuf32 s rootPtr` on acceptance. -/
theorem frontier_walk_sound (oracle : Oracle) (ordered : List Index) (s : MachineState) (rootPtr fuel : Nat)
    (hpc : s.pc = wordPC 285)
    (hx5 : s.getReg .x5 = 0)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 rootPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx22_ne : s.getReg .x22 ≠ BitVec.ofNat 64 13824502336)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 256)
    (hroot_al : rootPtr % 8 = 0) (hroot_fit : rootPtr + 32 ≤ MEM_CAP)
    (hroot_out : rootPtr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ rootPtr)
    (hmarks : ∀ n, 1 ≤ n → n < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0)
    (hmark_parent : ∀ n, 1 ≤ n → n < 256 → markOf ordered n = true →
      markOf ordered (2 * n) = true ∨ markOf ordered (2 * n + 1) = true)
    (hcan_nodes : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0) :
    let m := countMarkedInternal ordered 1
    ∃ (ex : Execution) (rows : List PublicRow) (cyc : Nat),
      rows.length = m ∧ m ≤ 255 ∧ m ≤ 8 * ordered.length ∧ cyc ≤ 15354 ∧
      checkEvaluation oracle (recordRows (execute cimg (cyc + m + fuel) s false)) =
        ((ex, rows), m) ∧
      ex.cycles = cyc + m * COMPRESSION_CYCLES ∧ ex.oracleCalls = m ∧
      ex.exit ≠ .unfinished ∧
      (ex.exit = .success →
        s.getReg .x21 = s.getReg .x22 ∧
        (markOf ordered 1 = true →
          ∀ g, 256 ≤ g → g < 512 → markOf ordered g = true →
            Rows.Path (GradedStep rows) g 14 8
              (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 s rootPtr))) := by
  let s1 := execInstrBr s (.ADDI .x13 .x0 (BitVec.ofNat 12 0))
  let s2 := execInstrBr s1 (.ADDI .x6 .x0 (BitVec.ofNat 12 1))
  have p1 : s1.pc = wordPC 286 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 287 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have hs2_reg : ∀ r, r ≠ .x6 → r ≠ .x13 → s2.getReg r = s.getReg r := fun r h6 h13 => by
    dsimp only [s2, s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6, getReg_setPC, getReg_setReg_ne _ _ _ _ h13]
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 1 := by
    dsimp only [s2, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
  have hs2_13 : s2.getReg .x13 = 0 := by
    dsimp only [s2, s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x13 ≠ .x6),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x13 ≠ .x0), se12_ofNat_lt 0 (by omega)]; rfl
  have hs2_mem : s2.mem = s.mem := by dsimp only [s2, s1, execInstrBr]; rw [mem_setPC, mem_setReg, mem_setPC, mem_setReg]
  have hmarks2 : ∀ n, 1 ≤ n → n < 512 →
      s2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0 :=
    fun n h1 h2 => by rw [show s2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, hs2_mem]]; exact hmarks n h1 h2
  have hcan2 : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s2 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 :=
    fun n h1 h2 => by
      rw [show readBuf32 s2 (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n) from readBuffer_congr s2 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs2_mem])]
      exact hcan_nodes n h1 h2
  obtain ⟨t, rows, csub, ht_pc, ht_6, hr_len, ht_paths, _, _, ht_fr, _, ht_out_fr, ht_reg, hcsub_le, ht_run⟩ :=
    frontier_subtree_run oracle ordered s2 1 (by decide) (by decide) p2
      ((hs2_reg .x5 (by decide) (by decide)).trans hx5) hs2_6
      ((hs2_reg .x11 (by decide) (by decide)).trans hx11) hs2_13
      ((hs2_reg .x25 (by decide) (by decide)).trans hx25)
      ((hs2_reg .x26 (by decide) (by decide)).trans hx26)
      ((hs2_reg .x27 (by decide) (by decide)).trans hx27)
      hmarks2 hmark_parent hcan2
  let t1 := execInstrBr t (.ADDI .x7 .x0 (BitVec.ofNat 12 1))
  let t2 := execInstrBr t1 (.BEQ .x6 .x7 (BitVec.ofNat 13 52))
  have pt1 : t1.pc = wordPC 331 := by dsimp only [t1, execInstrBr]; rw [pc_setPC, ht_pc, wordPC_add4]
  have hbeq : (t1.getReg .x6 == t1.getReg .x7) = true := by
    rw [beq_iff_eq]
    dsimp only [t1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), ht_6,
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
  have ht2_eq : t2 = t1.setPC (t1.pc + signExtend13 (BitVec.ofNat 13 52)) := by dsimp only [t2, execInstrBr]; exact ite_eq_left hbeq
  have pt2 : t2.pc = wordPC 344 := by rw [ht2_eq, pc_setPC, pt1]; exact se13_331_to_344
  have ht2_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x28 → r ≠ .x31 → t2.getReg r = s.getReg r :=
    fun r h6 h7 h10 h12 h13 h28 h31 => by
      rw [ht2_eq, getReg_setPC]; dsimp only [t1, execInstrBr]
      rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
      exact (ht_reg r h6 h7 h10 h12 h28 h31).trans (hs2_reg r h6 h13)
  have ht2_mem : t2.mem = t.mem := by rw [ht2_eq, mem_setPC]; dsimp only [t1, execInstrBr]; rw [mem_setPC, mem_setReg]
  obtain ⟨ex, crc, hcrc_le, hrc_run, hrc_cyc, hrc_oc, hrc_fin, hrc_iff⟩ :=
    root_check_sound oracle t2 rootPtr fuel pt2
      ((ht2_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9)
      ((ht2_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25)
      (by rw [ht2_reg .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx22_ne)
      hroot_al hroot_fit
  refine ⟨ex.charge (2 + csub + 2 + countMarkedInternal ordered 1 * COMPRESSION_CYCLES) (countMarkedInternal ordered 1),
    rows, 2 + csub + 2 + crc, hr_len, countMarkedInternal_le_255 ordered, countMarkedInternal_le_8K ordered,
    by have : Nat.log2 1 = 0 := rfl; rw [this] at hcsub_le; omega, ?_,
    by simp [Execution.charge, hrc_cyc]; omega,
    by simp [Execution.charge, hrc_oc], by simp [Execution.charge, hrc_fin], ?_⟩
  · rw [show (2 + csub + 2 + crc) + countMarkedInternal ordered 1 + fuel = 1 + (1 + (csub + countMarkedInternal ordered 1 + (1 + (1 + (crc + fuel))))) by omega,
        eval_record_step_one oracle s s1 _ _ (fetch_frontierHead 0 (by decide) s (by rw [hpc])) (ord_addi s _ _ _),
        eval_record_step_one oracle s1 s2 _ _ (fetch_frontierHead 1 (by decide) s1 (by rw [p1])) (ord_addi s1 _ _ _),
        ht_run,
        eval_record_step_one oracle t t1 _ _ (fetch_frontierTail 0 (by decide) t (by rw [ht_pc])) (ord_addi t _ _ _),
        eval_record_step_one oracle t1 t2 _ _ (fetch_frontierTail 1 (by decide) t1 (by rw [pt1])) (ord_beq t1 _ _ _),
        hrc_run]
    cases ex; simp only [Execution.charge, cyc_frontierHead 0 (by decide), cyc_frontierHead 1 (by decide), cyc_frontierTail 0 (by decide), cyc_frontierTail 1 (by decide), List.append_nil, Nat.add_zero, Nat.zero_add, Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]
    omega
  · intro hacc
    simp only [Execution.charge] at hacc
    obtain ⟨hx2122_t2, hroot_t2⟩ := hrc_iff.mp hacc
    have hx2122 : s.getReg .x21 = s.getReg .x22 := by
      have h21 := ht2_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h22 := ht2_reg .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rwa [h21, h22] at hx2122_t2
    refine ⟨hx2122, fun hm1 g hg1 hg2 hmg => ?_⟩
    have hlog1 : Nat.log2 1 = 0 := rfl
    have hsub1 : inSubtree 1 g := ⟨8, by omega⟩
    have hp := ht_paths hm1 g hg1 hg2 hsub1 hmg
    rw [hlog1, Nat.sub_zero] at hp
    have h_g_eq : readBuf32 s2 (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g) :=
      readBuffer_congr s2 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs2_mem])
    have h_n1_eq : readBuf32 t (NODE_BUF + 32 * 1) = readBuf32 t2 (NODE_BUF + 32) :=
      readBuffer_congr t t2 _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht2_mem])
    have h_rt_eq : readBuf32 t2 rootPtr = readBuf32 s rootPtr := by
      rw [show readBuf32 t2 rootPtr = readBuf32 t rootPtr from readBuffer_congr t2 t _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht2_mem]),
          ht_out_fr rootPtr hroot_out hroot_fit,
          show readBuf32 s2 rootPtr = readBuf32 s rootPtr from readBuffer_congr s2 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs2_mem])]
    rw [h_g_eq, h_n1_eq, hroot_t2, h_rt_eq] at hp
    exact hp

/-! ### Reachable 8-bit grind fallback (`ch[1163..1220]`, when `x22 = 13824502336`) -/

def grindHeadInstrs : List Instr := [
  .ADDI .x7 .x26 (BitVec.ofNat 12 2047),
  .LD .x28 .x7 (BitVec.ofNat 12 2041),
  .LD .x29 .x7 (BitVec.ofNat 12 2033),
  .ADDI .x6 .x0 (BitVec.ofNat 12 511),
  .BEQ .x28 .x0 (BitVec.ofNat 13 16),
  .BNE .x29 .x0 (BitVec.ofNat 13 4960),
  .ADDI .x6 .x0 (BitVec.ofNat 12 510),
  .JAL .x0 (BitVec.ofNat 21 12),
  .BNE .x29 .x0 (BitVec.ofNat 13 8),
  .ADDI .x6 .x0 (BitVec.ofNat 12 255),
  .ADDI .x18 .x6 (BitVec.ofNat 12 0),
  .ADDI .x19 .x0 (BitVec.ofNat 12 1),
  .ADDI .x5 .x0 (BitVec.ofNat 12 0),
  .ADDI .x11 .x0 (BitVec.ofNat 12 64),
  .ADDI .x13 .x0 (BitVec.ofNat 12 0),
  .SLLI .x7 .x18 (BitVec.ofNat 6 5),
  .ADD .x7 .x25 .x7,
  .LHU .x28 .x7 (BitVec.ofNat 12 28),
  .ANDI .x28 .x28 (BitVec.ofNat 12 63),
  .SLLI .x29 .x19 (BitVec.ofNat 6 6),
  .OR .x28 .x28 .x29,
  .SH .x7 .x28 (BitVec.ofNat 12 28)
]
theorem grindHeadInstrs_len : grindHeadInstrs.length = 22 := rfl
theorem grindHeadInstrs_dec :
    checkDec ((List.range 22).map (fun j => cword (1167 + j))) grindHeadInstrs = true := by
  decide +kernel
theorem fetch_grindHead (j : Nat) (hj : j < 22) (s : MachineState) (pc : s.pc = wordPC (1167 + j)) :
    fetch cimg s = some (.base (grindHeadInstrs.getD j .EBREAK)) :=
  fetch_from_slice 1167 grindHeadInstrs (by simp [grindHeadInstrs_len]) grindHeadInstrs_dec j
    (by rw [grindHeadInstrs_len]; exact hj) s pc

def grindBodyInstrs : List Instr := [
  .ADDI .x6 .x18 (BitVec.ofNat 12 0),
  .SRLI .x6 .x6 (BitVec.ofNat 6 1),
  .SLLI .x10 .x6 (BitVec.ofNat 6 6),
  .ADD .x10 .x25 .x10,
  .SLLI .x12 .x6 (BitVec.ofNat 6 5),
  .ADD .x12 .x25 .x12,
  .ECALL,
  .LHU .x31 .x12 (BitVec.ofNat 12 28),
  .SLLI .x31 .x31 (BitVec.ofNat 6 50),
  .SRLI .x31 .x31 (BitVec.ofNat 6 50),
  .SW .x12 .x31 (BitVec.ofNat 12 28),
  .ADDI .x7 .x0 (BitVec.ofNat 12 1),
  .BNE .x6 .x7 (BitVec.ofNat 13 8148),
  .LD .x29 .x25 (BitVec.ofNat 12 32),
  .LD .x30 .x9 (BitVec.ofNat 12 0),
  .BNE .x29 .x30 (BitVec.ofNat 13 52),
  .LD .x29 .x25 (BitVec.ofNat 12 40),
  .LD .x30 .x9 (BitVec.ofNat 12 8),
  .BNE .x29 .x30 (BitVec.ofNat 13 40),
  .LD .x29 .x25 (BitVec.ofNat 12 48),
  .LD .x30 .x9 (BitVec.ofNat 12 16),
  .BNE .x29 .x30 (BitVec.ofNat 13 28),
  .LD .x29 .x25 (BitVec.ofNat 12 56),
  .LD .x30 .x9 (BitVec.ofNat 12 24),
  .BNE .x29 .x30 (BitVec.ofNat 13 16),
  .ADDI .x5 .x0 (BitVec.ofNat 12 1),
  .ADDI .x10 .x0 (BitVec.ofNat 12 0),
  .ECALL,
  .ADDI .x19 .x19 (BitVec.ofNat 12 1),
  .ADDI .x7 .x0 (BitVec.ofNat 12 256),
  .BNE .x19 .x7 (BitVec.ofNat 13 8044),
  .JAL .x0 (BitVec.ofNat 21 2093728)
]
theorem grindBodyInstrs_len : grindBodyInstrs.length = 32 := rfl
theorem grindBodyInstrs_dec :
    checkDec ((List.range 32).map (fun j => cword (1189 + j))) grindBodyInstrs = true := by
  decide +kernel
theorem fetch_grindBody (j : Nat) (hj : j < 32) (s : MachineState) (pc : s.pc = wordPC (1189 + j)) :
    fetch cimg s = some (.base (grindBodyInstrs.getD j .EBREAK)) :=
  fetch_from_slice 1189 grindBodyInstrs (by simp [grindBodyInstrs_len]) grindBodyInstrs_dec j
    (by rw [grindBodyInstrs_len]; exact hj) s pc

private theorem fetch_gh (j : Nat) (instr : Instr) (hj : j < 22)
    (heq : grindHeadInstrs.getD j .EBREAK = instr) (s : MachineState) (pc : s.pc = wordPC (1167 + j)) :
    fetch cimg s = some (.base instr) := by
  rw [← heq]; exact fetch_grindHead j hj s pc

private theorem fetch_gb (j : Nat) (instr : Instr) (hj : j < 32)
    (heq : grindBodyInstrs.getD j .EBREAK = instr) (s : MachineState) (pc : s.pc = wordPC (1189 + j)) :
    fetch cimg s = some (.base instr) := by
  rw [← heq]; exact fetch_grindBody j hj s pc

private theorem fetch_rt (j : Nat) (instr : Instr) (hj : j < 4)
    (heq : rejTailInstrs.getD j .EBREAK = instr) (s : MachineState) (pc : s.pc = wordPC (1163 + j)) :
    fetch cimg s = some (.base instr) := by
  rw [← heq]; exact fetch_rejTail j hj s pc

private theorem se13_neg (src dst imm : Nat) (hlt : imm < 2 ^ 13) (hge : 2 ^ 13 ≤ 2 * imm)
    (hsum : 4 * src + imm = 4 * dst + 8192) (hsrc : 4096 + 4 * src < 2 ^ 64)
    (hdst : 4096 + 4 * dst < 2 ^ 64) :
    wordPC src + signExtend13 (BitVec.ofNat 13 imm) = wordPC dst := by
  have hval : signExtend13 (BitVec.ofNat 13 imm) = BitVec.ofNat 64 (2 ^ 64 - (8192 - imm)) := by
    unfold signExtend13; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 13 imm).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hge
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  rw [hval]; unfold wordPC; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsrc, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - (8192 - imm) < 2 ^ 64),
      Nat.mod_eq_of_lt hdst]; omega

private theorem se13_1172_to_364 : wordPC 1172 + signExtend13 (BitVec.ofNat 13 4960) = wordPC 364 :=
  se13_neg 1172 364 4960 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem se13_1201_to_1190 : wordPC 1201 + signExtend13 (BitVec.ofNat 13 8148) = wordPC 1190 :=
  se13_neg 1201 1190 8148 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem se13_1219_to_1182 : wordPC 1219 + signExtend13 (BitVec.ofNat 13 8044) = wordPC 1182 :=
  se13_neg 1219 1182 8044 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem se21_1174_to_1177 : wordPC 1174 + signExtend21 (BitVec.ofNat 21 12) = wordPC 1177 :=
  se21_pos 1174 1177 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem se21_1220_to_364 : wordPC 1220 + signExtend21 (BitVec.ofNat 21 2093728) = wordPC 364 :=
  se21_neg 1220 364 2093728 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem gr_bne_t (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : s.getReg r1 ≠ s.getReg r2) :
    execInstrBr s (.BNE r1 r2 imm) = s.setPC (s.pc + signExtend13 imm) := by
  dsimp only [execInstrBr]; rw [if_pos (bne_iff_ne.mpr h)]

private theorem gr_bne_nt (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : s.getReg r1 = s.getReg r2) :
    execInstrBr s (.BNE r1 r2 imm) = s.setPC (s.pc + 4) := by
  dsimp only [execInstrBr]; rw [if_neg (by rw [bne_iff_ne]; exact not_not.mpr h)]

private theorem gr_beq_t (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : s.getReg r1 = s.getReg r2) :
    execInstrBr s (.BEQ r1 r2 imm) = s.setPC (s.pc + signExtend13 imm) := by
  dsimp only [execInstrBr]; rw [if_pos (beq_iff_eq.mpr h)]

private theorem gr_beq_nt (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : s.getReg r1 ≠ s.getReg r2) :
    execInstrBr s (.BEQ r1 r2 imm) = s.setPC (s.pc + 4) := by
  dsimp only [execInstrBr]; rw [if_neg (by rw [beq_iff_eq]; exact h)]

private theorem gr_eval_step_charge (oracle : Oracle) (s t : MachineState) (instr : Instr) (fuel : Nat)
    (hfetch : fetch cimg s = some (.base instr))
    (hord : ordinaryStep s (.base instr) = some t)
    (hcyc : instructionCycles (.base instr) = 1) :
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
    checkEvaluation oracle (recordRows (execute cimg (1 + fuel) s false)) =
      ((rest.1.1.charge 1 0, rest.1.2), rest.2) := by
  rw [eval_record_step_one oracle s t instr fuel hfetch hord, hcyc]

private theorem gr_charge_fold (e : Execution) (a b : Nat) :
    (e.charge b 0).charge a 0 = e.charge (a + b) 0 := by
  cases e; simp only [Execution.charge, Nat.zero_add, Execution.mk.injEq, true_and, and_true]; omega

private theorem gr_path_trans {step : Nat → Nat → State → State → Prop}
    {node height l1 l2 : Nat} {a b c : State}
    (p1 : Rows.Path step node height l1 a b)
    (p2 : Rows.Path step (node / 2 ^ l1) (height + l1) l2 b c) :
    Rows.Path step node height (l1 + l2) a c := by
  induction p1 generalizing l2 c with
  | done n h v =>
    simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero, Nat.zero_add] at p2 ⊢
    exact p2
  | @next n h l ch par root hstep htail ih =>
    have hp2 : Rows.Path step ((n / 2) / 2 ^ l) ((h + 1) + l) l2 root c := by
      rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ', show (h + 1) + l = h + (l + 1) by omega]
    have hres := ih hp2
    rw [show (l + 1) + l2 = (l + l2) + 1 by omega]
    exact Rows.Path.next hstep hres

private theorem gr_readBuffer_eq_of_bytes (s : MachineState) (a b n : Nat)
    (h : ∀ j < n, s.getByte (BitVec.ofNat 64 (a + j)) = s.getByte (BitVec.ofNat 64 (b + j))) :
    readBuffer s a n = readBuffer s b n := by
  unfold readBuffer
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

private theorem gr_readBuf32_eq_of_dwords (s : MachineState) (a b : Nat)
    (ha_al : a % 8 = 0) (ha_fit : a + 32 ≤ MEM_CAP)
    (hb_al : b % 8 = 0) (hb_fit : b + 32 ≤ MEM_CAP)
    (h : ∀ kw < 4, s.getMem (BitVec.ofNat 64 (a + 8 * kw)) = s.getMem (BitVec.ofNat 64 (b + 8 * kw))) :
    readBuf32 s a = readBuf32 s b := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  apply gr_readBuffer_eq_of_bytes s a b 32
  intro j hj
  have hkw : j / 8 < 4 := by omega
  have ha_a : alignToDword (BitVec.ofNat 64 (a + j)) = BitVec.ofNat 64 (a + 8 * (j / 8)) := by
    rw [alignToDword_ofNat_lt _ (by omega)]; congr 1; omega
  have hb_a : alignToDword (BitVec.ofNat 64 (b + j)) = BitVec.ofNat 64 (b + 8 * (j / 8)) := by
    rw [alignToDword_ofNat_lt _ (by omega)]; congr 1; omega
  have ha_bo : byteOffset (BitVec.ofNat 64 (a + j)) = j % 8 := by
    rw [byteOffset_ofNat_lt _ (by omega)]; omega
  have hb_bo : byteOffset (BitVec.ofNat 64 (b + j)) = j % 8 := by
    rw [byteOffset_ofNat_lt _ (by omega)]; omega
  unfold MachineState.getByte
  rw [ha_a, hb_a, ha_bo, hb_bo, h (j / 8) hkw]

private theorem gr_readBuf32_mem_congr (t s : MachineState) (addr : Nat) (hmem : t.mem = s.mem) :
    readBuf32 t addr = readBuf32 s addr :=
  readBuffer_congr t s addr 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hmem])

private theorem extractByte_replaceHalfword_hi (w : Word) (h : BitVec 16) (idx : Nat)
    (hidx : idx = 6 ∨ idx = 7) :
    extractByte (replaceHalfword w 2 h) idx = extractByte w idx := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold extractByte replaceHalfword
  have hge : 48 ≤ idx * 8 + j := by rcases hidx with rfl | rfl <;> omega
  have hlt64 : idx * 8 + j < 64 := by rcases hidx with rfl | rfl <;> omega
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
             BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.getLsbD_setWidth,
             show ¬ (idx * 8 + j < 32) by omega, decide_false, Bool.false_and,
             Bool.false_or, Bool.or_false, hlt64]
  have htb : (65535 : Nat).testBit (idx * 8 + j - 32) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 65535 < 2 ^ 16 by decide) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have htb_w : h.getLsbD (idx * 8 + j - 32) = false := by
    have hlt_h : h.toNat < 2 ^ (idx * 8 + j - 32) :=
      lt_of_lt_of_le h.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact Nat.testBit_lt_two_pow hlt_h
  have hmask : (18446462603027808255#64).getLsbD (idx * 8 + j) = true := by
    have : idx * 8 + j ∈ Finset.Ico 48 64 := Finset.mem_Ico.mpr ⟨hge, hlt64⟩
    rcases hidx with rfl | rfl <;> interval_cases j <;> decide
  simp [htb, htb_w, hmask]

private theorem gr_tweak_step (oracle : Oracle) (s : MachineState) (target : Nat)
    (ht_lt : target < 512)
    (hpc : s.pc = wordPC 1182)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 target)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF) :
    ∃ t : MachineState,
      t.pc = wordPC 1190 ∧
      t.getReg .x6 = BitVec.ofNat 64 target ∧
      (∀ n, n < 512 → n ≠ target → readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
      (readBuf32 t (NODE_BUF + 32 * target)).extractLsb' 240 16 =
        (readBuf32 s (NODE_BUF + 32 * target)).extractLsb' 240 16 ∧
      (∀ addr, addr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ addr → addr + 32 ≤ MEM_CAP →
        readBuf32 t addr = readBuf32 s addr) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      (∀ fuel,
        let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
        checkEvaluation oracle (recordRows (execute cimg (8 + fuel) s false)) =
          ((rest.1.1.charge 8 0, rest.1.2), rest.2)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  let s1 := execInstrBr s (.SLLI .x7 .x18 (BitVec.ofNat 6 5))
  let s2 := execInstrBr s1 (.ADD .x7 .x25 .x7)
  let s3 := execInstrBr s2 (.LHU .x28 .x7 (BitVec.ofNat 12 28))
  let s4 := execInstrBr s3 (.ANDI .x28 .x28 (BitVec.ofNat 12 63))
  let s5 := execInstrBr s4 (.SLLI .x29 .x19 (BitVec.ofNat 6 6))
  let s6 := execInstrBr s5 (.OR .x28 .x28 .x29)
  let s7 := execInstrBr s6 (.SH .x7 .x28 (BitVec.ofNat 12 28))
  let t := execInstrBr s7 (.ADDI .x6 .x18 (BitVec.ofNat 12 0))
  have p1 : s1.pc = wordPC 1183 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 1184 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 1185 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  have p4 : s4.pc = wordPC 1186 := by dsimp only [s4, execInstrBr]; rw [pc_setPC, p3, wordPC_add4]
  have p5 : s5.pc = wordPC 1187 := by dsimp only [s5, execInstrBr]; rw [pc_setPC, p4, wordPC_add4]
  have p6 : s6.pc = wordPC 1188 := by dsimp only [s6, execInstrBr]; rw [pc_setPC, p5, wordPC_add4]
  have p7 : s7.pc = wordPC 1189 := by dsimp only [s7, execInstrBr]; rw [pc_setPC, p6, wordPC_add4]
  have pt : t.pc = wordPC 1190 := by dsimp only [t, execInstrBr]; rw [pc_setPC, p7, wordPC_add4]
  have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 (32 * target) := by
    dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hx18]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : target < 2 ^ 64), Nat.shiftLeft_eq, show 2 ^ 5 = 32 by norm_num,
        Nat.mod_eq_of_lt (by omega : target * 32 < 2 ^ 64)];
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 32 * target < 2 ^ 64 by omega)]; omega
  have hs1_25 : s1.getReg .x25 = BitVec.ofNat 64 NODE_BUF := by
    dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x7), hx25]
  have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 (NODE_BUF + 32 * target) := by
    dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hs1_25, hs1_7, ← BitVec.ofNat_add]
  have hs6_7 : s6.getReg .x7 = BitVec.ofNat 64 (NODE_BUF + 32 * target) := by
    have h3 : s3.getReg .x7 = s2.getReg .x7 := by dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x28)]
    have h4 : s4.getReg .x7 = s3.getReg .x7 := by dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x28)]
    have h5 : s5.getReg .x7 = s4.getReg .x7 := by dsimp only [s5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x29)]
    have h6 : s6.getReg .x7 = s5.getReg .x7 := by dsimp only [s6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x28)]
    rw [h6, h5, h4, h3, hs2_7]
  have haddr2 : s2.getReg .x7 + signExtend12 (BitVec.ofNat 12 28) = BitVec.ofNat 64 (NODE_BUF + 32 * target + 28) := by
    rw [hs2_7, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add]
  have haddr6 : s6.getReg .x7 + signExtend12 (BitVec.ofNat 12 28) = BitVec.ofNat 64 (NODE_BUF + 32 * target + 28) := by
    rw [hs6_7, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add]
  have hal_t : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * target + 28)) = BitVec.ofNat 64 (NODE_BUF + 32 * target + 24) := by
    rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; congr 1; unfold NODE_BUF; omega
  have hs6_mem : s6.mem = s.mem := by
    have h1 : s1.mem = s.mem := by dsimp only [s1, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h2 : s2.mem = s1.mem := by dsimp only [s2, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h3 : s3.mem = s2.mem := by dsimp only [s3, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h4 : s4.mem = s3.mem := by dsimp only [s4, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h5 : s5.mem = s4.mem := by dsimp only [s5, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h6 : s6.mem = s5.mem := by dsimp only [s6, execInstrBr]; rw [mem_setPC, mem_setReg]
    rw [h6, h5, h4, h3, h2, h1]
  have ht_mem_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 (NODE_BUF + 32 * target + 24) → t.getMem a = s.getMem a := by
    intro a hne
    have htm : t.mem = s7.mem := by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h7m : ∃ w, s7.mem = (s6.setMem (BitVec.ofNat 64 (NODE_BUF + 32 * target + 24)) w).mem := by
      dsimp only [s7, execInstrBr]; rw [mem_setPC]; unfold MachineState.setHalfword
      rw [haddr6, hal_t]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := h7m
    unfold MachineState.getMem; rw [htm, hw]
    exact (MachineState.getMem_setMem_ne hne).trans (by simp [MachineState.getMem, hs6_mem])
  have hs7_reg : ∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s7.getReg r = s.getReg r := by
    intro r h7 h28 h29
    have h7r : s7.getReg r = s6.getReg r := by dsimp only [s7, execInstrBr]; rw [getReg_setPC]; unfold MachineState.setHalfword; rw [getReg_setMem]
    have h6r : s6.getReg r = s5.getReg r := by dsimp only [s6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
    have h5r : s5.getReg r = s4.getReg r := by dsimp only [s5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h29]
    have h4r : s4.getReg r = s3.getReg r := by dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
    have h3r : s3.getReg r = s2.getReg r := by dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
    have h2r : s2.getReg r = s1.getReg r := by dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
    have h1r : s1.getReg r = s.getReg r := by dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
    rw [h7r, h6r, h5r, h4r, h3r, h2r, h1r]
  have ht_x6 : t.getReg .x6 = BitVec.ofNat 64 target := by
    dsimp only [t, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0),
        hs7_reg .x18 (by decide) (by decide) (by decide), hx18, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have ht_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → t.getReg r = s.getReg r := by
    intro r h6 h7 h28 h29
    dsimp only [t, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6]
    exact hs7_reg r h7 h28 h29
  have htag_target : (readBuf32 t (NODE_BUF + 32 * target)).extractLsb' 240 16 =
      (readBuf32 s (NODE_BUF + 32 * target)).extractLsb' 240 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hlt256 : 240 + j < 256 := by omega
    have hne_lhs : 240 + j < 256 := hlt256
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
        show decide (j < 16) = true by simp [hj], Bool.true_and, Bool.true_and,
        BitVec.getLsbD_eq_getElem, BitVec.getLsbD_eq_getElem]
    rw [show (readBuf32 t (NODE_BUF + 32 * target))[240 + j] = (readBuf32 t (NODE_BUF + 32 * target)).toNat.testBit (240 + j) from rfl,
        show (readBuf32 s (NODE_BUF + 32 * target))[240 + j] = (readBuf32 s (NODE_BUF + 32 * target)).toNat.testBit (240 + j) from rfl]
    change (readBuffer t (NODE_BUF + 32 * target) 32).toNat.testBit (240 + j) =
           (readBuffer s (NODE_BUF + 32 * target) 32).toNat.testBit (240 + j)
    rw [readBuffer_testBit t (NODE_BUF + 32 * target) 32 (240 + j) (by omega),
        readBuffer_testBit s (NODE_BUF + 32 * target) 32 (240 + j) (by omega)]
    have hidx : (240 + j) / 8 = 30 ∨ (240 + j) / 8 = 31 := by omega
    have hbyte_eq : t.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * target + (240 + j) / 8)) =
        s.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * target + (240 + j) / 8)) := by
      have htm : t.mem = s7.mem := by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg]
      have hbo : byteOffset (BitVec.ofNat 64 (NODE_BUF + 32 * target + (240 + j) / 8)) = 6 ∨
                 byteOffset (BitVec.ofNat 64 (NODE_BUF + 32 * target + (240 + j) / 8)) = 7 := by
        rw [byteOffset_ofNat_lt _ (by unfold NODE_BUF; omega)]; unfold NODE_BUF; omega
      have hal : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * target + (240 + j) / 8)) =
                 BitVec.ofNat 64 (NODE_BUF + 32 * target + 24) := by
        rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; congr 1; unfold NODE_BUF; omega
      have hbo6 : byteOffset (BitVec.ofNat 64 (NODE_BUF + 32 * target + 28)) / 2 = 2 := by
        rw [byteOffset_ofNat_lt _ (by unfold NODE_BUF; omega)]; unfold NODE_BUF; omega
      unfold MachineState.getByte
      rw [hal]
      have hgm : t.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * target + 24)) =
          replaceHalfword (s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * target + 24))) 2
            ((s6.getReg .x28).truncate 16) := by
        unfold MachineState.getMem; rw [htm]
        dsimp only [s7, execInstrBr]; rw [mem_setPC]; unfold MachineState.setHalfword
        rw [haddr6, hal_t, hbo6]
        change ((s6.setMem (BitVec.ofNat 64 (NODE_BUF + 32 * target + 24)) _).getMem _) = _
        rw [MachineState.getMem_setMem_eq]
        simp only [MachineState.getMem, hs6_mem]
      rw [hgm]
      exact extractByte_replaceHalfword_hi _ _ _ hbo
    rw [hbyte_eq]
    all_goals exact hlt256
  refine ⟨t, pt, ht_x6, ?_, htag_target, ?_, ht_reg, ?_⟩
  · intro n hn hnt; apply readBuffer_congr; intro i hi
    have hne : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * target + 24) := by
      rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq
      have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold NODE_BUF; omega)),
          Nat.mod_eq_of_lt (show NODE_BUF + 32 * target + 24 < 2 ^ 64 by unfold NODE_BUF; omega)] at htn; omega
    unfold MachineState.getByte; rw [ht_mem_ne _ hne]
  · intro addr hout hfit; apply readBuffer_congr; intro i hi
    have hne : alignToDword (BitVec.ofNat 64 (addr + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * target + 24) := by
      rw [alignToDword_ofNat_lt _ (by omega)]; intro heq
      have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by omega)),
          Nat.mod_eq_of_lt (show NODE_BUF + 32 * target + 24 < 2 ^ 64 by unfold NODE_BUF; omega)] at htn
      unfold NODE_BUF at htn hout; omega
    unfold MachineState.getByte; rw [ht_mem_ne _ hne]
  · intro fuel
    have htn2 : (s2.getReg .x7 + signExtend12 (BitVec.ofNat 12 28)).toNat = NODE_BUF + 32 * target + 28 := by
      rw [haddr2, BitVec.toNat_ofNat]; unfold NODE_BUF; omega
    have htn6 : (s6.getReg .x7 + signExtend12 (BitVec.ofNat 12 28)).toNat = NODE_BUF + 32 * target + 28 := by
      rw [haddr6, BitVec.toNat_ofNat]; unfold NODE_BUF; omega
    rw [show 8 + fuel = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + fuel))))))) by omega,
        gr_eval_step_charge oracle s s1 _ _ (fetch_gh 15 (.SLLI .x7 .x18 (BitVec.ofNat 6 5)) (by decide) rfl s (by rw [hpc])) (ord_slli s _ _ _) rfl,
        gr_eval_step_charge oracle s1 s2 _ _ (fetch_gh 16 (.ADD .x7 .x25 .x7) (by decide) rfl s1 (by rw [p1])) (ord_add s1 _ _ _) rfl,
        gr_eval_step_charge oracle s2 s3 _ _ (fetch_gh 17 (.LHU .x28 .x7 (BitVec.ofNat 12 28)) (by decide) rfl s2 (by rw [p2]))
          (ord_lhu s2 _ _ _ (by rw [htn2]; unfold NODE_BUF; omega) (by rw [htn2]; unfold NODE_BUF; omega)) rfl,
        gr_eval_step_charge oracle s3 s4 _ _ (fetch_gh 18 (.ANDI .x28 .x28 (BitVec.ofNat 12 63)) (by decide) rfl s3 (by rw [p3])) (ord_andi s3 _ _ _) rfl,
        gr_eval_step_charge oracle s4 s5 _ _ (fetch_gh 19 (.SLLI .x29 .x19 (BitVec.ofNat 6 6)) (by decide) rfl s4 (by rw [p4])) (ord_slli s4 _ _ _) rfl,
        gr_eval_step_charge oracle s5 s6 _ _ (fetch_gh 20 (.OR .x28 .x28 .x29) (by decide) rfl s5 (by rw [p5])) (ord_or s5 _ _ _) rfl,
        gr_eval_step_charge oracle s6 s7 _ _ (fetch_gh 21 (.SH .x7 .x28 (BitVec.ofNat 12 28)) (by decide) rfl s6 (by rw [p6]))
          (ord_sh s6 _ _ _ (by rw [htn6]; unfold NODE_BUF; omega) (by rw [htn6]; unfold NODE_BUF; omega)) rfl,
        gr_eval_step_charge oracle s7 t _ _ (fetch_gb 0 (.ADDI .x6 .x18 (BitVec.ofNat 12 0)) (by decide) rfl s7 (by rw [p7])) (ord_addi s7 _ _ _) rfl]
    simp only [gr_charge_fold, Nat.reduceAdd]

private theorem gr_spine_step (oracle : Oracle) (s : MachineState) (child p : Nat)
    (hdiv : child / 2 = p) (hch_lt : child < 512) (hp1 : 1 ≤ p) (hp256 : p < 256)
    (hpc : s.pc = wordPC 1190)
    (hx5 : s.getReg .x5 = 0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 child)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hcan_nodes : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0) :
    let leftV := readBuf32 s (NODE_BUF + 32 * (2 * p))
    let rightV := readBuf32 s (NODE_BUF + 32 * (2 * p + 1))
    let key := pathPair (2 * p) leftV rightV
    let parentV := narrowStore (oracle.compression key)
    let row := PublicRow.compression key (oracle.compression key)
    ∃ t : MachineState,
      t.pc = (if p = 1 then wordPC 1202 else wordPC 1190) ∧
      t.getReg .x6 = BitVec.ofNat 64 p ∧
      readBuf32 t (NODE_BUF + 32 * p) = parentV ∧
      StepAt [row] .narrow (2 * p) leftV parentV ∧
      StepAt [row] .narrow (2 * p + 1) rightV parentV ∧
      (∀ n, n < 512 → n ≠ p → readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
      (∀ addr, addr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ addr → addr + 32 ≤ MEM_CAP →
        readBuf32 t addr = readBuf32 s addr) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ fuel,
        let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
        checkEvaluation oracle (recordRows (execute cimg (12 + fuel) s false)) =
          ((rest.1.1.charge (11 + COMPRESSION_CYCLES) 1, row :: rest.1.2), 1 + rest.2)) := by
  intro leftV rightV key parentV row
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hmb : MEMORY_BYTES = 2 ^ 36 := rfl
  let s1 := execInstrBr s (.SRLI .x6 .x6 (BitVec.ofNat 6 1))
  let s2 := execInstrBr s1 (.SLLI .x10 .x6 (BitVec.ofNat 6 6))
  let s3 := execInstrBr s2 (.ADD .x10 .x25 .x10)
  let s4 := execInstrBr s3 (.SLLI .x12 .x6 (BitVec.ofNat 6 5))
  let s5 := execInstrBr s4 (.ADD .x12 .x25 .x12)
  have p1 : s1.pc = wordPC 1191 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 1192 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 1193 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  have p4 : s4.pc = wordPC 1194 := by dsimp only [s4, execInstrBr]; rw [pc_setPC, p3, wordPC_add4]
  have p5 : s5.pc = wordPC 1195 := by dsimp only [s5, execInstrBr]; rw [pc_setPC, p4, wordPC_add4]
  have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 p := by
    dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), hx6]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : child < 2 ^ 64), Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 by norm_num,
        hdiv]; exact (Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)).symm
  have hs5_6 : s5.getReg .x6 = BitVec.ofNat 64 p := by
    have h2 : s2.getReg .x6 = s1.getReg .x6 := by dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x10)]
    have h3 : s3.getReg .x6 = s2.getReg .x6 := by dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x10)]
    have h4 : s4.getReg .x6 = s3.getReg .x6 := by dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x12)]
    have h5 : s5.getReg .x6 = s4.getReg .x6 := by dsimp only [s5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x12)]
    rw [h5, h4, h3, h2, hs1_6]
  have hs5_reg : ∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → s5.getReg r = s.getReg r := by
    intro r h6 h10 h12
    have h5 : s5.getReg r = s4.getReg r := by dsimp only [s5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h12]
    have h4 : s4.getReg r = s3.getReg r := by dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h12]
    have h3 : s3.getReg r = s2.getReg r := by dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h10]
    have h2 : s2.getReg r = s1.getReg r := by dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h10]
    have h1 : s1.getReg r = s.getReg r := by dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6]
    rw [h5, h4, h3, h2, h1]
  have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 (NODE_BUF + 64 * p) := by
    have h2_10 : s2.getReg .x10 = BitVec.ofNat 64 (64 * p) := by
      dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), hs1_6]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 6 % 2 ^ 6 = 6 by norm_num,
          Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.shiftLeft_eq, show 2 ^ 6 = 64 by norm_num,
          Nat.mod_eq_of_lt (by omega : p * 64 < 2 ^ 64),
          Nat.mod_eq_of_lt (show 64 * p < 2 ^ 64 by omega)]
      omega
    have h2_25 : s2.getReg .x25 = BitVec.ofNat 64 NODE_BUF := by
      have ha : s2.getReg .x25 = s1.getReg .x25 := by dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x10)]
      have hb : s1.getReg .x25 = s.getReg .x25 := by dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x6)]
      rw [ha, hb, hx25]
    have h3_10 : s3.getReg .x10 = BitVec.ofNat 64 (NODE_BUF + 64 * p) := by
      dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), h2_25, h2_10, ← BitVec.ofNat_add]
    have h4 : s4.getReg .x10 = s3.getReg .x10 := by dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x12)]
    have h5 : s5.getReg .x10 = s4.getReg .x10 := by dsimp only [s5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x12)]
    rw [h5, h4, h3_10]
  have hs5_12 : s5.getReg .x12 = BitVec.ofNat 64 (NODE_BUF + 32 * p) := by
    have h3_6 : s3.getReg .x6 = BitVec.ofNat 64 p := by
      have ha : s3.getReg .x6 = s2.getReg .x6 := by dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x10)]
      have hb : s2.getReg .x6 = s1.getReg .x6 := by dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x10)]
      rw [ha, hb, hs1_6]
    have h4_12 : s4.getReg .x12 = BitVec.ofNat 64 (32 * p) := by
      dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), h3_6]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 5 % 2 ^ 6 = 5 by norm_num,
          Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.shiftLeft_eq, show 2 ^ 5 = 32 by norm_num,
          Nat.mod_eq_of_lt (by omega : p * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (show 32 * p < 2 ^ 64 by omega)]
      omega
    have h4_25 : s4.getReg .x25 = BitVec.ofNat 64 NODE_BUF := by
      have ha : s4.getReg .x25 = s3.getReg .x25 := by dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x12)]
      have hb : s3.getReg .x25 = s2.getReg .x25 := by dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x10)]
      have hc : s2.getReg .x25 = s1.getReg .x25 := by dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x10)]
      have hd : s1.getReg .x25 = s.getReg .x25 := by dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x6)]
      rw [ha, hb, hc, hd, hx25]
    dsimp only [s5, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), h4_25, h4_12, ← BitVec.ofNat_add]
  have hs5_mem : s5.mem = s.mem := rfl
  have hs5_key : readBuffer s5 (NODE_BUF + 64 * p) 64 = key := by
    change readBuf64 s5 (NODE_BUF + 64 * p) = key
    rw [readBuffer_split64 s5 (NODE_BUF + 64 * p)]
    have hlo : readBuf32 s5 (NODE_BUF + 64 * p) = leftV := by
      rw [show NODE_BUF + 64 * p = NODE_BUF + 32 * (2 * p) by omega]
      exact gr_readBuf32_mem_congr s5 s _ hs5_mem
    have hhi : readBuf32 s5 (NODE_BUF + 64 * p + 32) = rightV := by
      rw [show NODE_BUF + 64 * p + 32 = NODE_BUF + 32 * (2 * p + 1) by omega]
      exact gr_readBuf32_mem_congr s5 s _ hs5_mem
    rw [hlo, hhi]; dsimp only [key, pathPair]; simp [show (2 * p) % 2 = 0 by omega]
  let ans := oracle.compression key
  let s6 := writeBits s5 (BitVec.ofNat 64 (NODE_BUF + 32 * p)) ans
  have p6 : s6.pc = wordPC 1196 := by dsimp only [s6, writeBits]; rw [pc_setPC, p5, wordPC_add4]
  have hs6_12 : s6.getReg .x12 = BitVec.ofNat 64 (NODE_BUF + 32 * p) :=
    (writeBits_getReg s5 (NODE_BUF + 32 * p) ans .x12).trans hs5_12
  have hs6_out : readBuf32 s6 (NODE_BUF + 32 * p) = ans :=
    writeBits_readBuf32_at s5 (NODE_BUF + 32 * p) ans (by unfold NODE_BUF; omega) (by unfold NODE_BUF; omega)
  have hm := mask_d7_effect s6 (NODE_BUF + 32 * p) (by unfold NODE_BUF; omega) (by unfold NODE_BUF; omega) hs6_12
  let m1 := execInstrBr s6 (.LHU .x31 .x12 (BitVec.ofNat 12 28))
  let m2 := execInstrBr m1 (.SLLI .x31 .x31 (BitVec.ofNat 6 50))
  let m3 := execInstrBr m2 (.SRLI .x31 .x31 (BitVec.ofNat 6 50))
  let m4 := execInstrBr m3 (.SW .x12 .x31 (BitVec.ofNat 12 28))
  let s7 := execInstrBr m4 (.ADDI .x7 .x0 (BitVec.ofNat 12 1))
  let t := execInstrBr s7 (.BNE .x6 .x7 (BitVec.ofNat 13 8148))
  have pm1 : m1.pc = wordPC 1197 := by dsimp only [m1, execInstrBr]; rw [pc_setPC, p6, wordPC_add4]
  have pm2 : m2.pc = wordPC 1198 := by dsimp only [m2, execInstrBr]; rw [pc_setPC, pm1, wordPC_add4]
  have pm3 : m3.pc = wordPC 1199 := by dsimp only [m3, execInstrBr]; rw [pc_setPC, pm2, wordPC_add4]
  have pm4 : m4.pc = wordPC 1200 := by dsimp only [m4, execInstrBr]; rw [pc_setPC, pm3, wordPC_add4]
  have p7 : s7.pc = wordPC 1201 := by dsimp only [s7, execInstrBr]; rw [pc_setPC, pm4, wordPC_add4]
  have hs7_6 : s7.getReg .x6 = BitVec.ofNat 64 p := by
    dsimp only [s7, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), hm.2.2 .x6 (by decide)]
    exact (writeBits_getReg s5 (NODE_BUF + 32 * p) ans .x6).trans hs5_6
  have hs7_7 : s7.getReg .x7 = 1#64 := by
    dsimp only [s7, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
  have ht_pc : t.pc = (if p = 1 then wordPC 1202 else wordPC 1190) := by
    by_cases hp_eq : p = 1
    · have hreg_eq : s7.getReg .x6 = s7.getReg .x7 := by rw [hs7_6, hs7_7, hp_eq]
      rw [if_pos hp_eq, show t = s7.setPC (s7.pc + 4) from gr_bne_nt s7 _ _ _ hreg_eq, pc_setPC, p7, wordPC_add4]
    · have hreg_ne : s7.getReg .x6 ≠ s7.getReg .x7 := by
        rw [hs7_6, hs7_7]; intro heq
        have htn := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)] at htn
        exact hp_eq htn
      rw [if_neg hp_eq, show t = s7.setPC (s7.pc + signExtend13 (BitVec.ofNat 13 8148)) from gr_bne_t s7 _ _ _ hreg_ne, pc_setPC, p7]
      exact se13_1201_to_1190
  have ht_mem : t.mem = m4.mem := by
    have h1 : t.mem = s7.mem := by dsimp only [t, execInstrBr]; split <;> rw [mem_setPC]
    have h2 : s7.mem = m4.mem := by dsimp only [s7, execInstrBr]; rw [mem_setPC, mem_setReg]
    rw [h1, h2]
  have ht_out : readBuf32 t (NODE_BUF + 32 * p) = parentV := by
    rw [gr_readBuf32_mem_congr t m4 _ ht_mem, hm.1, hs6_out]
  have ht_reg_eq : ∀ r, r ≠ .x7 → t.getReg r = m4.getReg r := by
    intro r h7
    have h1 : t.getReg r = s7.getReg r := by dsimp only [t, execInstrBr]; split <;> rw [getReg_setPC]
    have h2 : s7.getReg r = m4.getReg r := by dsimp only [s7, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
    rw [h1, h2]
  have ht_6 : t.getReg .x6 = BitVec.ofNat 64 p := by
    rw [ht_reg_eq .x6 (by decide), hm.2.2 .x6 (by decide)]
    exact (writeBits_getReg s5 (NODE_BUF + 32 * p) ans .x6).trans hs5_6
  have ht_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → t.getReg r = s.getReg r := by
    intro r h6 h7 h10 h12 h31
    rw [ht_reg_eq r h7, hm.2.2 r h31]
    exact (writeBits_getReg s5 (NODE_BUF + 32 * p) ans r).trans (hs5_reg r h6 h10 h12)
  have hu_key : U key := by
    unfold U tag rightHalf
    dsimp only [key, pathPair]
    simp only [show (2 * p) % 2 = 0 by omega, ↓reduceIte, BitVec.extractLsb'_append_eq_left]
    exact hcan_nodes (2 * p + 1) (by omega) (by omega)
  have hstep_l : StepAt [row] .narrow (2 * p) leftV parentV :=
    ⟨rightV, ans, List.Mem.head _, hu_key, rfl⟩
  have hstep_r : StepAt [row] .narrow (2 * p + 1) rightV parentV := by
    have hp_eq : pathPair (2 * p + 1) rightV leftV = key := by
      dsimp only [key, pathPair]; simp [show (2 * p) % 2 = 0 by omega, show (2 * p + 1) % 2 = 1 by omega]
    refine ⟨leftV, ans, ?_, ?_, rfl⟩
    · rw [hp_eq]; exact List.Mem.head _
    · rw [hp_eq]; exact hu_key
  have hm_addr6 : (s6.getReg .x12 + signExtend12 (BitVec.ofNat 12 28)).toNat = NODE_BUF + 32 * p + 28 := by
    rw [hs6_12, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add, BitVec.toNat_ofNat]; unfold NODE_BUF; omega
  have hm_addr3 : (m3.getReg .x12 + signExtend12 (BitVec.ofNat 12 28)).toNat = NODE_BUF + 32 * p + 28 := by
    have h1 : m1.getReg .x12 = s6.getReg .x12 := by dsimp only [m1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x31)]
    have h2 : m2.getReg .x12 = m1.getReg .x12 := by dsimp only [m2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x31)]
    have h3 : m3.getReg .x12 = m2.getReg .x12 := by dsimp only [m3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x31)]
    rw [h3, h2, h1, hm_addr6]
  refine ⟨t, ht_pc, ht_6, ht_out, hstep_l, hstep_r, ?_, ?_, ht_reg, ?_⟩
  · intro n hn hnp; apply readBuffer_congr; intro i hi
    have hne_p24 : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * p + 24) := by
      rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; intro heq; have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold NODE_BUF; omega)),
          Nat.mod_eq_of_lt (show NODE_BUF + 32 * p + 24 < 2 ^ 64 by unfold NODE_BUF; omega)] at htn; omega
    have hne_pk : ∀ k < 32, alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) ≠ alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * p + k)) := by
      intro k hk heq; rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega), alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)] at heq
      have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold NODE_BUF; omega)),
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (show NODE_BUF + 32 * p + k < 2 ^ 64 by unfold NODE_BUF; omega))] at htn
      have hmod1 : (NODE_BUF + 32 * n + i) % 8 < 8 := Nat.mod_lt _ (by decide)
      have hmod2 : (NODE_BUF + 32 * p + k) % 8 < 8 := Nat.mod_lt _ (by decide)
      unfold NODE_BUF at htn
      omega
    have hgb_t : t.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) = s6.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * n + i)) := by
      unfold MachineState.getByte
      exact congrArg (fun w => extractByte w (byteOffset _)) (by unfold MachineState.getMem; rw [ht_mem]; exact hm.2.1 _ hne_p24)
    rw [hgb_t]; exact (writeBits_frame_byte s5 (NODE_BUF + 32 * p) ans _ hne_pk).trans (by simp [MachineState.getByte, MachineState.getMem, hs5_mem])
  · intro addr hout hfit; apply readBuffer_congr; intro i hi
    have hne_p24 : alignToDword (BitVec.ofNat 64 (addr + i)) ≠ BitVec.ofNat 64 (NODE_BUF + 32 * p + 24) := by
      rw [alignToDword_ofNat_lt _ (by omega)]; intro heq; have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by omega)),
          Nat.mod_eq_of_lt (show NODE_BUF + 32 * p + 24 < 2 ^ 64 by unfold NODE_BUF; omega)] at htn
      unfold NODE_BUF at htn hout; omega
    have hne_pk : ∀ k < 32, alignToDword (BitVec.ofNat 64 (addr + i)) ≠ alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * p + k)) := by
      intro k hk heq; rw [alignToDword_ofNat_lt _ (by omega), alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)] at heq
      have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by omega)),
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (show NODE_BUF + 32 * p + k < 2 ^ 64 by unfold NODE_BUF; omega))] at htn
      unfold NODE_BUF at htn hout; omega
    have hgb_t : t.getByte (BitVec.ofNat 64 (addr + i)) = s6.getByte (BitVec.ofNat 64 (addr + i)) := by
      unfold MachineState.getByte
      exact congrArg (fun w => extractByte w (byteOffset _)) (by unfold MachineState.getMem; rw [ht_mem]; exact hm.2.1 _ hne_p24)
    rw [hgb_t]; exact (writeBits_frame_byte s5 (NODE_BUF + 32 * p) ans _ hne_pk).trans (by simp [MachineState.getByte, MachineState.getMem, hs5_mem])
  · intro fuel
    rw [show 12 + fuel = 1 + (1 + (1 + (1 + (1 + (1 + (6 + fuel)))))) by omega,
        gr_eval_step_charge oracle s s1 _ _ (fetch_gb 1 (.SRLI .x6 .x6 (BitVec.ofNat 6 1)) (by decide) rfl s (by rw [hpc])) (ord_srli s _ _ _) rfl,
        gr_eval_step_charge oracle s1 s2 _ _ (fetch_gb 2 (.SLLI .x10 .x6 (BitVec.ofNat 6 6)) (by decide) rfl s1 (by rw [p1])) (ord_slli s1 _ _ _) rfl,
        gr_eval_step_charge oracle s2 s3 _ _ (fetch_gb 3 (.ADD .x10 .x25 .x10) (by decide) rfl s2 (by rw [p2])) (ord_add s2 _ _ _) rfl,
        gr_eval_step_charge oracle s3 s4 _ _ (fetch_gb 4 (.SLLI .x12 .x6 (BitVec.ofNat 6 5)) (by decide) rfl s3 (by rw [p3])) (ord_slli s3 _ _ _) rfl,
        gr_eval_step_charge oracle s4 s5 _ _ (fetch_gb 5 (.ADD .x12 .x25 .x12) (by decide) rfl s4 (by rw [p4])) (ord_add s4 _ _ _) rfl,
        eval_record_compress_at oracle s5 (NODE_BUF + 64 * p) (NODE_BUF + 32 * p) (6 + fuel)
          (fetch_gb 6 .ECALL (by decide) rfl s5 (by rw [p5]))
          ((hs5_reg .x5 (by decide) (by decide) (by decide)).trans hx5) hs5_10
          ((hs5_reg .x11 (by decide) (by decide) (by decide)).trans hx11) hs5_12
          ((hs5_reg .x13 (by decide) (by decide) (by decide)).trans hx13)
          (by unfold NODE_BUF; omega) (by unfold NODE_BUF; omega) (by unfold NODE_BUF; omega) (by unfold NODE_BUF; omega)]
    have hpost : checkEvaluation oracle (recordRows (execute cimg (6 + fuel) s6 false)) =
        (((checkEvaluation oracle (recordRows (execute cimg fuel t false))).1.1.charge 6 0,
          (checkEvaluation oracle (recordRows (execute cimg fuel t false))).1.2),
         (checkEvaluation oracle (recordRows (execute cimg fuel t false))).2) := by
      rw [show 6 + fuel = 1 + (1 + (1 + (1 + (1 + (1 + fuel))))) by omega,
          gr_eval_step_charge oracle s6 m1 _ _ (fetch_gb 7 (.LHU .x31 .x12 (BitVec.ofNat 12 28)) (by decide) rfl s6 (by rw [p6]))
            (ord_lhu s6 _ _ _ (by rw [hm_addr6]; unfold NODE_BUF; omega) (by rw [hm_addr6]; unfold NODE_BUF; omega)) rfl,
          gr_eval_step_charge oracle m1 m2 _ _ (fetch_gb 8 (.SLLI .x31 .x31 (BitVec.ofNat 6 50)) (by decide) rfl m1 (by rw [pm1])) (ord_slli m1 _ _ _) rfl,
          gr_eval_step_charge oracle m2 m3 _ _ (fetch_gb 9 (.SRLI .x31 .x31 (BitVec.ofNat 6 50)) (by decide) rfl m2 (by rw [pm2])) (ord_srli m2 _ _ _) rfl,
          gr_eval_step_charge oracle m3 m4 _ _ (fetch_gb 10 (.SW .x12 .x31 (BitVec.ofNat 12 28)) (by decide) rfl m3 (by rw [pm3]))
            (ord_sw m3 _ _ _ (by rw [hm_addr3]; unfold NODE_BUF; omega) (by rw [hm_addr3]; unfold NODE_BUF; omega)) rfl,
          gr_eval_step_charge oracle m4 s7 _ _ (fetch_gb 11 (.ADDI .x7 .x0 (BitVec.ofNat 12 1)) (by decide) rfl m4 (by rw [pm4])) (ord_addi m4 _ _ _) rfl,
          gr_eval_step_charge oracle s7 t _ _ (fetch_gb 12 (.BNE .x6 .x7 (BitVec.ofNat 13 8148)) (by decide) rfl s7 (by rw [p7])) (ord_bne s7 _ _ _) rfl]
      simp only [gr_charge_fold, Nat.reduceAdd]
    dsimp only
    rw [show readBuffer s5 (NODE_BUF + 64 * p) 64 = key from hs5_key,
        show writeBits s5 (BitVec.ofNat 64 (NODE_BUF + 32 * p)) (oracle.compression key) = s6 from rfl,
        hpost]
    cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
    | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge]; congr 3 <;> omega

private theorem gr_spine_loop (oracle : Oracle) (k : Nat) (hk : k ≤ 7)
    (s : MachineState) (child : Nat)
    (hdiv : child / 2 = 2 ^ (k + 1) - 1) (hch_lt : child < 512)
    (hpc : s.pc = wordPC 1190)
    (hx5 : s.getReg .x5 = 0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 child)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hcan_nodes : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0) :
    ∃ (t : MachineState) (rows : List PublicRow),
      t.pc = wordPC 1202 ∧
      rows.length = k + 1 ∧
      (∀ j, j ≤ k →
        Rows.Path (GradedStep rows) (2 ^ (j + 2) - 2) (21 - j) (j + 1)
          (readBuf32 s (NODE_BUF + 32 * (2 ^ (j + 2) - 2))) (readBuf32 t (NODE_BUF + 32 * 1))) ∧
      Rows.Path (GradedStep rows) (2 ^ (k + 2) - 1) (21 - k) (k + 1)
        (readBuf32 s (NODE_BUF + 32 * (2 ^ (k + 2) - 1))) (readBuf32 t (NODE_BUF + 32 * 1)) ∧
      (∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 t (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0) ∧
      (∀ n, n < 512 → (∀ j ≤ k, n ≠ 2 ^ (j + 1) - 1) →
        readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
      (∀ addr, addr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ addr → addr + 32 ≤ MEM_CAP →
        readBuf32 t addr = readBuf32 s addr) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ fuel,
        let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
        checkEvaluation oracle (recordRows (execute cimg (12 * (k + 1) + fuel) s false)) =
          ((rest.1.1.charge (11 * (k + 1) + (k + 1) * COMPRESSION_CYCLES) (k + 1), rows ++ rest.1.2), (k + 1) + rest.2)) := by
  induction k generalizing s child with
  | zero =>
    obtain ⟨t, ht_pc, _, ht_out, hstep_l, hstep_r, ht_fr, ht_out_fr, ht_reg, ht_run⟩ :=
      gr_spine_step oracle s child 1 hdiv hch_lt (by decide) (by decide) hpc hx5 hx6 hx11 hx13 hx25 hcan_nodes
    rw [if_pos rfl] at ht_pc
    let key := pathPair (2 * 1) (readBuf32 s (NODE_BUF + 32 * (2 * 1))) (readBuf32 s (NODE_BUF + 32 * (2 * 1 + 1)))
    let row := PublicRow.compression key (oracle.compression key)
    have hgrade21 : grade (21 - 0 + 1) = .narrow := by unfold grade; rw [dif_neg (by omega)]
    refine ⟨t, [row], ht_pc, rfl, ?_, ?_, ?_, ?_, ht_out_fr, ht_reg, ?_⟩
    · intro j hj; have hj0 : j = 0 := by omega
      subst hj0
      refine Path.next ?_ (Path.done _ _ _)
      unfold GradedStep; rw [hgrade21, ht_out]; exact hstep_l
    · refine Path.next ?_ (Path.done _ _ _)
      unfold GradedStep; rw [hgrade21, ht_out]; exact hstep_r
    · intro n hn1 hn2
      by_cases hn_eq : n = 1
      · subst hn_eq; rw [ht_out]; exact canonical_tag_zero (narrowStore_canonical _)
      · rw [ht_fr n hn2 hn_eq]; exact hcan_nodes n hn1 hn2
    · intro n hn hno; exact ht_fr n hn (hno 0 (le_refl 0))
    · intro fuel
      have h := ht_run fuel
      simpa only [Nat.zero_add, Nat.mul_one, Nat.one_mul, List.singleton_append] using h
  | succ k ih =>
    set p := 2 ^ (k + 2) - 1
    have hp_pow : 4 ≤ 2 ^ (k + 2) := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ k + 2); simpa using this
    have hp_lt : p < 256 := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : k + 2 ≤ 8)
      dsimp only [p]; omega
    have hp_ne1 : p ≠ 1 := by dsimp only [p]; omega
    have h2p : 2 * p = 2 ^ (k + 3) - 2 := by
      have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by
        rw [show k + 3 = (k + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      dsimp only [p]; omega
    have h2p1 : 2 * p + 1 = 2 ^ (k + 3) - 1 := by
      have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by
        rw [show k + 3 = (k + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      dsimp only [p]; omega
    obtain ⟨u, hu_pc, hu_6, hu_out, hstep_l, hstep_r, hu_fr, hu_out_fr, hu_reg, hu_run⟩ :=
      gr_spine_step oracle s child p hdiv hch_lt (by omega) hp_lt hpc hx5 hx6 hx11 hx13 hx25 hcan_nodes
    rw [if_neg hp_ne1] at hu_pc
    have hp_div : p / 2 = 2 ^ (k + 1) - 1 := by
      dsimp only [p]; rw [show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]; omega
    obtain ⟨t, rows_t, ht_pc, hrt_len, hleft_t, htop_t, ht_tags, ht_fr, ht_out_fr, ht_reg, ht_run⟩ :=
      ih (by omega) u p hp_div (by omega) hu_pc
        ((hu_reg .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5)
        hu_6
        ((hu_reg .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
        ((hu_reg .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
        ((hu_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25)
        (fun n hn1 hn2 => by
          by_cases hnp : n = p
          · subst hnp; rw [hu_out]; exact canonical_tag_zero (narrowStore_canonical _)
          · rw [hu_fr n hn2 hnp]; exact hcan_nodes n hn1 hn2)
    let key := pathPair (2 * p) (readBuf32 s (NODE_BUF + 32 * (2 * p))) (readBuf32 s (NODE_BUF + 32 * (2 * p + 1)))
    let row := PublicRow.compression key (oracle.compression key)
    have hgrade_k : grade (21 - (k + 1) + 1) = .narrow := by unfold grade; rw [dif_neg (by omega)]
    have htop_lift : Rows.Path (GradedStep (row :: rows_t)) p (21 - k) (k + 1)
        (readBuf32 u (NODE_BUF + 32 * p)) (readBuf32 t (NODE_BUF + 32 * 1)) :=
      Path.mono_step (fun _ _ _ _ => gradedStep_mono (fun v hv => List.mem_cons_of_mem row hv)) htop_t
    refine ⟨t, row :: rows_t, ht_pc, by simp [hrt_len], ?_, ?_, ht_tags, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjk : j = k + 1
      · subst hjk
        have hstep' : GradedStep (row :: rows_t) (2 ^ (k + 3) - 2) (21 - (k + 1))
            (readBuf32 s (NODE_BUF + 32 * (2 ^ (k + 3) - 2))) (readBuf32 u (NODE_BUF + 32 * p)) := by
          unfold GradedStep; rw [hgrade_k, hu_out, ← h2p]
          exact stepAt_mono (fun v hv => by rcases List.mem_singleton.mp hv with rfl; exact List.Mem.head _) hstep_l
        have hdiv_l : (2 ^ (k + 3) - 2) / 2 = p := by rw [← h2p]; omega
        exact Path.next hstep' (by rw [hdiv_l, show 21 - (k + 1) + 1 = 21 - k by omega]; exact htop_lift)
      · have hjl : j ≤ k := by omega
        have hev_lt : 2 ^ (j + 2) - 2 < 512 := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : j + 2 ≤ 8); omega
        have hev_nep : 2 ^ (j + 2) - 2 ≠ p := by
          have h1 : 2 ≤ 2 ^ (j + 2) := by
            have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ j + 2); simpa using this
          have heven : 2 ∣ 2 ^ (j + 2) := ⟨2 ^ (j + 1), by rw [show j + 2 = (j + 1) + 1 by omega, Nat.pow_succ]; omega⟩
          have heven2 : 2 ∣ 2 ^ (k + 2) := ⟨2 ^ (k + 1), by rw [show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ]; omega⟩
          dsimp only [p]; omega
        have hraw := hleft_t j hjl
        rw [hu_fr (2 ^ (j + 2) - 2) hev_lt hev_nep] at hraw
        exact Path.mono_step (fun _ _ _ _ => gradedStep_mono (fun v hv => List.mem_cons_of_mem row hv)) hraw
    · have hstep' : GradedStep (row :: rows_t) (2 ^ (k + 3) - 1) (21 - (k + 1))
          (readBuf32 s (NODE_BUF + 32 * (2 ^ (k + 3) - 1))) (readBuf32 u (NODE_BUF + 32 * p)) := by
        unfold GradedStep; rw [hgrade_k, hu_out, ← h2p1]
        exact stepAt_mono (fun v hv => by rcases List.mem_singleton.mp hv with rfl; exact List.Mem.head _) hstep_r
      have hdiv_r : (2 ^ (k + 3) - 1) / 2 = p := by rw [← h2p1]; omega
      exact Path.next hstep' (by rw [hdiv_r, show 21 - (k + 1) + 1 = 21 - k by omega]; exact htop_lift)
    · intro n hn hno
      rw [ht_fr n hn (fun j hj => hno j (by omega)), hu_fr n hn (hno (k + 1) (le_refl _))]
    · intro addr hout hfit
      rw [ht_out_fr addr hout hfit, hu_out_fr addr hout hfit]
    · intro r h6 h7 h10 h12 h31
      exact (ht_reg r h6 h7 h10 h12 h31).trans (hu_reg r h6 h7 h10 h12 h31)
    · intro fuel
      rw [show 12 * (k + 1 + 1) + fuel = 12 + (12 * (k + 1) + fuel) by omega,
          hu_run (12 * (k + 1) + fuel), ht_run fuel]
      cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
      | mk pq n =>
        cases pq with
        | mk ex rs =>
          cases ex
          simp only [Execution.charge, List.cons_append]
          rw [Nat.add_mul (k + 1) 1 COMPRESSION_CYCLES, Nat.one_mul, Nat.mul_add 11 (k + 1) 1, Nat.mul_one]
          exact congrArg₂ Prod.mk (congrArg₂ Prod.mk (congrArg₂ (Execution.mk _ _) (by omega) (by omega)) rfl) (by omega)

private theorem gr_root_check (oracle : Oracle) (s : MachineState) (rootPtr : Nat)
    (hpc : s.pc = wordPC 1202)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 rootPtr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hroot_al : rootPtr % 8 = 0) (hroot_fit : rootPtr + 32 ≤ MEM_CAP) :
    ∃ (res : Sum MachineState MachineState) (cyc : Nat),
      cyc ≤ 15 ∧
      match res with
      | .inl e2 =>
        cyc = 15 ∧
        readBuf32 s (NODE_BUF + 32) = readBuf32 s rootPtr ∧
        (∀ fuel,
          checkEvaluation oracle (recordRows (execute cimg (15 + fuel) s false)) =
            ((⟨.success, e2, 15, 0⟩, []), 0))
      | .inr t =>
        cyc ≤ 12 ∧ t.pc = wordPC 1217 ∧ t.mem = s.mem ∧
        (∀ r, r ≠ .x29 → r ≠ .x30 → t.getReg r = s.getReg r) ∧
        (∀ fuel,
          let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
          checkEvaluation oracle (recordRows (execute cimg (cyc + fuel) s false)) =
            ((rest.1.1.charge cyc 0, rest.1.2), rest.2)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hchk : ∀ (u : MachineState) (kw : Nat), kw < 4 →
      u.pc = wordPC (1202 + 3 * kw) →
      u.getReg .x9 = BitVec.ofNat 64 rootPtr →
      u.getReg .x25 = BitVec.ofNat 64 NODE_BUF →
      u.mem = s.mem →
      (s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw)) →
        ∃ v : MachineState, v.pc = wordPC (1202 + 3 * kw + 3) ∧ v.mem = s.mem ∧
          (∀ r, r ≠ .x29 → r ≠ .x30 → v.getReg r = u.getReg r) ∧
          (∀ f,
            let rest := checkEvaluation oracle (recordRows (execute cimg f v false))
            checkEvaluation oracle (recordRows (execute cimg (3 + f) u false)) =
              ((rest.1.1.charge 3 0, rest.1.2), rest.2))) ∧
      (s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) ≠ s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw)) →
        ∃ v : MachineState, v.pc = wordPC 1217 ∧ v.mem = s.mem ∧
          (∀ r, r ≠ .x29 → r ≠ .x30 → v.getReg r = u.getReg r) ∧
          (∀ f,
            let rest := checkEvaluation oracle (recordRows (execute cimg f v false))
            checkEvaluation oracle (recordRows (execute cimg (3 + f) u false)) =
              ((rest.1.1.charge 3 0, rest.1.2), rest.2))) := by
    intro u kw hkw upc u9 u25 umem
    let imm : Nat := 52 - 12 * kw
    let u1 := execInstrBr u (.LD .x29 .x25 (BitVec.ofNat 12 (32 + 8 * kw)))
    let u2 := execInstrBr u1 (.LD .x30 .x9 (BitVec.ofNat 12 (8 * kw)))
    let u3 := execInstrBr u2 (.BNE .x29 .x30 (BitVec.ofNat 13 imm))
    have hp1' : u1.pc = wordPC (1202 + 3 * kw + 1) := by dsimp only [u1, execInstrBr]; rw [pc_setPC, upc, wordPC_add4]
    have hp2' : u2.pc = wordPC (1202 + 3 * kw + 2) := by dsimp only [u2, execInstrBr]; rw [pc_setPC, hp1', wordPC_add4]
    have hn_addr : u.getReg .x25 + signExtend12 (BitVec.ofNat 12 (32 + 8 * kw)) = BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw) := by
      rw [u25, se12_ofNat_lt (32 + 8 * kw) (by omega), ← BitVec.ofNat_add]; congr 1; omega
    have hr_addr : u1.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * kw)) = BitVec.ofNat 64 (rootPtr + 8 * kw) := by
      have hu1_9 : u1.getReg .x9 = BitVec.ofNat 64 rootPtr := by
        dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x9 ≠ .x29), u9]
      rw [hu1_9, se12_ofNat_lt (8 * kw) (by omega), ← BitVec.ofNat_add]
    have h29_2 : u2.getReg .x29 = s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) := by
      have ha : u2.getReg .x29 = u1.getReg .x29 := by dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x30)]
      have hb : u1.getReg .x29 = u.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) := by
        dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), hn_addr]
      rw [ha, hb]; simp [MachineState.getMem, umem]
    have h30_2 : u2.getReg .x30 = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw)) := by
      dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x30 ≠ .x0), hr_addr]
      have hu1m : u1.mem = u.mem := by dsimp only [u1, execInstrBr]; rw [mem_setPC, mem_setReg]
      simp [MachineState.getMem, hu1m, umem]
    have hfa : fetch cimg u = some (.base (.LD .x29 .x25 (BitVec.ofNat 12 (32 + 8 * kw)))) := by
      interval_cases kw
      · exact fetch_gb 13 (.LD .x29 .x25 (BitVec.ofNat 12 32)) (by decide) rfl u (by rw [upc])
      · exact fetch_gb 16 (.LD .x29 .x25 (BitVec.ofNat 12 40)) (by decide) rfl u (by rw [upc])
      · exact fetch_gb 19 (.LD .x29 .x25 (BitVec.ofNat 12 48)) (by decide) rfl u (by rw [upc])
      · exact fetch_gb 22 (.LD .x29 .x25 (BitVec.ofNat 12 56)) (by decide) rfl u (by rw [upc])
    have hfb : fetch cimg u1 = some (.base (.LD .x30 .x9 (BitVec.ofNat 12 (8 * kw)))) := by
      interval_cases kw
      · exact fetch_gb 14 (.LD .x30 .x9 (BitVec.ofNat 12 0)) (by decide) rfl u1 (by rw [hp1'])
      · exact fetch_gb 17 (.LD .x30 .x9 (BitVec.ofNat 12 8)) (by decide) rfl u1 (by rw [hp1'])
      · exact fetch_gb 20 (.LD .x30 .x9 (BitVec.ofNat 12 16)) (by decide) rfl u1 (by rw [hp1'])
      · exact fetch_gb 23 (.LD .x30 .x9 (BitVec.ofNat 12 24)) (by decide) rfl u1 (by rw [hp1'])
    have hfc : fetch cimg u2 = some (.base (.BNE .x29 .x30 (BitVec.ofNat 13 imm))) := by
      dsimp only [imm]
      interval_cases kw
      · exact fetch_gb 15 (.BNE .x29 .x30 (BitVec.ofNat 13 52)) (by decide) rfl u2 (by rw [hp2'])
      · exact fetch_gb 18 (.BNE .x29 .x30 (BitVec.ofNat 13 40)) (by decide) rfl u2 (by rw [hp2'])
      · exact fetch_gb 21 (.BNE .x29 .x30 (BitVec.ofNat 13 28)) (by decide) rfl u2 (by rw [hp2'])
      · exact fetch_gb 24 (.BNE .x29 .x30 (BitVec.ofNat 13 16)) (by decide) rfl u2 (by rw [hp2'])
    have hrun3 : ∀ f,
        let rest := checkEvaluation oracle (recordRows (execute cimg f u3 false))
        checkEvaluation oracle (recordRows (execute cimg (3 + f) u false)) =
          ((rest.1.1.charge 3 0, rest.1.2), rest.2) := fun f => by
      rw [show 3 + f = 1 + (1 + (1 + f)) by omega,
          gr_eval_step_charge oracle u u1 _ _ hfa
            (ord_ld u _ _ _ (by rw [hn_addr, BitVec.toNat_ofNat]; unfold NODE_BUF; omega)
                            (by rw [hn_addr, BitVec.toNat_ofNat]; unfold NODE_BUF; omega)) rfl,
          gr_eval_step_charge oracle u1 u2 _ _ hfb
            (ord_ld u1 _ _ _ (by rw [hr_addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rootPtr + 8 * kw < 2 ^ 64 by omega)]; omega)
                             (by rw [hr_addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rootPtr + 8 * kw < 2 ^ 64 by omega)]; omega)) rfl,
          gr_eval_step_charge oracle u2 u3 _ _ hfc (ord_bne u2 _ _ _) rfl]
      simp only [gr_charge_fold, Nat.reduceAdd]
    have hu3_mem : u3.mem = s.mem := by
      have h3m : u3.mem = u2.mem := by dsimp only [u3, execInstrBr]; split <;> rw [mem_setPC]
      have h2m : u2.mem = u1.mem := by dsimp only [u2, execInstrBr]; rw [mem_setPC, mem_setReg]
      have h1m : u1.mem = u.mem := by dsimp only [u1, execInstrBr]; rw [mem_setPC, mem_setReg]
      rw [h3m, h2m, h1m, umem]
    have hu3_reg : ∀ r, r ≠ .x29 → r ≠ .x30 → u3.getReg r = u.getReg r := by
      intro r h29 h30
      have h3r : u3.getReg r = u2.getReg r := by dsimp only [u3, execInstrBr]; split <;> rw [getReg_setPC]
      have h2r : u2.getReg r = u1.getReg r := by dsimp only [u2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h30]
      have h1r : u1.getReg r = u.getReg r := by dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h29]
      rw [h3r, h2r, h1r]
    constructor
    · intro heq
      have hpc3 : u3.pc = wordPC (1202 + 3 * kw + 3) := by
        rw [show u3 = u2.setPC (u2.pc + 4) from gr_bne_nt u2 _ _ _ (by rw [h29_2, h30_2, heq]),
            pc_setPC, hp2', wordPC_add4]
      exact ⟨u3, hpc3, hu3_mem, hu3_reg, hrun3⟩
    · intro hne
      have hpc3 : u3.pc = wordPC 1217 := by
        rw [show u3 = u2.setPC (u2.pc + signExtend13 (BitVec.ofNat 13 imm)) from gr_bne_t u2 _ _ _ (by rw [h29_2, h30_2]; exact hne),
            pc_setPC, hp2', se13_ofNat_lt imm (by omega)]
        rw [show imm = 4 * (13 - 3 * kw) by dsimp only [imm]; omega]
        simpa [show 1202 + 3 * kw + 2 + (13 - 3 * kw) = 1217 by omega] using
          wordPC_add_words (1202 + 3 * kw + 2) (13 - 3 * kw) (by omega)
      exact ⟨u3, hpc3, hu3_mem, hu3_reg, hrun3⟩
  by_cases h0 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * 0)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * 0))
  · obtain ⟨c1, pc1, m1, r1, run1⟩ := (hchk s 0 (by decide) hpc hx9 hx25 rfl).1 h0
    have c1_9 := (r1 .x9 (by decide) (by decide)).trans hx9
    have c1_25 := (r1 .x25 (by decide) (by decide)).trans hx25
    by_cases h1 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * 1)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * 1))
    · obtain ⟨c2, pc2, m2, r2, run2⟩ := (hchk c1 1 (by decide) pc1 c1_9 c1_25 m1).1 h1
      have c2_9 := (r2 .x9 (by decide) (by decide)).trans c1_9
      have c2_25 := (r2 .x25 (by decide) (by decide)).trans c1_25
      by_cases h2 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * 2)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * 2))
      · obtain ⟨c3, pc3, m3, r3, run3⟩ := (hchk c2 2 (by decide) pc2 c2_9 c2_25 m2).1 h2
        have c3_9 := (r3 .x9 (by decide) (by decide)).trans c2_9
        have c3_25 := (r3 .x25 (by decide) (by decide)).trans c2_25
        by_cases h3 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * 3)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * 3))
        · obtain ⟨c4, pc4, _, _, run4⟩ := (hchk c3 3 (by decide) pc3 c3_9 c3_25 m3).1 h3
          let e1 := execInstrBr c4 (.ADDI .x5 .x0 (BitVec.ofNat 12 1))
          let e2 := execInstrBr e1 (.ADDI .x10 .x0 (BitVec.ofNat 12 0))
          have pe1 : e1.pc = wordPC 1215 := by dsimp only [e1, execInstrBr]; rw [pc_setPC, pc4, wordPC_add4]
          have pe2 : e2.pc = wordPC 1216 := by dsimp only [e2, execInstrBr]; rw [pc_setPC, pe1, wordPC_add4]
          have he2_5 : e2.getReg .x5 = 1 := by
            dsimp only [e2, e1, execInstrBr]
            rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x10),
                getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x5 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
          have he2_10 : e2.getReg .x10 = BitVec.ofNat 64 0 := by
            dsimp only [e2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), se12_ofNat_lt 0 (by omega)]; rfl
          have hbuf : readBuf32 s (NODE_BUF + 32) = readBuf32 s rootPtr :=
            gr_readBuf32_eq_of_dwords s (NODE_BUF + 32) rootPtr (by unfold NODE_BUF; omega) (by unfold NODE_BUF; omega)
              hroot_al hroot_fit (fun kw hkw => by interval_cases kw <;> assumption)
          refine ⟨.inl e2, 15, le_refl 15, rfl, hbuf, fun fuel => ?_⟩
          rw [show 15 + fuel = 3 + (3 + (3 + (3 + (1 + (1 + (1 + fuel)))))) by omega,
              run1, run2, run3, run4,
              gr_eval_step_charge oracle c4 e1 _ _ (fetch_gb 25 (.ADDI .x5 .x0 (BitVec.ofNat 12 1)) (by decide) rfl c4 (by rw [pc4])) (ord_addi c4 _ _ _) rfl,
              gr_eval_step_charge oracle e1 e2 _ _ (fetch_gb 26 (.ADDI .x10 .x0 (BitVec.ofNat 12 0)) (by decide) rfl e1 (by rw [pe1])) (ord_addi e1 _ _ _) rfl,
              ecall_exit_step oracle e2 0 fuel (fetch_gb 27 .ECALL (by decide) rfl e2 (by rw [pe2])) he2_5 he2_10]
          simp only [gr_charge_fold, Execution.charge, ↓reduceIte]
        · obtain ⟨c4, pc4, m4, r4, run4⟩ := (hchk c3 3 (by decide) pc3 c3_9 c3_25 m3).2 h3
          refine ⟨.inr c4, 12, by omega, le_refl 12, pc4, m4,
            fun r h29 h30 => (r4 r h29 h30).trans ((r3 r h29 h30).trans ((r2 r h29 h30).trans (r1 r h29 h30))), fun fuel => ?_⟩
          rw [show 12 + fuel = 3 + (3 + (3 + (3 + fuel))) by omega, run1, run2, run3, run4]
          simp only [gr_charge_fold, Nat.reduceAdd]
      · obtain ⟨c3, pc3, m3, r3, run3⟩ := (hchk c2 2 (by decide) pc2 c2_9 c2_25 m2).2 h2
        refine ⟨.inr c3, 9, by omega, by omega, pc3, m3,
          fun r h29 h30 => (r3 r h29 h30).trans ((r2 r h29 h30).trans (r1 r h29 h30)), fun fuel => ?_⟩
        rw [show 9 + fuel = 3 + (3 + (3 + fuel)) by omega, run1, run2, run3]
        simp only [gr_charge_fold, Nat.reduceAdd]
    · obtain ⟨c2, pc2, m2, r2, run2⟩ := (hchk c1 1 (by decide) pc1 c1_9 c1_25 m1).2 h1
      refine ⟨.inr c2, 6, by omega, by omega, pc2, m2,
        fun r h29 h30 => (r2 r h29 h30).trans (r1 r h29 h30), fun fuel => ?_⟩
      rw [show 6 + fuel = 3 + (3 + fuel) by omega, run1, run2]
      simp only [gr_charge_fold, Nat.reduceAdd]
  · obtain ⟨c1, pc1, m1, r1, run1⟩ := (hchk s 0 (by decide) hpc hx9 hx25 rfl).2 h0
    refine ⟨.inr c1, 3, by omega, by omega, pc1, m1, r1, run1⟩

private theorem gr_iter_loop (oracle : Oracle) (target k start : Nat)
    (ht_lt : target < 512) (hk : k ≤ 7) (hstart1 : 1 ≤ start) (hstart255 : start ≤ 255)
    (ht_nospine : ∀ j ≤ k, target ≠ 2 ^ (j + 1) - 1)
    (s : MachineState) (rootPtr fuel : Nat)
    (hpc : s.pc = wordPC 1182)
    (hx5 : s.getReg .x5 = 0)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 rootPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 target)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 start)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hdiv_t : target / 2 = 2 ^ (k + 1) - 1)
    (hroot_al : rootPtr % 8 = 0) (hroot_fit : rootPtr + 32 ≤ MEM_CAP)
    (hroot_out : rootPtr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ rootPtr)
    (htags : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0) :
    ∃ (ex : Execution) (rows : List PublicRow) (cyc oc : Nat),
      rows.length = oc ∧ oc ≤ 8 * (256 - start) ∧ cyc ≤ 111 * (256 - start) + 4 ∧
      checkEvaluation oracle (recordRows (execute cimg (cyc + oc + fuel) s false)) =
        ((ex, rows), oc) ∧
      ex.cycles = cyc + oc * COMPRESSION_CYCLES ∧ ex.oracleCalls = oc ∧
      ex.exit ≠ .unfinished ∧
      (ex.exit = .success →
        (∀ j ≤ k, 2 ^ (j + 2) - 2 ≠ target →
          Rows.Path (GradedStep rows) (2 ^ (j + 2) - 2) (21 - j) (j + 1)
            (readBuf32 s (NODE_BUF + 32 * (2 ^ (j + 2) - 2))) (readBuf32 s rootPtr)) ∧
        (2 ^ (k + 2) - 1 ≠ target →
          Rows.Path (GradedStep rows) (2 ^ (k + 2) - 1) (21 - k) (k + 1)
            (readBuf32 s (NODE_BUF + 32 * (2 ^ (k + 2) - 1))) (readBuf32 s rootPtr))) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hjk_eq : ∀ j : Nat, 2 ^ (j + 1) = 2 ^ (k + 1) → j = k := fun j heq => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : j + 1 < k + 1); omega
    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : k + 1 < j + 1); omega
  obtain ⟨st, hst_pc, hst_6, hst_fr, hst_tag, hst_out_fr, hst_reg, hst_run⟩ :=
    gr_tweak_step oracle s target ht_lt hpc hx18 hx25
  have htags_st : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 st (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 := by
    intro n hn1 hn2
    by_cases hnt : n = target
    · subst hnt; exact hst_tag.trans (htags n hn1 hn2)
    · rw [hst_fr n hn2 hnt]; exact htags n hn1 hn2
  obtain ⟨sp, rows_sp, hsp_pc, hrsp_len, hleft_sp, htop_sp, hsp_tags, hsp_fr, hsp_out_fr, hsp_reg, hsp_run⟩ :=
    gr_spine_loop oracle k hk st target hdiv_t ht_lt hst_pc
      ((hst_reg .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5)
      hst_6
      ((hst_reg .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hst_reg .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13)
      ((hst_reg .x25 (by decide) (by decide) (by decide) (by decide)).trans hx25)
      htags_st
  have hsp_reg_all : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 →
      sp.getReg r = s.getReg r := fun r h6 h7 h10 h12 h28 h29 h31 =>
    (hsp_reg r h6 h7 h10 h12 h31).trans (hst_reg r h6 h7 h28 h29)
  have hsp_root : readBuf32 sp rootPtr = readBuf32 s rootPtr := by
    rw [hsp_out_fr rootPtr hroot_out hroot_fit, hst_out_fr rootPtr hroot_out hroot_fit]
  obtain ⟨res, crc, hcrc_le, hrc_res⟩ :=
    gr_root_check oracle sp rootPtr hsp_pc
      ((hsp_reg_all .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9)
      ((hsp_reg_all .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25)
      hroot_al hroot_fit
  rcases res with e2 | rc
  · obtain ⟨hcrc_eq, hbuf_eq, hrc_run⟩ := hrc_res
    refine ⟨(⟨.success, e2, 15, 0⟩ : Execution).charge (8 + 11 * (k + 1) + (k + 1) * COMPRESSION_CYCLES) (k + 1),
      rows_sp, 8 + 11 * (k + 1) + 15, k + 1, hrsp_len, by omega, by omega, ?_,
      by simp only [Execution.charge]; omega, by simp only [Execution.charge], by simp [Execution.charge], ?_⟩
    · rw [show (8 + 11 * (k + 1) + 15) + (k + 1) + fuel = 8 + (12 * (k + 1) + (15 + fuel)) by omega,
          hst_run, hsp_run, hrc_run]
      simp only [Execution.charge, List.append_nil]; congr 3 <;> omega
    · intro _
      constructor
      · intro j hj hev_ne
        have hev_lt : 2 ^ (j + 2) - 2 < 512 := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : j + 2 ≤ 9); omega
        have hp := hleft_sp j hj
        rwa [hst_fr _ hev_lt hev_ne, hbuf_eq, hsp_root] at hp
      · intro htop_ne
        have htop_lt : 2 ^ (k + 2) - 1 < 512 := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : k + 2 ≤ 9); omega
        have hp := htop_sp
        rwa [hst_fr _ htop_lt htop_ne, hbuf_eq, hsp_root] at hp
  · obtain ⟨hcrc12, hrc_pc, hrc_mem, hrc_reg, hrc_run⟩ := hrc_res
    let l1 := execInstrBr rc (.ADDI .x19 .x19 (BitVec.ofNat 12 1))
    let l2 := execInstrBr l1 (.ADDI .x7 .x0 (BitVec.ofNat 12 256))
    let l3 := execInstrBr l2 (.BNE .x19 .x7 (BitVec.ofNat 13 8044))
    have pl1 : l1.pc = wordPC 1218 := by dsimp only [l1, execInstrBr]; rw [pc_setPC, hrc_pc, wordPC_add4]
    have pl2 : l2.pc = wordPC 1219 := by dsimp only [l2, execInstrBr]; rw [pc_setPC, pl1, wordPC_add4]
    have hl2_19 : l2.getReg .x19 = BitVec.ofNat 64 (start + 1) := by
      have ha : l2.getReg .x19 = l1.getReg .x19 := by dsimp only [l2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x19 ≠ .x7)]
      have hb : l1.getReg .x19 = BitVec.ofNat 64 (start + 1) := by
        dsimp only [l1, execInstrBr]
        rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x19 ≠ .x0),
            hrc_reg .x19 (by decide) (by decide),
            hsp_reg_all .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx19, se12_ofNat_lt 1 (by omega), ← BitVec.ofNat_add]
      rw [ha, hb]
    have hl2_7 : l2.getReg .x7 = BitVec.ofNat 64 256 := by
      dsimp only [l2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), se12_ofNat_lt 256 (by omega)]; rfl
    have hl3_mem : l3.mem = sp.mem := by
      have h3m : l3.mem = l2.mem := by dsimp only [l3, execInstrBr]; split <;> rw [mem_setPC]
      have h2m : l2.mem = l1.mem := by dsimp only [l2, execInstrBr]; rw [mem_setPC, mem_setReg]
      have h1m : l1.mem = rc.mem := by dsimp only [l1, execInstrBr]; rw [mem_setPC, mem_setReg]
      rw [h3m, h2m, h1m, hrc_mem]
    have hl3_reg : ∀ r, r ≠ .x7 → r ≠ .x19 → r ≠ .x29 → r ≠ .x30 → l3.getReg r = rc.getReg r := by
      intro r h7 h19 _ _
      have h3r : l3.getReg r = l2.getReg r := by dsimp only [l3, execInstrBr]; split <;> rw [getReg_setPC]
      have h2r : l2.getReg r = l1.getReg r := by dsimp only [l2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
      have h1r : l1.getReg r = rc.getReg r := by dsimp only [l1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h19]
      rw [h3r, h2r, h1r]
    have hrun_l3 : ∀ f,
        let rest := checkEvaluation oracle (recordRows (execute cimg f l3 false))
        checkEvaluation oracle (recordRows (execute cimg (3 + f) rc false)) =
          ((rest.1.1.charge 3 0, rest.1.2), rest.2) := fun f => by
      rw [show 3 + f = 1 + (1 + (1 + f)) by omega,
          gr_eval_step_charge oracle rc l1 _ _ (fetch_gb 28 (.ADDI .x19 .x19 (BitVec.ofNat 12 1)) (by decide) rfl rc (by rw [hrc_pc])) (ord_addi rc _ _ _) rfl,
          gr_eval_step_charge oracle l1 l2 _ _ (fetch_gb 29 (.ADDI .x7 .x0 (BitVec.ofNat 12 256)) (by decide) rfl l1 (by rw [pl1])) (ord_addi l1 _ _ _) rfl,
          gr_eval_step_charge oracle l2 l3 _ _ (fetch_gb 30 (.BNE .x19 .x7 (BitVec.ofNat 13 8044)) (by decide) rfl l2 (by rw [pl2])) (ord_bne l2 _ _ _) rfl]
      simp only [gr_charge_fold, Nat.reduceAdd]
    by_cases hlast : start = 255
    · have heq256 : l2.getReg .x19 = l2.getReg .x7 := by rw [hl2_19, hl2_7, hlast]
      have pl3 : l3.pc = wordPC 1220 := by
        rw [show l3 = l2.setPC (l2.pc + 4) from gr_bne_nt l2 _ _ _ heq256, pc_setPC, pl2, wordPC_add4]
      let l4 := execInstrBr l3 (.JAL .x0 (BitVec.ofNat 21 2093728))
      have pl4 : l4.pc = wordPC 364 := by dsimp only [l4, execInstrBr]; rw [pc_setPC, pl3]; exact se21_1220_to_364
      obtain ⟨t_fail, ht_fail⟩ := reject_364_run oracle l4 fuel pl4
      refine ⟨⟨.failure, t_fail, (8 + 11 * (k + 1) + crc + 7) + (k + 1) * COMPRESSION_CYCLES, k + 1⟩,
        rows_sp, 8 + 11 * (k + 1) + crc + 7, k + 1, hrsp_len, by omega, by omega, ?_, rfl, rfl, by simp,
        fun h => by cases h⟩
      rw [show (8 + 11 * (k + 1) + crc + 7) + (k + 1) + fuel = 8 + (12 * (k + 1) + (crc + (3 + (1 + (3 + fuel))))) by omega,
          hst_run, hsp_run, hrc_run, hrun_l3,
          gr_eval_step_charge oracle l3 l4 _ _ (fetch_gb 31 (.JAL .x0 (BitVec.ofNat 21 2093728)) (by decide) rfl l3 (by rw [pl3])) (ord_jal l3 _ _) rfl,
          ht_fail]
      simp only [Execution.charge, List.append_nil, Nat.add_zero]; congr 3 <;> omega
    · have hne256 : l2.getReg .x19 ≠ l2.getReg .x7 := by
        rw [hl2_19, hl2_7]; intro heq; have htn := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start + 1 < 2 ^ 64)] at htn; omega
      have pl3 : l3.pc = wordPC 1182 := by
        rw [show l3 = l2.setPC (l2.pc + signExtend13 (BitVec.ofNat 13 8044)) from gr_bne_t l2 _ _ _ hne256, pc_setPC, pl2]
        exact se13_1219_to_1182
      have hl3_19 : l3.getReg .x19 = BitVec.ofNat 64 (start + 1) := by
        have h3r : l3.getReg .x19 = l2.getReg .x19 := by dsimp only [l3, execInstrBr]; split <;> rw [getReg_setPC]
        rw [h3r, hl2_19]
      obtain ⟨ex, rows_t, cyc_t, oc_t, hrt_len, hoc_t, hcyc_t, hrun_t, hex_cyc_t, hex_oc_t, hfin_t, hacc_t⟩ :=
        gr_iter_loop oracle target k (start + 1) ht_lt hk (by omega) (by omega) ht_nospine l3 rootPtr fuel pl3
          ((hl3_reg .x5 (by decide) (by decide) (by decide) (by decide)).trans ((hrc_reg .x5 (by decide) (by decide)).trans ((hsp_reg_all .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5)))
          ((hl3_reg .x9 (by decide) (by decide) (by decide) (by decide)).trans ((hrc_reg .x9 (by decide) (by decide)).trans ((hsp_reg_all .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9)))
          ((hl3_reg .x11 (by decide) (by decide) (by decide) (by decide)).trans ((hrc_reg .x11 (by decide) (by decide)).trans ((hsp_reg_all .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)))
          ((hl3_reg .x13 (by decide) (by decide) (by decide) (by decide)).trans ((hrc_reg .x13 (by decide) (by decide)).trans ((hsp_reg_all .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)))
          ((hl3_reg .x18 (by decide) (by decide) (by decide) (by decide)).trans ((hrc_reg .x18 (by decide) (by decide)).trans ((hsp_reg_all .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx18)))
          hl3_19
          ((hl3_reg .x25 (by decide) (by decide) (by decide) (by decide)).trans ((hrc_reg .x25 (by decide) (by decide)).trans ((hsp_reg_all .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25)))
          hdiv_t hroot_al hroot_fit hroot_out (fun n hn1 hn2 => by
            rw [gr_readBuf32_mem_congr l3 sp _ hl3_mem]
            exact hsp_tags n hn1 hn2)
      refine ⟨ex.charge (8 + 11 * (k + 1) + crc + 3 + (k + 1) * COMPRESSION_CYCLES) (k + 1),
        rows_sp ++ rows_t, 8 + 11 * (k + 1) + crc + 3 + cyc_t, (k + 1) + oc_t,
        by simp [hrsp_len, hrt_len], by omega, by omega, ?_,
        by simp only [Execution.charge, hex_cyc_t]; rw [Nat.add_mul (k + 1) oc_t COMPRESSION_CYCLES]; omega,
        by simp only [Execution.charge, hex_oc_t], by simp [Execution.charge, hfin_t], ?_⟩
      · rw [show (8 + 11 * (k + 1) + crc + 3 + cyc_t) + ((k + 1) + oc_t) + fuel =
              8 + (12 * (k + 1) + (crc + (3 + (cyc_t + oc_t + fuel)))) by omega,
            hst_run, hsp_run, hrc_run, hrun_l3, hrun_t]
        cases ex; simp only [Execution.charge, Nat.add_zero]; congr 3 <;> omega
      · intro hok
        simp only [Execution.charge] at hok
        obtain ⟨hl_t, hr_t⟩ := hacc_t hok
        have hrt_eq : readBuf32 l3 rootPtr = readBuf32 s rootPtr := by
          rw [gr_readBuf32_mem_congr l3 sp rootPtr hl3_mem, hsp_root]
        constructor
        · intro j hj hev_ne_t
          have hev_lt : 2 ^ (j + 2) - 2 < 512 := by
            have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : j + 2 ≤ 9); omega
          have hev_nosp : ∀ j' ≤ k, 2 ^ (j + 2) - 2 ≠ 2 ^ (j' + 1) - 1 := by
            intro j' _
            have h1 : 2 ∣ 2 ^ (j + 2) := ⟨2 ^ (j + 1), by rw [show j + 2 = (j + 1) + 1 by omega, Nat.pow_succ]; omega⟩
            have h2 : 2 ∣ 2 ^ (j' + 1) := ⟨2 ^ j', by rw [Nat.pow_succ]; omega⟩
            have h3 : 2 ≤ 2 ^ (j + 2) := by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ j + 2); simpa using this
            have h4 : 1 ≤ 2 ^ (j' + 1) := Nat.one_le_two_pow
            omega
          have hnode_eq : readBuf32 l3 (NODE_BUF + 32 * (2 ^ (j + 2) - 2)) = readBuf32 s (NODE_BUF + 32 * (2 ^ (j + 2) - 2)) := by
            rw [gr_readBuf32_mem_congr l3 sp _ hl3_mem, hsp_fr _ hev_lt hev_nosp, hst_fr _ hev_lt hev_ne_t]
          have hp := hl_t j hj hev_ne_t; rw [hnode_eq, hrt_eq] at hp
          exact Path.mono_step (fun _ _ _ _ => gradedStep_mono (fun v hv => List.mem_append_right rows_sp hv)) hp
        · intro htop_ne
          have htop_lt : 2 ^ (k + 2) - 1 < 512 := by
            have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : k + 2 ≤ 9); omega
          have htop_nosp : ∀ j' ≤ k, 2 ^ (k + 2) - 1 ≠ 2 ^ (j' + 1) - 1 := by
            intro j' hj'
            have hle := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : j' + 1 ≤ k + 1)
            have hpos := Nat.one_le_two_pow (n := k + 1)
            have hlt : 2 ^ (k + 1) < 2 ^ (k + 2) := by rw [show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ]; omega
            omega
          have hnode_eq : readBuf32 l3 (NODE_BUF + 32 * (2 ^ (k + 2) - 1)) = readBuf32 s (NODE_BUF + 32 * (2 ^ (k + 2) - 1)) := by
            rw [gr_readBuf32_mem_congr l3 sp _ hl3_mem, hsp_fr _ htop_lt htop_nosp, hst_fr _ htop_lt htop_ne]
          have hp := hr_t htop_ne; rw [hnode_eq, hrt_eq] at hp
          exact Path.mono_step (fun _ _ _ _ => gradedStep_mono (fun v hv => List.mem_append_right rows_sp hv)) hp
termination_by 256 - start
decreasing_by omega

private theorem gr_init_run (oracle : Oracle) (s : MachineState) (target : Nat)
    (ht_lt : target < 512)
    (hpc : s.pc = wordPC 1177)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 target) :
    ∃ t : MachineState,
      t.pc = wordPC 1182 ∧ t.mem = s.mem ∧
      t.getReg .x5 = 0 ∧ t.getReg .x11 = BitVec.ofNat 64 64 ∧ t.getReg .x13 = 0 ∧
      t.getReg .x18 = BitVec.ofNat 64 target ∧ t.getReg .x19 = BitVec.ofNat 64 1 ∧
      (∀ r, r ≠ .x5 → r ≠ .x11 → r ≠ .x13 → r ≠ .x18 → r ≠ .x19 → t.getReg r = s.getReg r) ∧
      (∀ fuel,
        let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
        checkEvaluation oracle (recordRows (execute cimg (5 + fuel) s false)) =
          ((rest.1.1.charge 5 0, rest.1.2), rest.2)) := by
  let s1 := execInstrBr s (.ADDI .x18 .x6 (BitVec.ofNat 12 0))
  let s2 := execInstrBr s1 (.ADDI .x19 .x0 (BitVec.ofNat 12 1))
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 (BitVec.ofNat 12 0))
  let s4 := execInstrBr s3 (.ADDI .x11 .x0 (BitVec.ofNat 12 64))
  let t := execInstrBr s4 (.ADDI .x13 .x0 (BitVec.ofNat 12 0))
  have p1 : s1.pc = wordPC 1178 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 1179 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 1180 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  have p4 : s4.pc = wordPC 1181 := by dsimp only [s4, execInstrBr]; rw [pc_setPC, p3, wordPC_add4]
  have pt : t.pc = wordPC 1182 := by dsimp only [t, execInstrBr]; rw [pc_setPC, p4, wordPC_add4]
  have ht_mem : t.mem = s.mem := by
    have h5 : t.mem = s4.mem := by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h4 : s4.mem = s3.mem := by dsimp only [s4, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h3 : s3.mem = s2.mem := by dsimp only [s3, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h2 : s2.mem = s1.mem := by dsimp only [s2, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h1 : s1.mem = s.mem := by dsimp only [s1, execInstrBr]; rw [mem_setPC, mem_setReg]
    rw [h5, h4, h3, h2, h1]
  have h1_18 : s1.getReg .x18 = BitVec.ofNat 64 target := by
    dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x18 ≠ .x0), hx6, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have h2_19 : s2.getReg .x19 = BitVec.ofNat 64 1 := by
    dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x19 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
  have h3_5 : s3.getReg .x5 = 0 := by
    dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x5 ≠ .x0), se12_ofNat_lt 0 (by omega)]; rfl
  have h4_11 : s4.getReg .x11 = BitVec.ofNat 64 64 := by
    dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x11 ≠ .x0), se12_ofNat_lt 64 (by omega)]; rfl
  have ht_13 : t.getReg .x13 = 0 := by
    dsimp only [t, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x13 ≠ .x0), se12_ofNat_lt 0 (by omega)]; rfl
  have ht_5 : t.getReg .x5 = 0 := by
    have ha : t.getReg .x5 = s4.getReg .x5 := by dsimp only [t, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x13)]
    have hb : s4.getReg .x5 = s3.getReg .x5 := by dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x11)]
    rw [ha, hb, h3_5]
  have ht_11 : t.getReg .x11 = BitVec.ofNat 64 64 := by
    dsimp only [t, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x11 ≠ .x13), h4_11]
  have ht_18 : t.getReg .x18 = BitVec.ofNat 64 target := by
    have ha : t.getReg .x18 = s4.getReg .x18 := by dsimp only [t, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x18 ≠ .x13)]
    have hb : s4.getReg .x18 = s3.getReg .x18 := by dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x18 ≠ .x11)]
    have hc : s3.getReg .x18 = s2.getReg .x18 := by dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x18 ≠ .x5)]
    have hd : s2.getReg .x18 = s1.getReg .x18 := by dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x18 ≠ .x19)]
    rw [ha, hb, hc, hd, h1_18]
  have ht_19 : t.getReg .x19 = BitVec.ofNat 64 1 := by
    have ha : t.getReg .x19 = s4.getReg .x19 := by dsimp only [t, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x19 ≠ .x13)]
    have hb : s4.getReg .x19 = s3.getReg .x19 := by dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x19 ≠ .x11)]
    have hc : s3.getReg .x19 = s2.getReg .x19 := by dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x19 ≠ .x5)]
    rw [ha, hb, hc, h2_19]
  have ht_reg : ∀ r, r ≠ .x5 → r ≠ .x11 → r ≠ .x13 → r ≠ .x18 → r ≠ .x19 → t.getReg r = s.getReg r := by
    intro r h5 h11 h13 h18 h19
    have ha : t.getReg r = s4.getReg r := by dsimp only [t, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h13]
    have hb : s4.getReg r = s3.getReg r := by dsimp only [s4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h11]
    have hc : s3.getReg r = s2.getReg r := by dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h5]
    have hd : s2.getReg r = s1.getReg r := by dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h19]
    have he : s1.getReg r = s.getReg r := by dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h18]
    rw [ha, hb, hc, hd, he]
  refine ⟨t, pt, ht_mem, ht_5, ht_11, ht_13, ht_18, ht_19, ht_reg, fun fuel => ?_⟩
  rw [show 5 + fuel = 1 + (1 + (1 + (1 + (1 + fuel)))) by omega,
      gr_eval_step_charge oracle s s1 _ _ (fetch_gh 10 (.ADDI .x18 .x6 (BitVec.ofNat 12 0)) (by decide) rfl s (by rw [hpc])) (ord_addi s _ _ _) rfl,
      gr_eval_step_charge oracle s1 s2 _ _ (fetch_gh 11 (.ADDI .x19 .x0 (BitVec.ofNat 12 1)) (by decide) rfl s1 (by rw [p1])) (ord_addi s1 _ _ _) rfl,
      gr_eval_step_charge oracle s2 s3 _ _ (fetch_gh 12 (.ADDI .x5 .x0 (BitVec.ofNat 12 0)) (by decide) rfl s2 (by rw [p2])) (ord_addi s2 _ _ _) rfl,
      gr_eval_step_charge oracle s3 s4 _ _ (fetch_gh 13 (.ADDI .x11 .x0 (BitVec.ofNat 12 64)) (by decide) rfl s3 (by rw [p3])) (ord_addi s3 _ _ _) rfl,
      gr_eval_step_charge oracle s4 t _ _ (fetch_gh 14 (.ADDI .x13 .x0 (BitVec.ofNat 12 0)) (by decide) rfl s4 (by rw [p4])) (ord_addi s4 _ _ _) rfl]
  simp only [gr_charge_fold]

/-- Reachable 8-bit grind fallback (`ch[1163..1220]`, when `x22 = 13824502336`):
reads `MARK[511]` and `MARK[510]`, picks unmarked target `x18 ∈ {510, 511, 255}`
(or rejects at `ch[1172] -> 364` when both `511` and `510` are marked), loops
`x19 = 1..255` tweaking bits `[230..238)` of `NODE[x18]`, re-hashes the spine
`x18 / 2 .. 1` via compression `ECALL` + `narrowStore`, and checks `NODE[1] = rootPtr`.
Halts in `oc ≤ 2040` (`255 * 8`) oracle calls and `cyc ≤ 28326` non-ECALL cycles
(`cyc + oc ≤ 30366 ≤ 31000` steps, `ex.cycles = cyc + oc * COMPRESSION_CYCLES`).
On acceptance, every marked `g ∈ [256..511]` retains a length-8 `Path` to `rootPtr`
in `rows0 ++ rows`. -/
theorem grind_1167_sound (oracle : Oracle) (ordered : List Index) (rows0 : List PublicRow)
    (s : MachineState) (rootPtr fuel : Nat)
    (hpc : s.pc = wordPC 1163)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 rootPtr)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 13824502336)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hroot_al : rootPtr % 8 = 0) (hroot_fit : rootPtr + 32 ≤ MEM_CAP)
    (hroot_out : rootPtr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ rootPtr)
    (hmarks : ∀ n, 1 ≤ n → n < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0)
    (htags : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0)
    (hnode_paths : ∀ q, (q = 254 ∨ q = 126 ∨ q = 62 ∨ q = 30 ∨ q = 14 ∨ q = 6 ∨ q = 2) →
      markOf ordered q = true →
      ∀ g, 256 ≤ g → g < 512 → inSubtree q g → markOf ordered g = true →
        Rows.Path (GradedStep rows0) g 14 (8 - Nat.log2 q)
          (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 s (NODE_BUF + 32 * q))) :
    ∃ (ex : Execution) (rows : List PublicRow) (cyc oc : Nat),
      rows.length = oc ∧ oc ≤ 2040 ∧ cyc ≤ 31000 ∧ cyc + oc ≤ 31000 ∧
      checkEvaluation oracle (recordRows (execute cimg (cyc + oc + fuel) s false)) =
        ((ex, rows), oc) ∧
      ex.cycles = cyc + oc * COMPRESSION_CYCLES ∧ ex.oracleCalls = oc ∧
      ex.exit ≠ .unfinished ∧
      (ex.exit = .success →
        ¬ (markOf ordered 511 = true ∧ markOf ordered 510 = true) ∧
        ∀ g, 256 ≤ g → g < 512 → markOf ordered g = true →
          Rows.Path (GradedStep (rows0 ++ rows)) g 14 8
            (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 s rootPtr)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  -- Shared prefix: ch[1163..1170] (8 cycles, 0 oracle calls)
  let s1 := execInstrBr s (.LUI .x7 (BitVec.ofNat 20 0x67002))
  let s2 := execInstrBr s1 (.ADDI .x7 .x7 (BitVec.ofNat 12 1352))
  let s3 := execInstrBr s2 (.SLLI .x7 .x7 (BitVec.ofNat 6 3))
  have p1 : s1.pc = wordPC 1164 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 1165 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 1166 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  have hs3_22 : s3.getReg .x22 = BitVec.ofNat 64 13824502336 := by
    have ha : s3.getReg .x22 = s2.getReg .x22 := by dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x7)]
    have hb : s2.getReg .x22 = s1.getReg .x22 := by dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x7)]
    have hc : s1.getReg .x22 = s.getReg .x22 := by dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x7)]
    rw [ha, hb, hc, hx22]
  have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 13824502336 := by
    dsimp only [s3, s2, s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0)]
    decide
  let s4 := execInstrBr s3 (.BNE .x22 .x7 (BitVec.ofNat 13 4984))
  have hs4_eq : s4 = s3.setPC (s3.pc + 4) := gr_bne_nt s3 _ _ _ (by rw [hs3_22, hs3_7])
  have p4 : s4.pc = wordPC 1167 := by rw [hs4_eq, pc_setPC, p3, wordPC_add4]
  have hs4_mem : s4.mem = s.mem := by
    have h4 : s4.mem = s3.mem := by rw [hs4_eq, mem_setPC]
    have h3 : s3.mem = s2.mem := by dsimp only [s3, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h2 : s2.mem = s1.mem := by dsimp only [s2, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h1 : s1.mem = s.mem := by dsimp only [s1, execInstrBr]; rw [mem_setPC, mem_setReg]
    rw [h4, h3, h2, h1]
  have hs4_reg : ∀ r, r ≠ .x7 → s4.getReg r = s.getReg r := by
    intro r h7
    have h4 : s4.getReg r = s3.getReg r := by rw [hs4_eq, getReg_setPC]
    have h3 : s3.getReg r = s2.getReg r := by dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
    have h2 : s2.getReg r = s1.getReg r := by dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
    have h1 : s1.getReg r = s.getReg r := by dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
    rw [h4, h3, h2, h1]
  let s5 := execInstrBr s4 (.ADDI .x7 .x26 (BitVec.ofNat 12 2047))
  let s6 := execInstrBr s5 (.LD .x28 .x7 (BitVec.ofNat 12 2041))
  let s7 := execInstrBr s6 (.LD .x29 .x7 (BitVec.ofNat 12 2033))
  let s8 := execInstrBr s7 (.ADDI .x6 .x0 (BitVec.ofNat 12 511))
  have p5 : s5.pc = wordPC 1168 := by dsimp only [s5, execInstrBr]; rw [pc_setPC, p4, wordPC_add4]
  have p6 : s6.pc = wordPC 1169 := by dsimp only [s6, execInstrBr]; rw [pc_setPC, p5, wordPC_add4]
  have p7 : s7.pc = wordPC 1170 := by dsimp only [s7, execInstrBr]; rw [pc_setPC, p6, wordPC_add4]
  have p8 : s8.pc = wordPC 1171 := by dsimp only [s8, execInstrBr]; rw [pc_setPC, p7, wordPC_add4]
  have hs5_7 : s5.getReg .x7 = BitVec.ofNat 64 (MARK_BUF + 2047) := by
    dsimp only [s5, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
        hs4_reg .x26 (by decide), hx26, se12_ofNat_lt 2047 (by omega), ← BitVec.ofNat_add]
  have hs6_7 : s6.getReg .x7 = BitVec.ofNat 64 (MARK_BUF + 2047) := by
    dsimp only [s6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x28), hs5_7]
  have ha511 : s5.getReg .x7 + signExtend12 (BitVec.ofNat 12 2041) = BitVec.ofNat 64 (MARK_BUF + 8 * 511) := by
    rw [hs5_7, se12_ofNat_lt 2041 (by omega), ← BitVec.ofNat_add]
  have ha510 : s6.getReg .x7 + signExtend12 (BitVec.ofNat 12 2033) = BitVec.ofNat 64 (MARK_BUF + 8 * 510) := by
    rw [hs6_7, se12_ofNat_lt 2033 (by omega), ← BitVec.ofNat_add]
  have hs8_mem : s8.mem = s.mem := by
    have h8 : s8.mem = s7.mem := by dsimp only [s8, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h7 : s7.mem = s6.mem := by dsimp only [s7, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h6 : s6.mem = s5.mem := by dsimp only [s6, execInstrBr]; rw [mem_setPC, mem_setReg]
    have h5 : s5.mem = s4.mem := by dsimp only [s5, execInstrBr]; rw [mem_setPC, mem_setReg]
    rw [h8, h7, h6, h5, hs4_mem]
  have hs8_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s8.getReg r = s.getReg r := by
    intro r h6 h7 h28 h29
    have ha : s8.getReg r = s7.getReg r := by dsimp only [s8, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6]
    have hb : s7.getReg r = s6.getReg r := by dsimp only [s7, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h29]
    have hc : s6.getReg r = s5.getReg r := by dsimp only [s6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
    have hd : s5.getReg r = s4.getReg r := by dsimp only [s5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
    rw [ha, hb, hc, hd, hs4_reg r h7]
  have hs8_6 : s8.getReg .x6 = BitVec.ofNat 64 511 := by
    dsimp only [s8, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), se12_ofNat_lt 511 (by omega)]; rfl
  have hs8_28 : s8.getReg .x28 = if markOf ordered 511 then 1 else 0 := by
    have h5m : s5.mem = s.mem := by dsimp only [s5, execInstrBr]; rw [mem_setPC, mem_setReg, hs4_mem]
    have ha : s8.getReg .x28 = s7.getReg .x28 := by dsimp only [s8, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x6)]
    have hb : s7.getReg .x28 = s6.getReg .x28 := by dsimp only [s7, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x29)]
    have hc : s6.getReg .x28 = s5.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * 511)) := by
      dsimp only [s6, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), ha511]
    rw [ha, hb, hc, show s5.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * 511)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * 511)) by simp [MachineState.getMem, h5m]]
    exact hmarks 511 (by decide) (by decide)
  have hs8_29 : s8.getReg .x29 = if markOf ordered 510 then 1 else 0 := by
    have h6m : s6.mem = s.mem := by
      have ha : s6.mem = s5.mem := by dsimp only [s6, execInstrBr]; rw [mem_setPC, mem_setReg]
      have hb : s5.mem = s4.mem := by dsimp only [s5, execInstrBr]; rw [mem_setPC, mem_setReg]
      rw [ha, hb, hs4_mem]
    have ha : s8.getReg .x29 = s7.getReg .x29 := by dsimp only [s8, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x6)]
    have hb : s7.getReg .x29 = s6.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * 510)) := by
      dsimp only [s7, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), ha510]
    rw [ha, hb, show s6.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * 510)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * 510)) by simp [MachineState.getMem, h6m]]
    exact hmarks 510 (by decide) (by decide)
  have hpre8 : ∀ f',
      let rest := checkEvaluation oracle (recordRows (execute cimg f' s8 false))
      checkEvaluation oracle (recordRows (execute cimg (8 + f') s false)) =
        ((rest.1.1.charge 8 0, rest.1.2), rest.2) := fun f' => by
    have hm511 := mark_addr_valid 511 (by decide)
    have hm510 := mark_addr_valid 510 (by decide)
    rw [show 8 + f' = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + f'))))))) by omega,
        gr_eval_step_charge oracle s s1 _ _ (fetch_rt 0 (.LUI .x7 (BitVec.ofNat 20 0x67002)) (by decide) rfl s (by rw [hpc])) (ord_lui s _ _) rfl,
        gr_eval_step_charge oracle s1 s2 _ _ (fetch_rt 1 (.ADDI .x7 .x7 (BitVec.ofNat 12 1352)) (by decide) rfl s1 (by rw [p1])) (ord_addi s1 _ _ _) rfl,
        gr_eval_step_charge oracle s2 s3 _ _ (fetch_rt 2 (.SLLI .x7 .x7 (BitVec.ofNat 6 3)) (by decide) rfl s2 (by rw [p2])) (ord_slli s2 _ _ _) rfl,
        gr_eval_step_charge oracle s3 s4 _ _ (fetch_rt 3 (.BNE .x22 .x7 (BitVec.ofNat 13 4984)) (by decide) rfl s3 (by rw [p3])) (ord_bne s3 _ _ _) rfl,
        gr_eval_step_charge oracle s4 s5 _ _ (fetch_gh 0 (.ADDI .x7 .x26 (BitVec.ofNat 12 2047)) (by decide) rfl s4 (by rw [p4])) (ord_addi s4 _ _ _) rfl,
        gr_eval_step_charge oracle s5 s6 _ _ (fetch_gh 1 (.LD .x28 .x7 (BitVec.ofNat 12 2041)) (by decide) rfl s5 (by rw [p5]))
          (ord_ld s5 _ _ _ (by rw [ha511]; exact hm511.2.1) (by rw [ha511]; exact hm511.2.2)) rfl,
        gr_eval_step_charge oracle s6 s7 _ _ (fetch_gh 2 (.LD .x29 .x7 (BitVec.ofNat 12 2033)) (by decide) rfl s6 (by rw [p6]))
          (ord_ld s6 _ _ _ (by rw [ha510]; exact hm510.2.1) (by rw [ha510]; exact hm510.2.2)) rfl,
        gr_eval_step_charge oracle s7 s8 _ _ (fetch_gh 3 (.ADDI .x6 .x0 (BitVec.ofNat 12 511)) (by decide) rfl s7 (by rw [p7])) (ord_addi s7 _ _ _) rfl]
    simp only [gr_charge_fold, Nat.reduceAdd]
  -- Helper combining rows0 with spine left-child paths for every marked g ∈ [256..509]
  have hmid : ∀ (rows : List PublicRow) (k : Nat), 6 ≤ k →
      (∀ j ≤ k, Rows.Path (GradedStep rows) (2 ^ (j + 2) - 2) (21 - j) (j + 1)
        (readBuf32 s (NODE_BUF + 32 * (2 ^ (j + 2) - 2))) (readBuf32 s rootPtr)) →
      ∀ g, 256 ≤ g → g < 510 → markOf ordered g = true →
        Rows.Path (GradedStep (rows0 ++ rows)) g 14 8
          (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 s rootPtr) := by
    intro rows k hk6 hl_paths g hg1 hg2 hmg
    have hjoin : ∀ (j : Nat), j ≤ 6 →
        let q := 2 ^ (j + 2) - 2
        (q = 254 ∨ q = 126 ∨ q = 62 ∨ q = 30 ∨ q = 14 ∨ q = 6 ∨ q = 2) →
        g / 2 ^ (7 - j) = q →
        Nat.log2 q = j + 1 →
        Rows.Path (GradedStep (rows0 ++ rows)) g 14 8
          (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 s rootPtr) := by
      intro j hj q hq hdiv hlog
      have hmq : markOf ordered q = true := by
        have hq1 : 1 ≤ q := by rcases hq with h | h | h | h | h | h | h <;> omega
        exact hdiv ▸ markOf_ancestor ordered g (7 - j) (by omega) (by omega) hmg
      have hpre := hnode_paths q hq hmq g hg1 (by omega) ⟨7 - j, hdiv⟩ hmg
      rw [hlog, show 8 - (j + 1) = 7 - j by omega] at hpre
      have hpre' := Path.mono_step (fun _ _ _ _ => gradedStep_mono (fun v hv => List.mem_append_left rows hv)) hpre
      have hsuf := hl_paths j (by omega)
      have hsuf' := Path.mono_step (fun _ _ _ _ => gradedStep_mono (fun v hv => List.mem_append_right rows0 hv)) hsuf
      have hcat := gr_path_trans hpre' (by rw [hdiv, show 14 + (7 - j) = 21 - j by omega]; exact hsuf')
      rwa [show (7 - j) + (j + 1) = 8 by omega] at hcat
    by_cases h508 : 508 ≤ g
    · exact hjoin 6 (by decide) (Or.inl rfl) (by omega) (by decide)
    · by_cases h504 : 504 ≤ g
      · exact hjoin 5 (by decide) (Or.inr (Or.inl rfl)) (by omega) (by decide)
      · by_cases h496 : 496 ≤ g
        · exact hjoin 4 (by decide) (Or.inr (Or.inr (Or.inl rfl))) (by omega) (by decide)
        · by_cases h480 : 480 ≤ g
          · exact hjoin 3 (by decide) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by omega) (by decide)
          · by_cases h448 : 448 ≤ g
            · exact hjoin 2 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by omega) (by decide)
            · by_cases h384 : 384 ≤ g
              · exact hjoin 1 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (by omega) (by decide)
              · exact hjoin 0 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (by omega) (by decide)
  -- Helper dispatching gr_init_run + gr_iter_loop from wordPC 1177
  have hrun_from_1177 : ∀ (u : MachineState) (pre target k : Nat),
      pre ≤ 12 → target < 512 → k ≤ 7 →
      target / 2 = 2 ^ (k + 1) - 1 →
      (∀ j ≤ k, target ≠ 2 ^ (j + 1) - 1) →
      u.pc = wordPC 1177 → u.mem = s.mem →
      u.getReg .x6 = BitVec.ofNat 64 target →
      u.getReg .x9 = BitVec.ofNat 64 rootPtr →
      u.getReg .x25 = BitVec.ofNat 64 NODE_BUF →
      (∀ f',
        let rest := checkEvaluation oracle (recordRows (execute cimg f' u false))
        checkEvaluation oracle (recordRows (execute cimg (pre + f') s false)) =
          ((rest.1.1.charge pre 0, rest.1.2), rest.2)) →
      ∃ (ex : Execution) (rows : List PublicRow) (cyc oc : Nat),
        rows.length = oc ∧ oc ≤ 2040 ∧ cyc ≤ 31000 ∧ cyc + oc ≤ 31000 ∧
        checkEvaluation oracle (recordRows (execute cimg (cyc + oc + fuel) s false)) =
          ((ex, rows), oc) ∧
        ex.cycles = cyc + oc * COMPRESSION_CYCLES ∧ ex.oracleCalls = oc ∧
        ex.exit ≠ .unfinished ∧
        (ex.exit = .success →
          (∀ j ≤ k, 2 ^ (j + 2) - 2 ≠ target →
            Rows.Path (GradedStep rows) (2 ^ (j + 2) - 2) (21 - j) (j + 1)
              (readBuf32 s (NODE_BUF + 32 * (2 ^ (j + 2) - 2))) (readBuf32 s rootPtr)) ∧
          (2 ^ (k + 2) - 1 ≠ target →
            Rows.Path (GradedStep rows) (2 ^ (k + 2) - 1) (21 - k) (k + 1)
              (readBuf32 s (NODE_BUF + 32 * (2 ^ (k + 2) - 1))) (readBuf32 s rootPtr))) := by
    intro u pre target k hpre ht_lt hk hdiv ht_nosp upc umem u6 u9 u25 hpre_run
    obtain ⟨w, hw_pc, hw_mem, hw_5, hw_11, hw_13, hw_18, hw_19, hw_reg, hw_run⟩ :=
      gr_init_run oracle u target ht_lt upc u6
    obtain ⟨ex, rows, cyc_l, oc_l, hr_len, hoc_l, hcyc_l, hrun_l, hex_cyc, hex_oc, hfin_l, hacc⟩ :=
      gr_iter_loop oracle target k 1 ht_lt hk (by decide) (by decide) ht_nosp w rootPtr fuel hw_pc
        hw_5 ((hw_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u9)
        hw_11 hw_13 hw_18 hw_19
        ((hw_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u25)
        hdiv hroot_al hroot_fit hroot_out
        (fun n hn1 hn2 => by rw [gr_readBuf32_mem_congr w s _ (hw_mem.trans umem)]; exact htags n hn1 hn2)
    have hws_mem : w.mem = s.mem := hw_mem.trans umem
    refine ⟨ex.charge (pre + 5) 0, rows, pre + 5 + cyc_l, oc_l, hr_len, by omega, by omega, by omega, ?_,
      by simp only [Execution.charge, hex_cyc]; omega, by simp only [Execution.charge, hex_oc]; omega, by simp [Execution.charge, hfin_l], ?_⟩
    · rw [show (pre + 5 + cyc_l) + oc_l + fuel = pre + (5 + (cyc_l + oc_l + fuel)) by omega,
          hpre_run, hw_run, hrun_l]
      simp only [gr_charge_fold, Nat.reduceAdd]
    · intro hok; simp only [Execution.charge] at hok
      obtain ⟨hl, hr⟩ := hacc hok
      constructor
      · intro j hj hev_ne
        have hp := hl j hj hev_ne
        rwa [gr_readBuf32_mem_congr w s _ hws_mem, gr_readBuf32_mem_congr w s _ hws_mem] at hp
      · intro hne
        have hp := hr hne
        rwa [gr_readBuf32_mem_congr w s _ hws_mem, gr_readBuf32_mem_congr w s _ hws_mem] at hp
  -- Case split on MARK[511] and MARK[510] at ch[1171..1176]
  let s9 := execInstrBr s8 (.BEQ .x28 .x0 (BitVec.ofNat 13 16))
  by_cases hm511 : markOf ordered 511 = true
  · have hne0 : s8.getReg .x28 ≠ s8.getReg .x0 := by
      rw [hs8_28, hm511, if_pos rfl, show s8.getReg .x0 = 0#64 from rfl]; decide
    have hs9_eq : s9 = s8.setPC (s8.pc + 4) := gr_beq_nt s8 _ _ _ hne0
    have p9 : s9.pc = wordPC 1172 := by rw [hs9_eq, pc_setPC, p8, wordPC_add4]
    have h9_29 : s9.getReg .x29 = if markOf ordered 510 then 1 else 0 := by rw [hs9_eq, getReg_setPC, hs8_29]
    let s10 := execInstrBr s9 (.BNE .x29 .x0 (BitVec.ofNat 13 4960))
    by_cases hm510 : markOf ordered 510 = true
    · -- Both 511 and 510 marked: ch[1172] -> 364 (.failure in 13 cycles, 0 oracle calls)
      have hne0' : s9.getReg .x29 ≠ s9.getReg .x0 := by
        rw [h9_29, hm510, if_pos rfl, show s9.getReg .x0 = 0#64 from rfl]; decide
      have hs10_eq : s10 = s9.setPC (s9.pc + signExtend13 (BitVec.ofNat 13 4960)) := gr_bne_t s9 _ _ _ hne0'
      have p10 : s10.pc = wordPC 364 := by rw [hs10_eq, pc_setPC, p9]; exact se13_1172_to_364
      obtain ⟨t_fail, ht_fail⟩ := reject_364_run oracle s10 fuel p10
      refine ⟨⟨.failure, t_fail, 13, 0⟩, [], 13, 0, rfl, by omega, by omega, by omega, ?_, rfl, rfl, by simp,
        fun h => by cases h⟩
      rw [show 13 + 0 + fuel = 8 + (1 + (1 + (3 + fuel))) by omega,
          hpre8,
          gr_eval_step_charge oracle s8 s9 _ _ (fetch_gh 4 (.BEQ .x28 .x0 (BitVec.ofNat 13 16)) (by decide) rfl s8 (by rw [p8])) (ord_beq s8 _ _ _) rfl,
          gr_eval_step_charge oracle s9 s10 _ _ (fetch_gh 5 (.BNE .x29 .x0 (BitVec.ofNat 13 4960)) (by decide) rfl s9 (by rw [p9])) (ord_bne s9 _ _ _) rfl,
          ht_fail]
      simp only [gr_charge_fold, Execution.charge]
    · -- MARK[511] = true, MARK[510] = false -> target = 510, k = 7
      have h510f : markOf ordered 510 = false := Bool.eq_false_iff.mpr hm510
      have heq0' : s9.getReg .x29 = s9.getReg .x0 := by
        rw [h9_29, h510f]; rfl
      have hs10_eq : s10 = s9.setPC (s9.pc + 4) := gr_bne_nt s9 _ _ _ heq0'
      have p10 : s10.pc = wordPC 1173 := by rw [hs10_eq, pc_setPC, p9, wordPC_add4]
      let s11 := execInstrBr s10 (.ADDI .x6 .x0 (BitVec.ofNat 12 510))
      let s12 := execInstrBr s11 (.JAL .x0 (BitVec.ofNat 21 12))
      have p11 : s11.pc = wordPC 1174 := by dsimp only [s11, execInstrBr]; rw [pc_setPC, p10, wordPC_add4]
      have p12 : s12.pc = wordPC 1177 := by dsimp only [s12, execInstrBr]; rw [pc_setPC, p11]; exact se21_1174_to_1177
      have h12_mem : s12.mem = s.mem := by
        have ha : s12.mem = s11.mem := by dsimp only [s12, execInstrBr]; rw [mem_setPC, mem_setReg]
        have hb : s11.mem = s10.mem := by dsimp only [s11, execInstrBr]; rw [mem_setPC, mem_setReg]
        rw [ha, hb, hs10_eq, mem_setPC, hs9_eq, mem_setPC, hs8_mem]
      have h12_6 : s12.getReg .x6 = BitVec.ofNat 64 510 := by
        have ha : s12.getReg .x6 = s11.getReg .x6 := by dsimp only [s12, execInstrBr]; rw [getReg_setPC]; simp [MachineState.setReg, MachineState.getReg]
        have hb : s11.getReg .x6 = BitVec.ofNat 64 510 := by
          dsimp only [s11, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), se12_ofNat_lt 510 (by omega)]; rfl
        rw [ha, hb]
      have h12_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s12.getReg r = s.getReg r := by
        intro r h6 h7 h28 h29
        have ha : s12.getReg r = s11.getReg r := by dsimp only [s12, execInstrBr]; rw [getReg_setPC]; simp [MachineState.setReg, MachineState.getReg]
        have hb : s11.getReg r = s10.getReg r := by dsimp only [s11, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6]
        rw [ha, hb, hs10_eq, getReg_setPC, hs9_eq, getReg_setPC, hs8_reg r h6 h7 h28 h29]
      obtain ⟨ex, rows, cyc, oc, hrl, hoc, hcyc, hstep, hrun, hxc, hxoc, hfin, hacc⟩ :=
        hrun_from_1177 s12 12 510 7 (by decide) (by decide) (by decide) (by decide)
          (fun j hj => by interval_cases j <;> decide) p12 h12_mem h12_6
          ((h12_reg .x9 (by decide) (by decide) (by decide) (by decide)).trans hx9)
          ((h12_reg .x25 (by decide) (by decide) (by decide) (by decide)).trans hx25)
          (fun f' => by
            rw [show 12 + f' = 8 + (1 + (1 + (1 + (1 + f')))) by omega,
                hpre8,
                gr_eval_step_charge oracle s8 s9 _ _ (fetch_gh 4 (.BEQ .x28 .x0 (BitVec.ofNat 13 16)) (by decide) rfl s8 (by rw [p8])) (ord_beq s8 _ _ _) rfl,
                gr_eval_step_charge oracle s9 s10 _ _ (fetch_gh 5 (.BNE .x29 .x0 (BitVec.ofNat 13 4960)) (by decide) rfl s9 (by rw [p9])) (ord_bne s9 _ _ _) rfl,
                gr_eval_step_charge oracle s10 s11 _ _ (fetch_gh 6 (.ADDI .x6 .x0 (BitVec.ofNat 12 510)) (by decide) rfl s10 (by rw [p10])) (ord_addi s10 _ _ _) rfl,
                gr_eval_step_charge oracle s11 s12 _ _ (fetch_gh 7 (.JAL .x0 (BitVec.ofNat 21 12)) (by decide) rfl s11 (by rw [p11])) (ord_jal s11 _ _) rfl]
            simp only [gr_charge_fold, Nat.reduceAdd])
      refine ⟨ex, rows, cyc, oc, hrl, hoc, hcyc, hstep, hrun, hxc, hxoc, hfin, fun hok => ?_⟩
      obtain ⟨hl, hr⟩ := hacc hok
      refine ⟨fun ⟨_, h510⟩ => hm510 h510, fun g hg1 hg2 hmg => ?_⟩
      by_cases hg511 : g = 511
      · subst hg511
        exact Path.mono_step (fun _ _ _ _ => gradedStep_mono (fun v hv => List.mem_append_right rows0 hv))
          (hr (by decide))
      · have hg510 : g ≠ 510 := fun heq => by subst heq; exact hm510 hmg
        exact hmid rows 6 (le_refl 6) (fun j hj => hl j (by omega) (by interval_cases j <;> decide)) g hg1 (by omega) hmg
  · -- MARK[511] = false: ch[1171] -> ch[1175]
    have h511f : markOf ordered 511 = false := Bool.eq_false_iff.mpr hm511
    have heq0 : s8.getReg .x28 = s8.getReg .x0 := by
      rw [hs8_28, h511f]; rfl
    have hs9_eq : s9 = s8.setPC (s8.pc + signExtend13 (BitVec.ofNat 13 16)) := gr_beq_t s8 _ _ _ heq0
    have p9 : s9.pc = wordPC 1175 := by
      rw [hs9_eq, pc_setPC, p8, se13_ofNat_lt 16 (by omega)]; exact wordPC_add_words 1171 4 (by norm_num)
    have h9_29 : s9.getReg .x29 = if markOf ordered 510 then 1 else 0 := by rw [hs9_eq, getReg_setPC, hs8_29]
    let s10 := execInstrBr s9 (.BNE .x29 .x0 (BitVec.ofNat 13 8))
    by_cases hm510 : markOf ordered 510 = true
    · -- MARK[511] = false, MARK[510] = true -> target = 511, k = 7
      have hne0' : s9.getReg .x29 ≠ s9.getReg .x0 := by
        rw [h9_29, hm510, if_pos rfl, show s9.getReg .x0 = 0#64 from rfl]; decide
      have hs10_eq : s10 = s9.setPC (s9.pc + signExtend13 (BitVec.ofNat 13 8)) := gr_bne_t s9 _ _ _ hne0'
      have p10 : s10.pc = wordPC 1177 := by
        rw [hs10_eq, pc_setPC, p9, se13_ofNat_lt 8 (by omega)]; exact wordPC_add_words 1175 2 (by norm_num)
      have h10_mem : s10.mem = s.mem := by rw [hs10_eq, mem_setPC, hs9_eq, mem_setPC, hs8_mem]
      have h10_6 : s10.getReg .x6 = BitVec.ofNat 64 511 := by rw [hs10_eq, getReg_setPC, hs9_eq, getReg_setPC, hs8_6]
      have h10_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s10.getReg r = s.getReg r := fun r h6 h7 h28 h29 => by
        rw [hs10_eq, getReg_setPC, hs9_eq, getReg_setPC, hs8_reg r h6 h7 h28 h29]
      obtain ⟨ex, rows, cyc, oc, hrl, hoc, hcyc, hstep, hrun, hxc, hxoc, hfin, hacc⟩ :=
        hrun_from_1177 s10 10 511 7 (by decide) (by decide) (by decide) (by decide)
          (fun j hj => by interval_cases j <;> decide) p10 h10_mem h10_6
          ((h10_reg .x9 (by decide) (by decide) (by decide) (by decide)).trans hx9)
          ((h10_reg .x25 (by decide) (by decide) (by decide) (by decide)).trans hx25)
          (fun f' => by
            rw [show 10 + f' = 8 + (1 + (1 + f')) by omega,
                hpre8,
                gr_eval_step_charge oracle s8 s9 _ _ (fetch_gh 4 (.BEQ .x28 .x0 (BitVec.ofNat 13 16)) (by decide) rfl s8 (by rw [p8])) (ord_beq s8 _ _ _) rfl,
                gr_eval_step_charge oracle s9 s10 _ _ (fetch_gh 8 (.BNE .x29 .x0 (BitVec.ofNat 13 8)) (by decide) rfl s9 (by rw [p9])) (ord_bne s9 _ _ _) rfl]
            simp only [gr_charge_fold, Nat.reduceAdd])
      refine ⟨ex, rows, cyc, oc, hrl, hoc, hcyc, hstep, hrun, hxc, hxoc, hfin, fun hok => ?_⟩
      obtain ⟨hl, _⟩ := hacc hok
      refine ⟨fun ⟨h511, _⟩ => hm511 h511, fun g hg1 hg2 hmg => ?_⟩
      by_cases hg510 : g = 510
      · subst hg510
        exact Path.mono_step (fun _ _ _ _ => gradedStep_mono (fun v hv => List.mem_append_right rows0 hv))
          (hl 7 (le_refl 7) (by decide))
      · have hg511 : g ≠ 511 := fun heq => by subst heq; exact hm511 hmg
        exact hmid rows 7 (by decide) (fun j hj => hl j hj (by interval_cases j <;> decide)) g hg1 (by omega) hmg
    · -- MARK[511] = false, MARK[510] = false -> target = 255, k = 6
      have h510f : markOf ordered 510 = false := Bool.eq_false_iff.mpr hm510
      have heq0' : s9.getReg .x29 = s9.getReg .x0 := by
        rw [h9_29, h510f]; rfl
      have hs10_eq : s10 = s9.setPC (s9.pc + 4) := gr_bne_nt s9 _ _ _ heq0'
      have p10 : s10.pc = wordPC 1176 := by rw [hs10_eq, pc_setPC, p9, wordPC_add4]
      let s11 := execInstrBr s10 (.ADDI .x6 .x0 (BitVec.ofNat 12 255))
      have p11 : s11.pc = wordPC 1177 := by dsimp only [s11, execInstrBr]; rw [pc_setPC, p10, wordPC_add4]
      have h11_mem : s11.mem = s.mem := by
        have ha : s11.mem = s10.mem := by dsimp only [s11, execInstrBr]; rw [mem_setPC, mem_setReg]
        rw [ha, hs10_eq, mem_setPC, hs9_eq, mem_setPC, hs8_mem]
      have h11_6 : s11.getReg .x6 = BitVec.ofNat 64 255 := by
        dsimp only [s11, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), se12_ofNat_lt 255 (by omega)]; rfl
      have h11_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s11.getReg r = s.getReg r := fun r h6 h7 h28 h29 => by
        have ha : s11.getReg r = s10.getReg r := by dsimp only [s11, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6]
        rw [ha, hs10_eq, getReg_setPC, hs9_eq, getReg_setPC, hs8_reg r h6 h7 h28 h29]
      obtain ⟨ex, rows, cyc, oc, hrl, hoc, hcyc, hstep, hrun, hxc, hxoc, hfin, hacc⟩ :=
        hrun_from_1177 s11 11 255 6 (by decide) (by decide) (by decide) (by decide)
          (fun j hj => by interval_cases j <;> decide) p11 h11_mem h11_6
          ((h11_reg .x9 (by decide) (by decide) (by decide) (by decide)).trans hx9)
          ((h11_reg .x25 (by decide) (by decide) (by decide) (by decide)).trans hx25)
          (fun f' => by
            rw [show 11 + f' = 8 + (1 + (1 + (1 + f'))) by omega,
                hpre8,
                gr_eval_step_charge oracle s8 s9 _ _ (fetch_gh 4 (.BEQ .x28 .x0 (BitVec.ofNat 13 16)) (by decide) rfl s8 (by rw [p8])) (ord_beq s8 _ _ _) rfl,
                gr_eval_step_charge oracle s9 s10 _ _ (fetch_gh 8 (.BNE .x29 .x0 (BitVec.ofNat 13 8)) (by decide) rfl s9 (by rw [p9])) (ord_bne s9 _ _ _) rfl,
                gr_eval_step_charge oracle s10 s11 _ _ (fetch_gh 9 (.ADDI .x6 .x0 (BitVec.ofNat 12 255)) (by decide) rfl s10 (by rw [p10])) (ord_addi s10 _ _ _) rfl]
            simp only [gr_charge_fold, Nat.reduceAdd])
      refine ⟨ex, rows, cyc, oc, hrl, hoc, hcyc, hstep, hrun, hxc, hxoc, hfin, fun hok => ?_⟩
      obtain ⟨hl, _⟩ := hacc hok
      refine ⟨fun ⟨h511, _⟩ => hm511 h511, fun g hg1 hg2 hmg => ?_⟩
      have hg511 : g ≠ 511 := fun heq => by subst heq; exact hm511 hmg
      have hg510 : g ≠ 510 := fun heq => by subst heq; exact hm510 hmg
      exact hmid rows 6 (by decide) (fun j hj => hl j hj (by interval_cases j <;> decide)) g hg1 (by omega) hmg

end CommitGolfCandidate.W64C7.CheckFrontier
