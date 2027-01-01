import CommitGolfCandidate.W64C7CheckRec

/-! # W64-C7+d14+d8 concrete RV64 slice proofs for `leafA`, `quartet`, `level_step`, and `group_check`

Sits cleanly above `W64C7CheckRec.lean` (no edits to `CheckCap`/`Unpack`/`Frontier`/`Hard`/`Check`/`CheckRec`):
1. `leaf_a_run` (`ch[500..566]`, `67` steps, `81` cycles = `65 + 2 * PERMUTATION_CYCLES`, `2` perm calls)
   - Also exposes `x11 = 200` and `x13 = 1` for direct handoff to `quartet_run_exact`.
2. `quartet_run_exact` (`ch[367..493]` + `ch[567..572]`, `132`/`133` steps, `139`/`140` cycles, `1` perm call)
   - Spec adjustment vs `CheckRec.QuartetSpec`: adds `hx11 : s.getReg .x11 = BitVec.ofNat 64 200`,
     `hx13 : s.getReg .x13 = 1` (preserved from `leaf_b_run`/`leaf_a_run`), and quantifies `steps ≤ 133`, `cyc ≤ 140`
     (even `q = pos.val / 4` takes `BNE` at `ch[569]`, giving `132` steps / `139` cycles; odd `q` gives `133` / `140`).
3. `pair_copy_high_run` (`ch[148..231]`), `pair_copy_low_run` (`ch[65..147]`), `high_compress_run` (`ch[232..235]`,
   `ch[573..579]`), `low_to_narrow9_run` (`ch[232]`, `ch[577..581]`), `low_to_hard_run` (`ch[232]`, `ch[577..588]`),
   `hard_dispatch_d15_framed` (`ch[1585..1827]` with `mem` frame), `level_tail_step` (`ch[236..239]`), and
   `level_step_run` (`ch[63..239]`, composing `hard_dispatch_d15_framed`, `hard_dispatch_run`, and `narrow_tail_run`,
   exact `COMPRESSION_CYCLES = 8`, matching remote `W64C7CheckHard.lean`'s `2 * armOf h + 11 * k h + 12` steps and
   `2 * armOf h + 10 * k h + 12 + k h * COMPRESSION_CYCLES` cycles).
   - Spec adjustment vs `CheckRec.LevelStepSpec`: adds `h9_hi16 : x29 = 9 → (readBuf32 s OUT_BUF).extractLsb' 240 16 = 0`
     and postcondition `x29 = 10 → (readBuf32 t OUT_BUF).extractLsb' 240 16 = 0` (already guaranteed by `x29 = 10`
     being `.wide` via `wideStore_hi16_zero`, needed for `U` on odd `node` at `x29 = 9`).
4. `group_check_run_exact` (`ch[240..273]`, `0` calls, `≤ 21` steps/cycles on mismatch, `≤ 24` steps/cycles on accept)
   - Spec adjustment vs `CheckRec.GroupCheckSpec`: adds `hidx : idx < LENGTH`, `hrem_lt : rem < 2 ^ 64`,
     `hmark_bin : s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0 ∨ s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1`,
     and relaxes accept bound from `≤ 22` to `≤ 24` (`240..245 (6) + 246..258 (13) + 269..273 (5) = 24`).
-/
namespace CommitGolfCandidate.W64C7.CheckRec2

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open GradedParent.C2.T
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
abbrev isAHead := TwoPermutationPrototype.Sampling.isAHead
abbrev pinnedFirstRow := TwoPermutationPrototype.Sampling.pinnedFirstRow
abbrev pinnedSecondRow := TwoPermutationPrototype.Sampling.pinnedSecondRow
abbrev pinnedPositionTag := TwoPermutationPrototype.Sampling.pinnedPositionTag
abbrev quartetEncode := TwoPermutationPrototype.Sampling.quartetEncode
abbrev quartetNode := TwoPermutationPrototype.Sampling.quartetNode
abbrev REC_BUF := CommitGolfCandidate.W64C7.CheckUnpack.REC_BUF
abbrev Canonical := GradedParent.C2.T.Rows.Canonical
abbrev hardStore := GradedParent.C2.T.Rows.hardStore
abbrev hardStore_canonical := GradedParent.C2.T.Rows.hardStore_canonical
abbrev narrowStore := GradedParent.C2.T.Rows.narrowStore
abbrev narrowStore_canonical := GradedParent.C2.T.Rows.narrowStore_canonical
abbrev StepAt := GradedParent.C2.T.Rows.StepAt
abbrev OUT_BUF := CommitGolfCandidate.W64C7.CheckHard.OUT_BUF
abbrev PAIR_BUF := CommitGolfCandidate.W64C7.CheckHard.PAIR_BUF
abbrev entryWords := CommitGolfCandidate.W64C7.CheckRec.entryWords
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack
open CommitGolfCandidate.W64C7.CheckCap CommitGolfCandidate.W64C7.CheckFrontier
open CommitGolfCandidate.W64C7.CheckRec

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 200000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

/-! ### Section 1: Single-instruction, execution-composition, byte, and bit helpers -/

private theorem bv_add_ofNat (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt h]

private theorem bv_sub_ofNat (a b : Nat) (hba : b ≤ a) (ha : a < 2 ^ 64) (hb : b ≤ 2048) (hb0 : 0 < b) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 (4096 - b)) = BitVec.ofNat 64 (a - b) := by
  rw [se12_neg b hb0 hb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private theorem bv_shl_ofNat (a k : Nat) (h : a * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right a (by positivity)) h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt h]

private theorem bv_shr_ofNat (a k : Nat) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self a _) ha)]

private theorem bv_and_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 b = BitVec.ofNat 64 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  have hle : a &&& b ≤ a := Nat.and_le_left
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : a &&& b < 2 ^ 64)]

private theorem bv_xor_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hx : a ^^^ b < 2 ^ 64) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b = BitVec.ofNat 64 (a ^^^ b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hx]

private theorem bv_ult_iff_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true ↔ a < b := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem getReg_wr_eq (s : MachineState) (rd : Reg) (v : Word) (h : rd ≠ .x0) :
    ((s.setReg rd v).setPC (s.pc + 4)).getReg rd = v := by
  rw [getReg_setPC, getReg_setReg_eq _ _ _ h]

private theorem getReg_wr_ne (s : MachineState) (rd r : Reg) (v : Word) (h : r ≠ rd) :
    ((s.setReg rd v).setPC (s.pc + 4)).getReg r = s.getReg r := by
  rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h]

private theorem getReg_pc4 (s : MachineState) (npc : Word) (r : Reg) :
    (s.setPC npc).getReg r = s.getReg r :=
  getReg_setPC s npc r

private theorem getReg_jal_x0 (s : MachineState) (imm : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := by
  unfold execInstrBr; rw [getReg_setPC, getReg_setReg_x0]

private theorem pc_jal_x0 (s : MachineState) (imm : BitVec 21) :
    (execInstrBr s (.JAL .x0 imm)).pc = s.pc + signExtend21 imm := by
  unfold execInstrBr; exact pc_setPC _ _

private theorem mem_jal_x0 (s : MachineState) (imm : BitVec 21) :
    (execInstrBr s (.JAL .x0 imm)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

private theorem pc_add_reg (s : MachineState) (rd rs1 rs2 : Reg) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.ADD rd rs1 rs2)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

private theorem pc_addi (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.ADDI rd rs1 imm)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

private theorem pc_andi (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.ANDI rd rs1 imm)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

private theorem pc_xori (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.XORI rd rs1 imm)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

private theorem pc_slli (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.SLLI rd rs1 sh)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

private theorem pc_srli (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.SRLI rd rs1 sh)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

private theorem pc_lui (s : MachineState) (rd : Reg) (imm : BitVec 20) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.LUI rd imm)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

private theorem pc_ld (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.LD rd rs1 imm)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

private theorem pc_sd (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.SD rs1 rs2 imm)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

private theorem pc_sh (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.SH rs1 rs2 imm)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

private theorem reg_add_eq (s : MachineState) (rd rs1 rs2 : Reg) (h : rd ≠ .x0) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg rd = s.getReg rs1 + s.getReg rs2 := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

private theorem reg_add_ne (s : MachineState) (rd rs1 rs2 r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

private theorem reg_addi_eq (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg rd = s.getReg rs1 + signExtend12 imm := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

private theorem reg_addi_ne (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

private theorem reg_andi_eq (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr s (.ANDI rd rs1 imm)).getReg rd = s.getReg rs1 &&& signExtend12 imm := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

private theorem reg_andi_ne (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.ANDI rd rs1 imm)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

private theorem reg_xori_eq (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr s (.XORI rd rs1 imm)).getReg rd = s.getReg rs1 ^^^ signExtend12 imm := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

private theorem reg_xori_ne (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.XORI rd rs1 imm)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

private theorem reg_slli_eq (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) (h : rd ≠ .x0) :
    (execInstrBr s (.SLLI rd rs1 sh)).getReg rd = s.getReg rs1 <<< sh.toNat := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

private theorem reg_slli_ne (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.SLLI rd rs1 sh)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

private theorem reg_srli_eq (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) (h : rd ≠ .x0) :
    (execInstrBr s (.SRLI rd rs1 sh)).getReg rd = s.getReg rs1 >>> sh.toNat := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

private theorem reg_srli_ne (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.SRLI rd rs1 sh)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

private theorem reg_lui_eq (s : MachineState) (rd : Reg) (imm : BitVec 20) (h : rd ≠ .x0) :
    (execInstrBr s (.LUI rd imm)).getReg rd = BitVec.signExtend 64 (imm.zeroExtend 32 <<< 12) := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

private theorem reg_lui_ne (s : MachineState) (rd : Reg) (imm : BitVec 20) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.LUI rd imm)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

private theorem reg_ld_eq (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr s (.LD rd rs1 imm)).getReg rd = s.getMem (s.getReg rs1 + signExtend12 imm) := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

private theorem reg_ld_ne (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.LD rd rs1 imm)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

private theorem reg_sd (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) (r : Reg) :
    (execInstrBr s (.SD rs1 rs2 imm)).getReg r = s.getReg r := by
  unfold execInstrBr; rw [getReg_setPC, getReg_setMem]

private theorem reg_sh (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) (r : Reg) :
    (execInstrBr s (.SH rs1 rs2 imm)).getReg r = s.getReg r := by
  unfold execInstrBr; rw [getReg_setPC]; rfl

private theorem mem_add (s : MachineState) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.ADD rd rs1 rs2)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

private theorem mem_addi (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

private theorem mem_andi (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ANDI rd rs1 imm)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

private theorem mem_xori (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.XORI rd rs1 imm)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

private theorem mem_slli (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SLLI rd rs1 sh)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

private theorem mem_srli (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SRLI rd rs1 sh)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

private theorem mem_lui (s : MachineState) (rd : Reg) (imm : BitVec 20) :
    (execInstrBr s (.LUI rd imm)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

private theorem mem_ld (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.LD rd rs1 imm)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

private theorem mem_sd (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 imm)).mem = (s.setMem (s.getReg rs1 + signExtend12 imm) (s.getReg rs2)).mem := by
  unfold execInstrBr; exact mem_setPC _ _

private theorem mem_sh (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.SH rs1 rs2 imm)).mem =
      (s.setHalfword (s.getReg rs1 + signExtend12 imm) ((s.getReg rs2).truncate 16)).mem := by
  unfold execInstrBr; exact mem_setPC _ _

private theorem beq_taken_eq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.getReg rs1 = s.getReg rs2) :
    execInstrBr s (.BEQ rs1 rs2 imm) = s.setPC (s.pc + signExtend13 imm) := by
  simp [execInstrBr, h]

private theorem beq_not_eq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.getReg rs1 ≠ s.getReg rs2) :
    execInstrBr s (.BEQ rs1 rs2 imm) = s.setPC (s.pc + 4) := by
  simp [execInstrBr, h]

private theorem bne_taken_eq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.getReg rs1 ≠ s.getReg rs2) :
    execInstrBr s (.BNE rs1 rs2 imm) = s.setPC (s.pc + signExtend13 imm) := by
  simp [execInstrBr, h]

private theorem bne_not_eq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.getReg rs1 = s.getReg rs2) :
    execInstrBr s (.BNE rs1 rs2 imm) = s.setPC (s.pc + 4) := by
  simp [execInstrBr, h]

private theorem bgeu_taken_eq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : BitVec.ult (s.getReg rs1) (s.getReg rs2) ≠ true) :
    execInstrBr s (.BGEU rs1 rs2 imm) = s.setPC (s.pc + signExtend13 imm) := by
  simp [execInstrBr, h]

private theorem bgeu_not_eq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true) :
    execInstrBr s (.BGEU rs1 rs2 imm) = s.setPC (s.pc + 4) := by
  simp [execInstrBr, h]

/-- Semigroup law for coin-free `execute`: splits `a + b` steps at step `a`. -/
private theorem execute_add (img : Image) (a b : Nat) (s : MachineState) :
    execute img (a + b) s false = (do
      let z ← execute img a s false
      if z.exit = .unfinished then
        let z' ← execute img b z.state false
        pure (z'.charge z.cycles z.oracleCalls)
      else
        pure z) := by
  induction a generalizing s with
  | zero =>
    rw [Nat.zero_add, execute]
    simp only [pure_bind, ↓reduceIte]
    have hid : (fun z' : Execution => (Pure.pure (z'.charge 0 0) : OracleComp World Execution)) = Pure.pure := by
      funext z'; cases z'; simp [Execution.charge]
    rw [hid, bind_pure]
  | succ a ih =>
    rw [Nat.succ_add]
    have hstep_ord : ∀ (ins : Instruction),
        (match ordinaryStep s ins with
         | none => (pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 } : OracleComp World Execution)
         | some next => do
             let r ← execute img (a + b) next false
             pure (r.charge (instructionCycles ins) 0)) =
        (do
          let z ← match ordinaryStep s ins with
            | none => pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
            | some next => do
                let r ← execute img a next false
                pure (r.charge (instructionCycles ins) 0)
          if z.exit = .unfinished then
            let z' ← execute img b z.state false
            pure (z'.charge z.cycles z.oracleCalls)
          else pure z) := fun ins => by
      cases ho : ordinaryStep s ins with
      | none => simp
      | some nxt =>
        simp only [bind_assoc, pure_bind]
        rw [ih nxt]
        simp only [bind_assoc, pure_bind]
        apply bind_congr; intro z
        by_cases hz : z.exit = .unfinished
        · have hc : (z.charge (instructionCycles ins) 0).exit = .unfinished := by cases z; exact hz
          have hst : (z.charge (instructionCycles ins) 0).state = z.state := by cases z; rfl
          simp only [hz, hc, hst, ↓reduceIte, bind_assoc, pure_bind]
          apply bind_congr; intro z'
          cases z; cases z'; simp only [Execution.charge, Nat.add_assoc]
        · have hc : (z.charge (instructionCycles ins) 0).exit ≠ .unfinished := by cases z; exact hz
          simp only [hz, hc, ↓reduceIte, pure_bind]
    conv_lhs => rw [execute]
    conv_rhs => arg 1; rw [execute]
    cases hf : fetch img s with
    | none => simp
    | some ins =>
      have hord : ∀ (i : Instruction), i ≠ .base .ECALL →
          (match ordinaryStep s i with
           | none => (pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 } : OracleComp World Execution)
           | some next => do
               let r ← execute img (a + b) next false
               pure (r.charge (instructionCycles i) 0)) =
          (do
            let z ← match ordinaryStep s i with
              | none => pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
              | some next => do
                  let r ← execute img a next false
                  pure (r.charge (instructionCycles i) 0)
            if z.exit = .unfinished then
              let z' ← execute img b z.state false
              pure (z'.charge z.cycles z.oracleCalls)
            else pure z) := fun i _ => hstep_ord i
      cases ins with
      | base op =>
        by_cases hec : op = .ECALL
        · subst hec
          dsimp only
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          by_cases hx5 : s.getReg .x5 = 0
          · simp only [hx5, ↓reduceIte]
            cases hoi : oracleInput s with
            | none => simp
            | some inp =>
              simp only [bind_assoc, pure_bind]
              apply bind_congr; intro ans
              rw [ih (writeOracleAnswer s (s.getReg .x12) inp ans)]
              simp only [bind_assoc, pure_bind]
              apply bind_congr; intro z
              by_cases hz : z.exit = .unfinished
              · have hc : (z.charge (oracleCycles inp) 1).exit = .unfinished := by cases z; exact hz
                have hst : (z.charge (oracleCycles inp) 1).state = z.state := by cases z; rfl
                simp only [hz, hc, hst, ↓reduceIte, bind_assoc, pure_bind]
                apply bind_congr; intro z'
                cases z; cases z'; simp only [Execution.charge, Nat.add_assoc]
              · have hc : (z.charge (oracleCycles inp) 1).exit ≠ .unfinished := by cases z; exact hz
                simp only [hz, hc, ↓reduceIte, pure_bind]
          · simp only [hx5, ↓reduceIte]
            by_cases hx51 : s.getReg .x5 = 1
            · simp only [hx51, ↓reduceIte, pure_bind]
              by_cases h10 : s.getReg .x10 = 0
              · rw [if_pos h10]; simp
              · rw [if_neg h10]; simp
            · rw [if_neg hx51]; simp
        · cases op <;> (try exact (hec rfl).elim) <;> (
            dsimp only
            cases ho : ordinaryStep s _
            · simp
            · simp only [bind_assoc, pure_bind]; rw [ih _]; simp only [bind_assoc, pure_bind]
              apply bind_congr; intro z; cases z with | mk ex st cy ca =>
              by_cases hz : ex = .unfinished <;> simp [hz, Execution.charge, bind_assoc, Nat.add_assoc])
      | word op rd rs1 rs2 =>
        dsimp only; cases ho : ordinaryStep s (.word op rd rs1 rs2)
        · simp
        · simp only [bind_assoc, pure_bind]; rw [ih _]; simp only [bind_assoc, pure_bind]
          apply bind_congr; intro z; cases z with | mk ex st cy ca =>
          by_cases hz : ex = .unfinished <;> simp [hz, Execution.charge, bind_assoc, Nat.add_assoc]
      | sraiw rd rs shift =>
        dsimp only; cases ho : ordinaryStep s (.sraiw rd rs shift)
        · simp
        · simp only [bind_assoc, pure_bind]; rw [ih _]; simp only [bind_assoc, pure_bind]
          apply bind_congr; intro z; cases z with | mk ex st cy ca =>
          by_cases hz : ex = .unfinished <;> simp [hz, Execution.charge, bind_assoc, Nat.add_assoc]

/-- Composes a deterministic unfinished `checkEvaluation` prefix with any continuation fuel `b`. -/
private theorem eval_record_add (oracle : Oracle) (s t : MachineState) (a b cyc calls : Nat)
    (rows : List PublicRow)
    (h : checkEvaluation oracle (recordRows (execute cimg a s false)) =
      ((⟨.unfinished, t, cyc, calls⟩, rows), calls)) :
    let rest := checkEvaluation oracle (recordRows (execute cimg b t false))
    checkEvaluation oracle (recordRows (execute cimg (a + b) s false)) =
      ((rest.1.1.charge cyc calls, rows ++ rest.1.2), calls + rest.2) := by
  rw [execute_add cimg a b s, record_rows_bind, check_evaluation_bind, h]
  simp only [↓reduceIte, record_rows_bind, check_evaluation_bind, record_rows_pure,
    check_evaluation_pure, List.append_nil, Nat.add_zero]

/-- Composes a deterministic failing/halting `checkEvaluation` prefix with any extra fuel `b`. -/
private theorem eval_record_add_done (oracle : Oracle) (s : MachineState) (a b : Nat)
    (ex : Execution) (rows : List PublicRow) (m : Nat)
    (hne : ex.exit ≠ .unfinished)
    (h : checkEvaluation oracle (recordRows (execute cimg a s false)) = ((ex, rows), m)) :
    checkEvaluation oracle (recordRows (execute cimg (a + b) s false)) = ((ex, rows), m) := by
  rw [execute_add cimg a b s, record_rows_bind, check_evaluation_bind, h]
  simp only [hne, ↓reduceIte, pure_bind, record_rows_pure, check_evaluation_pure, List.append_nil, Nat.add_zero]

/-- Evaluates a single `execute` prefix yielding `pure ⟨.unfinished, t, cyc, 0⟩` into a `∀ f` bind. -/
private theorem execute_add_pure (s t : MachineState) (a cyc : Nat)
    (h : execute cimg a s false = pure ⟨.unfinished, t, cyc, 0⟩) (f : Nat) :
    execute cimg (a + f) s false =
      (do let z ← execute cimg f t false; pure (z.charge cyc 0)) := by
  rw [execute_add cimg a f s, h]
  simp only [pure_bind, ↓reduceIte]

/-- Upgrades `copy_hwords_run` to quantify `∀ f : Nat` over the same output state `t`. -/
private theorem copy_hwords_run_all (s : MachineState) (rs1 rs2 : Reg)
    (srcBase dstBase srcOff dstOff m pcBase : Nat)
    (hrs1 : rs1 ≠ .x31) (hrs2 : rs2 ≠ .x31)
    (hsrc_reg : s.getReg rs1 = BitVec.ofNat 64 srcBase)
    (hdst_reg : s.getReg rs2 = BitVec.ofNat 64 dstBase)
    (hpc : s.pc = wordPC pcBase)
    (hsrc_al : srcBase % 2 = 0) (hdst_al : dstBase % 2 = 0)
    (hso_al : srcOff % 2 = 0) (hdo_al : dstOff % 2 = 0)
    (hso_lt : srcOff + 2 * m < 2048) (hdo_lt : dstOff + 2 * m < 2048)
    (hsrc_fit : srcBase + srcOff + 2 * m ≤ MEM_CAP)
    (hdst_fit : dstBase + dstOff + 2 * m ≤ MEM_CAP)
    (hdisj : srcBase + srcOff + 2 * m ≤ dstBase + dstOff ∨
             dstBase + dstOff + 2 * m ≤ srcBase + srcOff)
    (hfetch : ∀ j < 2 * m, ∀ u : MachineState, u.pc = wordPC (pcBase + j) →
      fetch cimg u = some (.base ((hwordCopySeq rs1 rs2 srcOff dstOff m).getD j .EBREAK))) :
    ∃ t : MachineState,
      t.pc = wordPC (pcBase + 2 * m) ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ j < 2 * m, t.getByte (BitVec.ofNat 64 (dstBase + dstOff + j)) =
        s.getByte (BitVec.ofNat 64 (srcBase + srcOff + j))) ∧
      (∀ b < 2 ^ 64, (b < dstBase + dstOff ∨ dstBase + dstOff + 2 * m ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat, execute cimg (2 * m + f) s false =
        (do let z ← execute cimg f t false; pure (z.charge (2 * m) 0))) := by
  obtain ⟨t, ht_pc, ht_reg, ht_in, ht_out, ht_run⟩ :=
    copy_hwords_run s rs1 rs2 srcBase dstBase srcOff dstOff m pcBase 0
      hrs1 hrs2 hsrc_reg hdst_reg hpc hsrc_al hdst_al hso_al hdo_al hso_lt hdo_lt
      hsrc_fit hdst_fit hdisj hfetch
  have hpure : execute cimg (2 * m) s false = pure ⟨.unfinished, t, 2 * m, 0⟩ := by
    rw [show 2 * m = 2 * m + 0 by omega, ht_run]
    unfold execute
    simp only [pure_bind, Execution.charge, Nat.add_zero]
  exact ⟨t, ht_pc, ht_reg, ht_in, ht_out, execute_add_pure s t (2 * m) (2 * m) hpure⟩

/-- Upgrades `copy_dwords_run` to quantify `∀ f : Nat` over the same output state `t`. -/
private theorem copy_dwords_run_all (s : MachineState) (rs1 rs2 : Reg)
    (srcBase dstBase srcOff dstOff m pcBase : Nat)
    (hrs1 : rs1 ≠ .x31) (hrs2 : rs2 ≠ .x31)
    (hsrc_reg : s.getReg rs1 = BitVec.ofNat 64 srcBase)
    (hdst_reg : s.getReg rs2 = BitVec.ofNat 64 dstBase)
    (hpc : s.pc = wordPC pcBase)
    (hsrc_al : srcBase % 8 = 0) (hdst_al : dstBase % 8 = 0)
    (hso_al : srcOff % 8 = 0) (hdo_al : dstOff % 8 = 0)
    (hso_lt : srcOff + 8 * m < 2048) (hdo_lt : dstOff + 8 * m < 2048)
    (hsrc_fit : srcBase + srcOff + 8 * m ≤ MEM_CAP)
    (hdst_fit : dstBase + dstOff + 8 * m ≤ MEM_CAP)
    (hdisj : srcBase + srcOff + 8 * m ≤ dstBase + dstOff ∨
             dstBase + dstOff + 8 * m ≤ srcBase + srcOff)
    (hfetch : ∀ j < 2 * m, ∀ u : MachineState, u.pc = wordPC (pcBase + j) →
      fetch cimg u = some (.base ((dwordCopySeq rs1 rs2 srcOff dstOff m).getD j .EBREAK))) :
    ∃ t : MachineState,
      t.pc = wordPC (pcBase + 2 * m) ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ j < 8 * m, t.getByte (BitVec.ofNat 64 (dstBase + dstOff + j)) =
        s.getByte (BitVec.ofNat 64 (srcBase + srcOff + j))) ∧
      (∀ b < 2 ^ 64, (b < dstBase + dstOff ∨ dstBase + dstOff + 8 * m ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat, execute cimg (2 * m + f) s false =
        (do let z ← execute cimg f t false; pure (z.charge (2 * m) 0))) := by
  obtain ⟨t, ht_pc, ht_reg, ht_in, ht_out, ht_run⟩ :=
    copy_dwords_run s rs1 rs2 srcBase dstBase srcOff dstOff m pcBase 0
      hrs1 hrs2 hsrc_reg hdst_reg hpc hsrc_al hdst_al hso_al hdo_al hso_lt hdo_lt
      hsrc_fit hdst_fit hdisj hfetch
  have hpure : execute cimg (2 * m) s false = pure ⟨.unfinished, t, 2 * m, 0⟩ := by
    rw [show 2 * m = 2 * m + 0 by omega, ht_run]
    unfold execute
    simp only [pure_bind, Execution.charge, Nat.add_zero]
  exact ⟨t, ht_pc, ht_reg, ht_in, ht_out, execute_add_pure s t (2 * m) (2 * m) hpure⟩

private theorem getMem_eq_of_bytes8 (u w : MachineState) (a1 a2 : Nat)
    (h1 : a1 % 8 = 0) (h2 : a2 % 8 = 0) (hf1 : a1 + 8 ≤ MEM_CAP) (hf2 : a2 + 8 ≤ MEM_CAP)
    (hbs : ∀ j < 8, u.getByte (BitVec.ofNat 64 (a1 + j)) = w.getByte (BitVec.ofNat 64 (a2 + j))) :
    u.getMem (BitVec.ofNat 64 a1) = w.getMem (BitVec.ofNat 64 a2) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have h := congrArg (fun x : Byte => x.getLsbD (bit % 8)) (hbs (bit / 8) (by omega))
  simp only [MachineState.getByte,
    alignToDword_ofNat_lt (a1 + bit / 8) (by omega),
    alignToDword_ofNat_lt (a2 + bit / 8) (by omega),
    CheckRec.byteOffset_ofNat_lt (a1 + bit / 8) (by omega),
    CheckRec.byteOffset_ofNat_lt (a2 + bit / 8) (by omega),
    show a1 + bit / 8 - (a1 + bit / 8) % 8 = a1 by omega,
    show a2 + bit / 8 - (a2 + bit / 8) % 8 = a2 by omega,
    show (a1 + bit / 8) % 8 = bit / 8 by omega,
    show (a2 + bit / 8) % 8 = bit / 8 by omega] at h
  rw [getByte_extract_bit _ (bit / 8) (bit % 8) (by omega) (by omega),
      getByte_extract_bit _ (bit / 8) (bit % 8) (by omega) (by omega)] at h
  simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using h

private theorem readBuffer_eq_of_bytes (u w : MachineState) (a1 a2 len : Nat)
    (hbs : ∀ j < len, u.getByte (BitVec.ofNat 64 (a1 + j)) = w.getByte (BitVec.ofNat 64 (a2 + j))) :
    readBuffer u a1 len = readBuffer w a2 len := by
  apply BitVec.eq_of_toNat_eq
  rw [readBuffer_toNat, readBuffer_toNat]
  exact Finset.sum_congr rfl fun j hj => by rw [hbs j (Finset.mem_range.mp hj)]

private theorem readBuf32_eq_of_dwords (u w : MachineState) (a1 a2 : Nat)
    (h1 : a1 % 8 = 0) (h2 : a2 % 8 = 0) (hf1 : a1 + 32 ≤ MEM_CAP) (hf2 : a2 + 32 ≤ MEM_CAP)
    (hdw : ∀ kw < 4, u.getMem (BitVec.ofNat 64 (a1 + 8 * kw)) = w.getMem (BitVec.ofNat 64 (a2 + 8 * kw))) :
    readBuf32 u a1 = readBuf32 w a2 := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  apply readBuffer_eq_of_bytes
  intro j hj
  have heq := hdw (j / 8) (by omega)
  unfold MachineState.getByte
  rw [alignToDword_ofNat_lt (a1 + j) (by omega),
      alignToDword_ofNat_lt (a2 + j) (by omega),
      CheckRec.byteOffset_ofNat_lt (a1 + j) (by omega),
      CheckRec.byteOffset_ofNat_lt (a2 + j) (by omega),
      show a1 + j - (a1 + j) % 8 = a1 + 8 * (j / 8) by omega,
      show a2 + j - (a2 + j) % 8 = a2 + 8 * (j / 8) by omega,
      show (a1 + j) % 8 = (a2 + j) % 8 by omega, heq]

private theorem nat_testBit_add_mul_pow (a b k i : Nat) (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  have hp : 0 < 2 ^ k := by positivity
  by_cases hi : i < k
  · rw [if_pos hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos_i : 0 < 2 ^ i := by positivity
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      rw [hsplit, show b * (2 ^ i * 2 ^ (k - i)) = b * 2 ^ (k - i) * 2 ^ i by ring,
          Nat.add_mul_div_right _ _ hpos_i]
    have h2dvd : 2 ∣ 2 ^ (k - i) := by
      rw [show k - i = 1 + (k - i - 1) by omega, Nat.pow_add]; exact ⟨2 ^ (k - i - 1), by ring⟩
    rcases h2dvd with ⟨q, hq⟩
    rw [hdiv, hq, show b * (2 * q) = b * q * 2 by ring, Nat.add_mul_mod_self_right]
  · rw [if_neg hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [show 2 ^ i = 2 ^ k * 2 ^ (i - k) by rw [← Nat.pow_add]; congr 1; omega,
        ← Nat.div_div_eq_div_mul, hdiv]

private theorem sum_range_bytes_lt (f : Nat → Byte) (n : Nat) :
    (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (8 * i)) < 2 ^ (8 * n) := by
  have aux : ∀ m, (∑ i ∈ Finset.range m, 255 * 2 ^ (8 * i)) < 2 ^ (8 * m) := by
    intro m; induction m with
    | zero => decide
    | succ m ihm =>
      rw [Finset.sum_range_succ, show 8 * (m + 1) = 8 * m + 8 by omega, Nat.pow_add]; omega
  calc _ ≤ ∑ i ∈ Finset.range n, 255 * 2 ^ (8 * i) :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by have := (f i).isLt; omega)
    _ < 2 ^ (8 * n) := aux n

private theorem sum_range_bytes_testBit (f : Nat → Byte) (n idx b : Nat) (hb : b < 8) :
    (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (8 * i)).testBit (8 * idx + b) =
      if idx < n then (f idx).getLsbD b else false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, nat_testBit_add_mul_pow _ (f n).toNat (8 * n) (8 * idx + b) (sum_range_bytes_lt f n)]
    by_cases hlt : idx < n
    · rw [if_pos (by omega), if_pos (by omega), ih, if_pos hlt]
    · by_cases heq : idx = n
      · subst heq
        rw [if_neg (by omega), if_pos (by omega), show 8 * idx + b - 8 * idx = b by omega]
        rfl
      · rw [if_neg (by omega), if_neg (by omega)]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (f n).isLt
          (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem dwords_eq_of_readBuf32 (u w : MachineState) (a1 a2 : Nat)
    (h1 : a1 % 8 = 0) (h2 : a2 % 8 = 0) (hf1 : a1 + 32 ≤ MEM_CAP) (hf2 : a2 + 32 ≤ MEM_CAP)
    (heq : readBuf32 u a1 = readBuf32 w a2) (kw : Nat) (hkw : kw < 4) :
    u.getMem (BitVec.ofNat 64 (a1 + 8 * kw)) = w.getMem (BitVec.ofNat 64 (a2 + 8 * kw)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  apply getMem_eq_of_bytes8 u w (a1 + 8 * kw) (a2 + 8 * kw) (by omega) (by omega) (by omega) (by omega)
  intro j hj
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hg := congrArg (fun x : BitVec 256 => x.getLsbD (8 * (8 * kw + j) + b)) heq
  have hrb : ∀ (st : MachineState) (a : Nat),
      (readBuf32 st a).getLsbD (8 * (8 * kw + j) + b) =
      (st.getByte (BitVec.ofNat 64 (a + 8 * kw + j))).getLsbD b := fun st a => by
    have hlo : (readBuf32 st a).getLsbD (8 * (8 * kw + j) + b) =
        (readBuffer st a 32).toNat.testBit (8 * (8 * kw + j) + b) := rfl
    rw [hlo, readBuffer_toNat, sum_range_bytes_testBit (fun i => st.getByte (BitVec.ofNat 64 (a + i))) 32 (8 * kw + j) b hb,
        if_pos (by omega), show a + (8 * kw + j) = a + 8 * kw + j by omega]
  rw [hrb u a1, hrb w a2] at hg
  exact hg

private theorem sum_range_bytes_extract (x n : Nat) :
    (∑ j ∈ Finset.range n, (x / 2 ^ (8 * j)) % 2 ^ 8 * 2 ^ (8 * j)) = x % 2 ^ (8 * n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add,
        Nat.mod_mul]; ring

private theorem sh_zero_hi16_effect (s : MachineState) (base : Nat)
    (hba : base % 8 = 0) (hbf : base + 32 ≤ MEM_CAP) :
    readBuf32 (s.setHalfword (BitVec.ofNat 64 (base + 30)) 0) base = wideStore (readBuf32 s base) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have hbyte : ∀ j < 32,
      (s.setHalfword (BitVec.ofNat 64 (base + 30)) 0).getByte (BitVec.ofNat 64 (base + j)) =
      if j < 30 then s.getByte (BitVec.ofNat 64 (base + j)) else 0 := fun j hj => by
    rw [getByte_setHalfword_lt s (base + 30) 0 (base + j) (by omega) (by omega) (by omega)]
    by_cases h30 : j = 30
    · subst h30; rw [if_pos rfl, if_neg (by omega)]; rfl
    · by_cases h31 : j = 31
      · subst h31; rw [if_neg (by omega), if_pos rfl, if_neg (by omega)]; rfl
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  unfold readBuf32 wideStore swapW23 drop240
  have hlhs : (readBuffer (s.setHalfword (BitVec.ofNat 64 (base + 30)) 0) base 32).getLsbD bit =
      (readBuffer (s.setHalfword (BitVec.ofNat 64 (base + 30)) 0) base 32).toNat.testBit bit := rfl
  rw [hlhs, readBuffer_toNat]
  have hsum : (∑ j ∈ Finset.range 32,
      ((s.setHalfword (BitVec.ofNat 64 (base + 30)) 0).getByte (BitVec.ofNat 64 (base + j))).toNat * 2 ^ (8 * j)) =
      (readBuffer s base 32).toNat % 2 ^ 240 := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [hbyte j (Finset.mem_range.mp hj)]),
        readBuffer_toNat, show (32 : Nat) = 30 + 2 by decide, Finset.sum_range_add, Finset.sum_range_add]
    have hlo : (∑ j ∈ Finset.range 30, (s.getByte (BitVec.ofNat 64 (base + j))).toNat * 2 ^ (8 * j)) < 2 ^ 240 :=
      sum_range_bytes_lt (fun j => s.getByte (BitVec.ofNat 64 (base + j))) 30
    have hkeep : ∀ j ∈ Finset.range 30,
        (if j < 30 then s.getByte (BitVec.ofNat 64 (base + j)) else 0).toNat * 2 ^ (8 * j) =
        (s.getByte (BitVec.ofNat 64 (base + j))).toNat * 2 ^ (8 * j) := fun j hj => by
      rw [if_pos (Finset.mem_range.mp hj)]
    have hrest : (∑ j ∈ Finset.range 2,
        (s.getByte (BitVec.ofNat 64 (base + (30 + j)))).toNat * 2 ^ (8 * (30 + j))) =
        2 ^ 240 * ((s.getByte (BitVec.ofNat 64 (base + 30))).toNat +
          256 * (s.getByte (BitVec.ofNat 64 (base + 31))).toNat) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have p30 : 2 ^ (8 * (30 + 0)) = 2 ^ 240 := rfl
      have p31 : 2 ^ (8 * (30 + 1)) = 2 ^ 240 * 256 := by
        rw [show 8 * (30 + 1) = 240 + 8 by decide, Nat.pow_add]
      rw [p30, p31]; ring
    have h30 : (if (30 : Nat) < 30 then s.getByte (BitVec.ofNat 64 (base + 30)) else 0).toNat * 2 ^ (8 * 30) = 0 := by simp
    have h31 : (if (31 : Nat) < 30 then s.getByte (BitVec.ofNat 64 (base + 31)) else 0).toNat * 2 ^ (8 * 31) = 0 := by simp
    have hz : (∑ j ∈ Finset.range 2,
        (if 30 + j < 30 then s.getByte (BitVec.ofNat 64 (base + (30 + j))) else 0).toNat * 2 ^ (8 * (30 + j))) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
    rw [Finset.sum_congr rfl hkeep, hz, hrest, Nat.add_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  rw [hsum, Nat.testBit_mod_two_pow, BitVec.getLsbD_append]
  by_cases hb240 : bit < 240
  · simp [hb240, swapW23, BitVec.getLsbD_extractLsb']; rfl
  · simp [hb240]
private theorem readBuf32_eq_wideStore_of_bytes (t s : MachineState) (dst src : Nat)
    (hlo : ∀ j < 30, t.getByte (BitVec.ofNat 64 (dst + j)) = s.getByte (BitVec.ofNat 64 (src + j)))
    (h30 : t.getByte (BitVec.ofNat 64 (dst + 30)) = 0)
    (h31 : t.getByte (BitVec.ofNat 64 (dst + 31)) = 0) :
    readBuf32 t dst = wideStore (readBuf32 s src) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  unfold readBuf32 wideStore swapW23 drop240
  have hlhs : (readBuffer t dst 32).getLsbD bit = (readBuffer t dst 32).toNat.testBit bit := rfl
  rw [hlhs, readBuffer_toNat]
  have hsum : (∑ j ∈ Finset.range 32, (t.getByte (BitVec.ofNat 64 (dst + j))).toNat * 2 ^ (8 * j)) =
      (readBuffer s src 32).toNat % 2 ^ 240 := by
    rw [readBuffer_toNat, show (32 : Nat) = 30 + 2 by decide, Finset.sum_range_add, Finset.sum_range_add]
    have hlt30 : (∑ j ∈ Finset.range 30, (s.getByte (BitVec.ofNat 64 (src + j))).toNat * 2 ^ (8 * j)) < 2 ^ 240 :=
      sum_range_bytes_lt (fun j => s.getByte (BitVec.ofNat 64 (src + j))) 30
    have hkeep : (∑ j ∈ Finset.range 30, (t.getByte (BitVec.ofNat 64 (dst + j))).toNat * 2 ^ (8 * j)) =
        ∑ j ∈ Finset.range 30, (s.getByte (BitVec.ofNat 64 (src + j))).toNat * 2 ^ (8 * j) :=
      Finset.sum_congr rfl fun j hj => by rw [hlo j (Finset.mem_range.mp hj)]
    have hz : (∑ j ∈ Finset.range 2, (t.getByte (BitVec.ofNat 64 (dst + (30 + j)))).toNat * 2 ^ (8 * (30 + j))) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, h30, h31]; simp
    have hrest : (∑ j ∈ Finset.range 2, (s.getByte (BitVec.ofNat 64 (src + (30 + j)))).toNat * 2 ^ (8 * (30 + j))) =
        2 ^ 240 * ((s.getByte (BitVec.ofNat 64 (src + 30))).toNat +
          256 * (s.getByte (BitVec.ofNat 64 (src + 31))).toNat) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have p30 : 2 ^ (8 * (30 + 0)) = 2 ^ 240 := rfl
      have p31 : 2 ^ (8 * (30 + 1)) = 2 ^ 240 * 256 := by
        rw [show 8 * (30 + 1) = 240 + 8 by decide, Nat.pow_add]
      rw [p30, p31]; ring
    rw [hkeep, hz, hrest, Nat.add_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt30]
  rw [hsum, Nat.testBit_mod_two_pow, BitVec.getLsbD_append]
  by_cases hb240 : bit < 240
  · simp [hb240, swapW23, BitVec.getLsbD_extractLsb']; rfl
  · simp [hb240]

private theorem u_of_zero_hi16 (node : Nat) (l r : State)
    (hodd : node % 2 = 1 → (l.extractLsb' 240 16 : BitVec 16) = 0)
    (heven : node % 2 = 0 → (r.extractLsb' 240 16 : BitVec 16) = 0) :
    U (pathPair node l r) := by
  unfold U tag swapW23 rightHalf pathPair
  by_cases he : node % 2 = 0
  · rw [if_pos he, BitVec.extractLsb'_append_eq_left]; exact heven he
  · rw [if_neg he, BitVec.extractLsb'_append_eq_left]; exact hodd (by omega)

private theorem wideStore_hi16_zero (v : State) :
    (wideStore v).extractLsb' 240 16 = 0 := by
  unfold wideStore swapW23; exact BitVec.extractLsb'_append_eq_left

private theorem hi16_zero_of_canonical {v : State} (hc : Canonical v) :
    v.extractLsb' 240 16 = 0 := by
  rw [← hc]; unfold swapW23
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, BitVec.getLsbD_append]
  have hge : ¬ 240 + i < 238 := by omega
  simp [hge]

private theorem low238_hi16_zero (v : State) :
    (BitVec.ofNat 256 (low 238 v)).extractLsb' 240 16 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  unfold low swapW23
  have hlt : v.toNat % 2 ^ 238 < 2 ^ 240 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by decide))
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by decide))),
      Nat.div_eq_of_lt hlt]
  rfl

private theorem readBuf64_eq_pathPair (s : MachineState) (node : Nat) (child sib : State)
    (hch : readBuf32 s (PAIR_BUF + (if node % 2 = 1 then 32 else 0)) = child)
    (hsb : readBuf32 s (PAIR_BUF + (if node % 2 = 1 then 0 else 32)) = sib) :
    readBuf64 s PAIR_BUF = pathPair node child sib := by
  rw [readBuffer_split64 s PAIR_BUF]
  unfold pathPair
  by_cases he : node % 2 = 0
  · rw [if_pos he]
    have h0 : node % 2 ≠ 1 := by omega
    rw [if_neg h0] at hch hsb
    rw [show PAIR_BUF + 0 = PAIR_BUF by omega] at hch
    rw [hch, hsb]
  · rw [if_neg he]
    have h1 : node % 2 = 1 := by omega
    rw [if_pos h1] at hch hsb
    rw [show PAIR_BUF + 0 = PAIR_BUF by omega] at hsb
    rw [hch, hsb]

private theorem out_pair_dword_disj (b off : Nat) (hb : b < 2 ^ 64)
    (hbd : b < OUT_BUF ∨ PAIR_BUF + 64 ≤ b)
    (hoff : off = OUT_BUF ∨ off = OUT_BUF + 8 ∨ off = OUT_BUF + 16 ∨ off = OUT_BUF + 24 ∨
            off = PAIR_BUF ∨ off = PAIR_BUF + 8 ∨ off = PAIR_BUF + 16 ∨ off = PAIR_BUF + 24 ∨
            off = PAIR_BUF + 32 ∨ off = PAIR_BUF + 40 ∨ off = PAIR_BUF + 48 ∨ off = PAIR_BUF + 56) :
    alignToDword (BitVec.ofNat 64 b) ≠ BitVec.ofNat 64 off := by
  intro heq
  have hout : OUT_BUF = 0x3000 := rfl
  have hpair : PAIR_BUF = 0x3100 := rfl
  rw [alignToDword_ofNat_lt b hb] at heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : b - b % 8 < 2 ^ 64)] at ht
  rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (try rw [hout] at ht hbd) <;> (try rw [hpair] at ht hbd) <;> omega

/-! ### Section 2: `leaf_a_run` (`ch[500..566]`, `67` steps, `81` cycles, `2` perm calls) -/

set_option maxHeartbeats 2000000 in
theorem leaf_a_run (oracle : Oracle) (s : MachineState) (idx : Nat) (pos : Index) (val : Entry) (fuel : Nat)
    (hidx : idx < LENGTH) (ha : isAHead pos = true)
    (hpc : s.pc = wordPC 500)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 SALT_BUF)
    (hx5 : s.getReg .x5 = 0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 pos.val)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 40))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 REC_BUF)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hval : readEntry s (VALUES_BASE + 256 * idx) = val)
    (hfirst_eq : readBuffer s (VALUES_BASE + 256 * idx + 56) 200 =
      (pinnedFirstRow oracle.permutation pos (entryWords val)).1)
    (hsecond_eq : ∀ u : MachineState,
      readBuffer u (SCRATCH_A + 144) 16 =
        (pinnedFirstRow oracle.permutation pos (entryWords val)).2.extractLsb' 1152 128 →
      readBuffer u (SCRATCH_A + 160) 8 = pinnedPositionTag pos →
      readBuffer u (SCRATCH_A + 168) 32 =
        (pinnedFirstRow oracle.permutation pos (entryWords val)).2.extractLsb' 1344 256 →
      readBuffer u (SCRATCH_A + 200) 128 = val.extractLsb' 0 1024 →
      readBuffer u (SCRATCH_A + 328) 16 = readBuffer s REC_BUF 16 →
      readBuffer u (SCRATCH_A + 144) 200 =
        (pinnedSecondRow oracle.permutation pos (readNonce2 s REC_BUF)
          (pinnedFirstRow oracle.permutation pos (entryWords val)).2 (entryWords val)).1) :
    let nonce := readNonce2 s REC_BUF
    let r1 := pinnedFirstRow oracle.permutation pos (entryWords val)
    let r2 := pinnedSecondRow oracle.permutation pos nonce r1.2 (entryWords val)
    ∃ t : MachineState,
      t.pc = wordPC 367 ∧
      t.getReg .x11 = BitVec.ofNat 64 200 ∧
      t.getReg .x13 = 1 ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16) ∧
      readBuf32 t OUT_BUF = outputDigest r2.2 ∧
      (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x21 → r ≠ .x28 → r ≠ .x31 →
        t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < SCRATCH_A ∨ SCRATCH_A + 344 ≤ b) →
        (b < SALT_BUF ∨ OUT_BUF + 200 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (67 + fuel) s false)) =
         ((rest.1.1.charge 81 2,
           PublicRow.permutation r1.1 r1.2 :: PublicRow.permutation r2.1 r2.2 :: rest.1.2),
          2 + rest.2)) := by
  intro nonce r1 r2
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hlen : LENGTH = 2 ^ 24 := rfl
  have hpos_lt : pos.val < 2 ^ 24 := pos.isLt
  -- 0..4: x28 = x3 + 256*pos; x10 = x19 + 96 (= VB + 256*idx + 56); x11 = 200; x13 = 1
  let a1 := execInstrBr s (.SLLI .x28 .x6 (BitVec.ofNat 6 8))
  let a2 := execInstrBr a1 (.ADD .x28 .x3 .x28)
  let a3 := execInstrBr a2 (.ADDI .x10 .x19 (BitVec.ofNat 12 96))
  let a4 := execInstrBr a3 (.ADDI .x11 .x0 (BitVec.ofNat 12 200))
  let a5 := execInstrBr a4 (.ADDI .x13 .x0 (BitVec.ofNat 12 1))
  have pa1 : a1.pc = wordPC 501 := pc_slli s _ _ _ 500 hpc
  have pa2 : a2.pc = wordPC 502 := pc_add_reg a1 _ _ _ 501 pa1
  have pa3 : a3.pc = wordPC 503 := pc_addi a2 _ _ _ 502 pa2
  have pa4 : a4.pc = wordPC 504 := pc_addi a3 _ _ _ 503 pa3
  have pa5 : a5.pc = wordPC 505 := pc_addi a4 _ _ _ 504 pa4
  have h28_2 : a2.getReg .x28 = BitVec.ofNat 64 (TAG_OFF_BASE + 256 * pos.val) := by
    have h28_1 : a1.getReg .x28 = BitVec.ofNat 64 (256 * pos.val) := by
      rw [reg_slli_eq s .x28 .x6 _ (by decide), hx6, show (BitVec.ofNat 6 8).toNat = 8 from rfl,
          bv_shl_ofNat pos.val 8 (by omega)]
      congr 1; ring
    have h3_1 : a1.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE :=
      (reg_slli_ne s .x28 .x6 _ .x3 (by decide)).trans hx3
    rw [reg_add_eq a1 .x28 .x3 .x28 (by decide), h3_1, h28_1]
    exact bv_add_ofNat TAG_OFF_BASE (256 * pos.val) (by unfold TAG_OFF_BASE; omega)
  have h10_3 : a3.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) := by
    have h19_2 : a2.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 40) :=
      (reg_add_ne a1 .x28 .x3 .x28 .x19 (by decide)).trans ((reg_slli_ne s .x28 .x6 _ .x19 (by decide)).trans hx19)
    rw [reg_addi_eq a2 .x10 .x19 _ (by decide), h19_2, se12_ofNat_lt 96 (by omega),
        bv_add_ofNat (VALUES_BASE + 256 * idx - 40) 96 (by unfold VALUES_BASE; omega)]
    congr 1; unfold VALUES_BASE; omega
  have ha5_reg : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x13 → r ≠ .x28 → a5.getReg r = s.getReg r :=
    fun r h10 h11 h13 h28 =>
      (reg_addi_ne a4 .x13 .x0 _ r h13).trans
        ((reg_addi_ne a3 .x11 .x0 _ r h11).trans
          ((reg_addi_ne a2 .x10 .x19 _ r h10).trans
            ((reg_add_ne a1 .x28 .x3 .x28 r h28).trans (reg_slli_ne s .x28 .x6 _ r h28))))
  have ha5_10 : a5.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) :=
    (reg_addi_ne a4 .x13 .x0 _ .x10 (by decide)).trans ((reg_addi_ne a3 .x11 .x0 _ .x10 (by decide)).trans h10_3)
  have ha5_11 : a5.getReg .x11 = BitVec.ofNat 64 200 := by
    rw [reg_addi_ne a4 .x13 .x0 _ .x11 (by decide), reg_addi_eq a3 .x11 .x0 _ (by decide),
        getReg_x0, se12_ofNat_lt 200 (by omega)]; rfl
  have ha5_13 : a5.getReg .x13 = 1 := by
    rw [reg_addi_eq a4 .x13 .x0 _ (by decide), getReg_x0, se12_ofNat_lt 1 (by omega)]; rfl
  have ha5_28 : a5.getReg .x28 = BitVec.ofNat 64 (TAG_OFF_BASE + 256 * pos.val) :=
    (reg_addi_ne a4 .x13 .x0 _ .x28 (by decide)).trans
      ((reg_addi_ne a3 .x11 .x0 _ .x28 (by decide)).trans
        ((reg_addi_ne a2 .x10 .x19 _ .x28 (by decide)).trans h28_2))
  have ha5_mem : a5.mem = s.mem :=
    (mem_addi a4 _ _ _).trans ((mem_addi a3 _ _ _).trans ((mem_addi a2 _ _ _).trans
      ((mem_add a1 _ _ _).trans (mem_slli s _ _ _))))
  have h5_21 : a5.getReg .x21 = BitVec.ofNat 64 REC_BUF :=
    (ha5_reg .x21 (by decide) (by decide) (by decide) (by decide)).trans hx21
  have h5_4 : a5.getReg .x4 = BitVec.ofNat 64 SALT_BUF :=
    (ha5_reg .x4 (by decide) (by decide) (by decide) (by decide)).trans hx4
  -- 5..20: copy 8 halfwords salt REC_BUF+0 -> SALT_BUF+0
  have hf_salt : ∀ j < 16, ∀ u : MachineState, u.pc = wordPC (505 + j) →
      fetch cimg u = some (.base ((hwordCopySeq .x21 .x4 0 0 8).getD j .EBREAK)) := fun j hj u hu => by
    have hf := fetch_leafAInstrs (5 + j) (by omega) u (by rw [hu]; congr 1; omega)
    have aux : ∀ k : Fin 16, leafAInstrs.getD (5 + k.val) .EBREAK = (hwordCopySeq .x21 .x4 0 0 8).getD k.val .EBREAK := by
      decide +kernel
    rwa [aux ⟨j, hj⟩] at hf
  obtain ⟨b, hb_pc, hb_reg, hb_salt, hb_out, hb_run⟩ :=
    copy_hwords_run_all a5 .x21 .x4 REC_BUF SALT_BUF 0 0 8 505
      (by decide) (by decide) h5_21 h5_4 pa5
      (by norm_num [REC_BUF, CheckUnpack.REC_BUF]) (by norm_num [SALT_BUF]) (by decide) (by decide)
      (by decide) (by decide) (by norm_num [REC_BUF, CheckUnpack.REC_BUF, MEM_CAP]) (by norm_num [SALT_BUF, MEM_CAP])
      (Or.inr (by norm_num [SALT_BUF, REC_BUF, CheckUnpack.REC_BUF])) hf_salt
  -- 21..22: LUI x12, 2; ADDI x12, x12, 1024 (x12 = 0x2400 = SCRATCH_A)
  let c1 := execInstrBr b (.LUI .x12 (BitVec.ofNat 20 2))
  let c2 := execInstrBr c1 (.ADDI .x12 .x12 (BitVec.ofNat 12 1024))
  have hc1_pc : c1.pc = wordPC 522 := pc_lui b _ _ 521 (by rw [hb_pc])
  have hc2_pc : c2.pc = wordPC 523 := pc_addi c1 _ _ _ 522 hc1_pc
  have hc2_12 : c2.getReg .x12 = BitVec.ofNat 64 SCRATCH_A := by
    have hc1_12 : c1.getReg .x12 = BitVec.ofNat 64 (2 * 4096) := by
      rw [reg_lui_eq b .x12 _ (by decide)]; exact lui_val 2 (by decide)
    rw [reg_addi_eq c1 .x12 .x12 _ (by decide), hc1_12, se12_ofNat_lt 1024 (by omega),
        bv_add_ofNat (2 * 4096) 1024 (by norm_num)]
  have hc2_reg_ne : ∀ r, r ≠ .x12 → r ≠ .x31 → c2.getReg r = a5.getReg r := fun r h12 h31 =>
    (reg_addi_ne c1 .x12 .x12 _ r h12).trans ((reg_lui_ne b .x12 _ r h12).trans (hb_reg r h31))
  have hc2_10 : c2.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) :=
    (hc2_reg_ne .x10 (by decide) (by decide)).trans ha5_10
  have hc2_5 : c2.getReg .x5 = 0 :=
    (hc2_reg_ne .x5 (by decide) (by decide)).trans
      ((ha5_reg .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5)
  have hc2_11 : c2.getReg .x11 = BitVec.ofNat 64 200 :=
    (hc2_reg_ne .x11 (by decide) (by decide)).trans ha5_11
  have hc2_13 : c2.getReg .x13 = 1 :=
    (hc2_reg_ne .x13 (by decide) (by decide)).trans ha5_13
  have hc2_key : readBuffer c2 (VALUES_BASE + 256 * idx + 56) 200 = r1.1 := by
    rw [← hfirst_eq]
    apply readBuffer_congr; intro j hj
    exact (hb_out _ (by unfold VALUES_BASE; omega) (Or.inr (by unfold SALT_BUF VALUES_BASE; omega))).trans
      (by simp [MachineState.getByte, MachineState.getMem, ha5_mem])
  -- 23: ECALL (first perm: VB+256*idx+56 -> SCRATCH_A)
  let w1 := writeBits c2 (BitVec.ofNat 64 SCRATCH_A) r1.2
  have pw1 : w1.pc = wordPC 524 := by dsimp only [w1]; rw [writeBits_pc, hc2_pc]; rfl
  -- 24..37: 7 negative-offset dwords x10-56..x10-8 -> SCRATCH_A+200..256
  let x10lo_step := fun (u : MachineState) (off dst : Nat) =>
    let u1 := execInstrBr u (.LD .x31 .x10 (BitVec.ofNat 12 off))
    execInstrBr u1 (.SD .x12 .x31 (BitVec.ofNat 12 dst))
  have hneg_ld_sd : ∀ (u : MachineState) (k dst p : Nat),
      0 < k → k ≤ 56 → k % 8 = 0 → dst % 8 = 0 → dst + 8 < 2048 →
      u.pc = wordPC p →
      u.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) →
      u.getReg .x12 = BitVec.ofNat 64 SCRATCH_A →
      fetch cimg u = some (.base (.LD .x31 .x10 (BitVec.ofNat 12 (4096 - k)))) →
      (∀ v, v.pc = wordPC (p + 1) →
        fetch cimg v = some (.base (.SD .x12 .x31 (BitVec.ofNat 12 dst)))) →
      let t := x10lo_step u (4096 - k) dst
      t.pc = wordPC (p + 2) ∧
      (∀ r, r ≠ .x31 → t.getReg r = u.getReg r) ∧
      (∀ j < 8, t.getByte (BitVec.ofNat 64 (SCRATCH_A + dst + j)) =
        u.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + (56 - k) + j))) ∧
      (∀ byte < 2 ^ 64, (byte < SCRATCH_A + dst ∨ SCRATCH_A + dst + 8 ≤ byte) →
        t.getByte (BitVec.ofNat 64 byte) = u.getByte (BitVec.ofNat 64 byte)) ∧
      (∀ f : Nat, execute cimg (2 + f) u false =
        (do let z ← execute cimg f t false; pure (z.charge 2 0))) := by
    intro u k dst p hk0 hk56 hk8 hda hdl upc hu10 hu12 hf0 hf1
    have hsrc : u.getReg .x10 + signExtend12 (BitVec.ofNat 12 (4096 - k)) =
        BitVec.ofNat 64 (VALUES_BASE + 256 * idx + (56 - k)) := by
      rw [hu10, bv_sub_ofNat _ k (by omega) (by unfold VALUES_BASE; omega) (by omega) hk0]
      congr 1; omega
    let u1 := execInstrBr u (.LD .x31 .x10 (BitVec.ofNat 12 (4096 - k)))
    have pu1 : u1.pc = wordPC (p + 1) := pc_ld u _ _ _ p upc
    have h12_1 : u1.getReg .x12 = BitVec.ofNat 64 SCRATCH_A := (reg_ld_ne u .x31 .x10 _ .x12 (by decide)).trans hu12
    have hdst : u1.getReg .x12 + signExtend12 (BitVec.ofNat 12 dst) = BitVec.ofNat 64 (SCRATCH_A + dst) := by
      rw [h12_1, se12_ofNat_lt dst (by omega)]
      exact bv_add_ofNat SCRATCH_A dst (by unfold SCRATCH_A; omega)
    let t := execInstrBr u1 (.SD .x12 .x31 (BitVec.ofNat 12 dst))
    have pt : t.pc = wordPC (p + 2) := pc_sd u1 _ _ _ (p + 1) pu1
    have h31_1 : u1.getReg .x31 = u.getMem (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + (56 - k))) := by
      rw [reg_ld_eq u .x31 .x10 _ (by decide), hsrc]
    have hmem_t : t.mem = (u.setMem (BitVec.ofNat 64 (SCRATCH_A + dst))
        (u.getMem (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + (56 - k))))).mem := by
      rw [mem_sd u1, hdst, h31_1]
      have hu1m : u1.mem = u.mem := mem_ld u _ _ _
      simp only [MachineState.setMem, hu1m]
    refine ⟨pt,
      fun r hr => (reg_sd u1 _ _ _ r).trans (reg_ld_ne u .x31 .x10 _ r hr),
      fun j hj => by
        have hgb : t.getByte (BitVec.ofNat 64 (SCRATCH_A + dst + j)) =
            (u.setMem (BitVec.ofNat 64 (SCRATCH_A + dst))
              (u.getMem (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + (56 - k))))).getByte
              (BitVec.ofNat 64 (SCRATCH_A + dst + j)) := by
          simp [MachineState.getByte, MachineState.getMem, hmem_t]
        rw [hgb, getByte_setMem_lt u (SCRATCH_A + dst) _ (SCRATCH_A + dst + j)
            (by unfold SCRATCH_A; omega) (by unfold SCRATCH_A; omega) (by unfold SCRATCH_A; omega),
            if_pos ⟨by omega, by omega⟩]
        apply BitVec.eq_of_getLsbD_eq; intro bit hbit
        unfold MachineState.getByte
        rw [alignToDword_ofNat_lt (VALUES_BASE + 256 * idx + (56 - k) + j) (by unfold VALUES_BASE; omega),
            CheckRec.byteOffset_ofNat_lt (VALUES_BASE + 256 * idx + (56 - k) + j) (by unfold VALUES_BASE; omega),
            show VALUES_BASE + 256 * idx + (56 - k) + j - (VALUES_BASE + 256 * idx + (56 - k) + j) % 8 =
              VALUES_BASE + 256 * idx + (56 - k) by unfold VALUES_BASE; omega,
            getByte_extract_bit _ _ _ (by unfold VALUES_BASE; omega) hbit,
            BitVec.getLsbD_extractLsb']
        simp [hbit, show (VALUES_BASE + 256 * idx + (56 - k) + j) % 8 * 8 + bit = 8 * j + bit by
          unfold VALUES_BASE; omega],
      fun byte hb hbd => by
        have hgb : t.getByte (BitVec.ofNat 64 byte) =
            (u.setMem (BitVec.ofNat 64 (SCRATCH_A + dst))
              (u.getMem (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + (56 - k))))).getByte
              (BitVec.ofNat 64 byte) := by
          simp [MachineState.getByte, MachineState.getMem, hmem_t]
        rw [hgb, getByte_setMem_lt u (SCRATCH_A + dst) _ byte
            (by unfold SCRATCH_A; omega) (by unfold SCRATCH_A; omega) hb, if_neg (by omega)],
      fun f => ?_⟩
    have hsrc_lt : VALUES_BASE + 256 * idx + (56 - k) < 2 ^ 64 := by unfold VALUES_BASE; omega
    have hdst_lt : SCRATCH_A + dst < 2 ^ 64 := by unfold SCRATCH_A; omega
    have hs0 := ord_ld u .x31 .x10 (BitVec.ofNat 12 (4096 - k))
      (by rw [hsrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrc_lt]; unfold VALUES_BASE; omega)
      (by rw [hsrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrc_lt]; unfold VALUES_BASE MEM_CAP; omega)
    have hs1 := ord_sd u1 .x12 .x31 (BitVec.ofNat 12 dst)
      (by rw [hdst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdst_lt]; unfold SCRATCH_A; omega)
      (by rw [hdst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdst_lt]; unfold SCRATCH_A MEM_CAP; omega)
    rw [show 2 + f = 1 + (1 + f) by omega,
        exec_step_one u u1 _ _ hf0 hs0,
        exec_step_one u1 t _ _ (hf1 u1 pu1) hs1]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  have hw1_10 : w1.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) :=
    (CheckRec.writeBits_getReg c2 _ r1.2 .x10).trans hc2_10
  have hw1_12 : w1.getReg .x12 = BitVec.ofNat 64 SCRATCH_A :=
    (CheckRec.writeBits_getReg c2 _ r1.2 .x12).trans hc2_12
  let m1 := x10lo_step w1 4040 200
  let m2 := x10lo_step m1 4048 208
  let m3 := x10lo_step m2 4056 216
  let m4 := x10lo_step m3 4064 224
  let m5 := x10lo_step m4 4072 232
  let m6 := x10lo_step m5 4080 240
  let m7 := x10lo_step m6 4088 248
  have hm1 := hneg_ld_sd w1 56 200 524 (by decide) (by decide) (by decide) (by decide) (by decide)
    pw1 hw1_10 hw1_12 (fetch_leafAInstrs 24 (by decide) w1 (by rw [pw1]))
    (fun v hv => fetch_leafAInstrs 25 (by decide) v (by rw [hv]))
  have hm2 := hneg_ld_sd m1 48 208 526 (by decide) (by decide) (by decide) (by decide) (by decide)
    hm1.1 ((hm1.2.1 .x10 (by decide)).trans hw1_10) ((hm1.2.1 .x12 (by decide)).trans hw1_12)
    (fetch_leafAInstrs 26 (by decide) m1 (by rw [hm1.1]))
    (fun v hv => fetch_leafAInstrs 27 (by decide) v (by rw [hv]))
  have hm3 := hneg_ld_sd m2 40 216 528 (by decide) (by decide) (by decide) (by decide) (by decide)
    hm2.1 ((hm2.2.1 .x10 (by decide)).trans ((hm1.2.1 .x10 (by decide)).trans hw1_10))
    ((hm2.2.1 .x12 (by decide)).trans ((hm1.2.1 .x12 (by decide)).trans hw1_12))
    (fetch_leafAInstrs 28 (by decide) m2 (by rw [hm2.1]))
    (fun v hv => fetch_leafAInstrs 29 (by decide) v (by rw [hv]))
  have hm4 := hneg_ld_sd m3 32 224 530 (by decide) (by decide) (by decide) (by decide) (by decide)
    hm3.1 ((hm3.2.1 .x10 (by decide)).trans ((hm2.2.1 .x10 (by decide)).trans ((hm1.2.1 .x10 (by decide)).trans hw1_10)))
    ((hm3.2.1 .x12 (by decide)).trans ((hm2.2.1 .x12 (by decide)).trans ((hm1.2.1 .x12 (by decide)).trans hw1_12)))
    (fetch_leafAInstrs 30 (by decide) m3 (by rw [hm3.1]))
    (fun v hv => fetch_leafAInstrs 31 (by decide) v (by rw [hv]))
  have hm5 := hneg_ld_sd m4 24 232 532 (by decide) (by decide) (by decide) (by decide) (by decide)
    hm4.1 ((hm4.2.1 .x10 (by decide)).trans ((hm3.2.1 .x10 (by decide)).trans ((hm2.2.1 .x10 (by decide)).trans ((hm1.2.1 .x10 (by decide)).trans hw1_10))))
    ((hm4.2.1 .x12 (by decide)).trans ((hm3.2.1 .x12 (by decide)).trans ((hm2.2.1 .x12 (by decide)).trans ((hm1.2.1 .x12 (by decide)).trans hw1_12))))
    (fetch_leafAInstrs 32 (by decide) m4 (by rw [hm4.1]))
    (fun v hv => fetch_leafAInstrs 33 (by decide) v (by rw [hv]))
  have hm6 := hneg_ld_sd m5 16 240 534 (by decide) (by decide) (by decide) (by decide) (by decide)
    hm5.1 ((hm5.2.1 .x10 (by decide)).trans ((hm4.2.1 .x10 (by decide)).trans ((hm3.2.1 .x10 (by decide)).trans ((hm2.2.1 .x10 (by decide)).trans ((hm1.2.1 .x10 (by decide)).trans hw1_10)))))
    ((hm5.2.1 .x12 (by decide)).trans ((hm4.2.1 .x12 (by decide)).trans ((hm3.2.1 .x12 (by decide)).trans ((hm2.2.1 .x12 (by decide)).trans ((hm1.2.1 .x12 (by decide)).trans hw1_12)))))
    (fetch_leafAInstrs 34 (by decide) m5 (by rw [hm5.1]))
    (fun v hv => fetch_leafAInstrs 35 (by decide) v (by rw [hv]))
  have hm7 := hneg_ld_sd m6 8 248 536 (by decide) (by decide) (by decide) (by decide) (by decide)
    hm6.1 ((hm6.2.1 .x10 (by decide)).trans ((hm5.2.1 .x10 (by decide)).trans ((hm4.2.1 .x10 (by decide)).trans ((hm3.2.1 .x10 (by decide)).trans ((hm2.2.1 .x10 (by decide)).trans ((hm1.2.1 .x10 (by decide)).trans hw1_10))))))
    ((hm6.2.1 .x12 (by decide)).trans ((hm5.2.1 .x12 (by decide)).trans ((hm4.2.1 .x12 (by decide)).trans ((hm3.2.1 .x12 (by decide)).trans ((hm2.2.1 .x12 (by decide)).trans ((hm1.2.1 .x12 (by decide)).trans hw1_12))))))
    (fetch_leafAInstrs 36 (by decide) m6 (by rw [hm6.1]))
    (fun v hv => fetch_leafAInstrs 37 (by decide) v (by rw [hv]))
  have hm7_reg : ∀ r, r ≠ .x31 → m7.getReg r = w1.getReg r := fun r hr =>
    (hm7.2.1 r hr).trans ((hm6.2.1 r hr).trans ((hm5.2.1 r hr).trans ((hm4.2.1 r hr).trans
      ((hm3.2.1 r hr).trans ((hm2.2.1 r hr).trans (hm1.2.1 r hr))))))
  have hm7_out : ∀ byte < 2 ^ 64, (byte < SCRATCH_A + 200 ∨ SCRATCH_A + 256 ≤ byte) →
      m7.getByte (BitVec.ofNat 64 byte) = w1.getByte (BitVec.ofNat 64 byte) := fun byte hb hbd =>
    (hm7.2.2.2.1 byte hb (by omega)).trans ((hm6.2.2.2.1 byte hb (by omega)).trans
      ((hm5.2.2.2.1 byte hb (by omega)).trans ((hm4.2.2.2.1 byte hb (by omega)).trans
        ((hm3.2.2.2.1 byte hb (by omega)).trans ((hm2.2.2.2.1 byte hb (by omega)).trans
          (hm1.2.2.2.1 byte hb (by omega)))))))
  -- 38..55: 9 dwords x10+0..72 -> SCRATCH_A+256..328
  have hf_hi : ∀ j < 18, ∀ u : MachineState, u.pc = wordPC (538 + j) →
      fetch cimg u = some (.base ((dwordCopySeq .x10 .x12 0 256 9).getD j .EBREAK)) := fun j hj u hu => by
    have hf := fetch_leafAInstrs (38 + j) (by omega) u (by rw [hu]; congr 1; omega)
    have aux : ∀ k : Fin 18, leafAInstrs.getD (38 + k.val) .EBREAK = (dwordCopySeq .x10 .x12 0 256 9).getD k.val .EBREAK := by
      decide +kernel
    rwa [aux ⟨j, hj⟩] at hf
  obtain ⟨p, hp_pc, hp_reg, hp_in, hp_out, hp_run⟩ :=
    copy_dwords_run_all m7 .x10 .x12 (VALUES_BASE + 256 * idx + 56) SCRATCH_A 0 256 9 538
      (by decide) (by decide) ((hm7_reg .x10 (by decide)).trans hw1_10)
      ((hm7_reg .x12 (by decide)).trans hw1_12) hm7.1
      (by unfold VALUES_BASE; omega) (by unfold SCRATCH_A; decide) (by decide) (by decide)
      (by decide) (by decide) (by unfold VALUES_BASE MEM_CAP; omega) (by unfold SCRATCH_A MEM_CAP; norm_num)
      (Or.inr (by unfold SCRATCH_A VALUES_BASE; omega)) hf_hi
  -- 56..59: 2 dwords salt SALT_BUF+0..16 -> SCRATCH_A+328..344
  have hp_4 : p.getReg .x4 = BitVec.ofNat 64 SALT_BUF :=
    (hp_reg .x4 (by decide)).trans ((hm7_reg .x4 (by decide)).trans
      ((CheckRec.writeBits_getReg c2 _ r1.2 .x4).trans ((hc2_reg_ne .x4 (by decide) (by decide)).trans h5_4)))
  have hp_12 : p.getReg .x12 = BitVec.ofNat 64 SCRATCH_A :=
    (hp_reg .x12 (by decide)).trans ((hm7_reg .x12 (by decide)).trans hw1_12)
  have hf_sb : ∀ j < 4, ∀ u : MachineState, u.pc = wordPC (556 + j) →
      fetch cimg u = some (.base ((dwordCopySeq .x4 .x12 0 328 2).getD j .EBREAK)) := fun j hj u hu => by
    have hf := fetch_leafAInstrs (56 + j) (by omega) u (by rw [hu]; congr 1; omega)
    have aux : ∀ k : Fin 4, leafAInstrs.getD (56 + k.val) .EBREAK = (dwordCopySeq .x4 .x12 0 328 2).getD k.val .EBREAK := by
      decide +kernel
    rwa [aux ⟨j, hj⟩] at hf
  obtain ⟨q, hq_pc, hq_reg, hq_in, hq_out, hq_run⟩ :=
    copy_dwords_run_all p .x4 .x12 SALT_BUF SCRATCH_A 0 328 2 556
      (by decide) (by decide) hp_4 hp_12 (by rw [hp_pc])
      (by unfold SALT_BUF; decide) (by unfold SCRATCH_A; decide) (by decide) (by decide)
      (by decide) (by decide) (by unfold SALT_BUF MEM_CAP; norm_num) (by unfold SCRATCH_A MEM_CAP; norm_num)
      (Or.inr (by unfold SCRATCH_A SALT_BUF; norm_num)) hf_sb
  -- 60..63: ADDI x31, x28, 4080; SD x12, x31, 160; ADDI x10, x12, 144; ADDI x12, x23, 0
  let d1 := execInstrBr q (.ADDI .x31 .x28 (BitVec.ofNat 12 4080))
  let d2 := execInstrBr d1 (.SD .x12 .x31 (BitVec.ofNat 12 160))
  let d3 := execInstrBr d2 (.ADDI .x10 .x12 (BitVec.ofNat 12 144))
  let d4 := execInstrBr d3 (.ADDI .x12 .x23 (BitVec.ofNat 12 0))
  have pd1 : d1.pc = wordPC 561 := pc_addi q _ _ _ 560 (by rw [hq_pc])
  have pd2 : d2.pc = wordPC 562 := pc_sd d1 _ _ _ 561 pd1
  have pd3 : d3.pc = wordPC 563 := pc_addi d2 _ _ _ 562 pd2
  have pd4 : d4.pc = wordPC 564 := pc_addi d3 _ _ _ 563 pd3
  have hq_28 : q.getReg .x28 = BitVec.ofNat 64 (TAG_OFF_BASE + 256 * pos.val) :=
    (hq_reg .x28 (by decide)).trans ((hp_reg .x28 (by decide)).trans ((hm7_reg .x28 (by decide)).trans
      ((CheckRec.writeBits_getReg c2 _ r1.2 .x28).trans ((hc2_reg_ne .x28 (by decide) (by decide)).trans ha5_28))))
  have hq_12 : q.getReg .x12 = BitVec.ofNat 64 SCRATCH_A := (hq_reg .x12 (by decide)).trans hp_12
  have hq_23 : q.getReg .x23 = BitVec.ofNat 64 OUT_BUF :=
    (hq_reg .x23 (by decide)).trans ((hp_reg .x23 (by decide)).trans ((hm7_reg .x23 (by decide)).trans
      ((CheckRec.writeBits_getReg c2 _ r1.2 .x23).trans ((hc2_reg_ne .x23 (by decide) (by decide)).trans
        ((ha5_reg .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23)))))
  have htag_a : d1.getReg .x31 = pinnedPositionTag pos := by
    rw [reg_addi_eq q .x31 .x28 _ (by decide), hq_28,
        bv_sub_ofNat (TAG_OFF_BASE + 256 * pos.val) 16 (by unfold TAG_OFF_BASE; omega)
          (by unfold TAG_OFF_BASE; omega) (by decide) (by decide)]
    unfold pinnedPositionTag TwoPermutationPrototype.Sampling.pinnedPositionTag
    rw [show TwoPermutationPrototype.Sampling.isAHead pos = isAHead pos from rfl, ha]; simp only [↓reduceIte]
    congr 1; unfold TAG_OFF_BASE; omega
  have hd1_12 : d1.getReg .x12 = BitVec.ofNat 64 SCRATCH_A :=
    (reg_addi_ne q .x31 .x28 _ .x12 (by decide)).trans hq_12
  have htag_addr : d1.getReg .x12 + signExtend12 (BitVec.ofNat 12 160) = BitVec.ofNat 64 (SCRATCH_A + 160) := by
    rw [hd1_12, se12_ofNat_lt 160 (by omega)]; exact bv_add_ofNat SCRATCH_A 160 (by unfold SCRATCH_A; omega)
  have hd4_reg_ne : ∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → d4.getReg r = q.getReg r := fun r h10 h12 h31 =>
    (reg_addi_ne d3 .x12 .x23 _ r h12).trans
      ((reg_addi_ne d2 .x10 .x12 _ r h10).trans
        ((reg_sd d1 .x12 .x31 _ r).trans (reg_addi_ne q .x31 .x28 _ r h31)))
  have hd4_10 : d4.getReg .x10 = BitVec.ofNat 64 (SCRATCH_A + 144) := by
    rw [reg_addi_ne d3 .x12 .x23 _ .x10 (by decide), reg_addi_eq d2 .x10 .x12 _ (by decide),
        reg_sd d1 .x12 .x31 _ .x12, hd1_12, se12_ofNat_lt 144 (by omega)]
    exact bv_add_ofNat SCRATCH_A 144 (by unfold SCRATCH_A; omega)
  have hd4_12 : d4.getReg .x12 = BitVec.ofNat 64 OUT_BUF := by
    rw [reg_addi_eq d3 .x12 .x23 _ (by decide), reg_addi_ne d2 .x10 .x12 _ .x23 (by decide),
        reg_sd d1 .x12 .x31 _ .x23, reg_addi_ne q .x31 .x28 _ .x23 (by decide),
        hq_23, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hd4_5 : d4.getReg .x5 = 0 :=
    (hd4_reg_ne .x5 (by decide) (by decide) (by decide)).trans
      ((hq_reg .x5 (by decide)).trans ((hp_reg .x5 (by decide)).trans ((hm7_reg .x5 (by decide)).trans
        ((CheckRec.writeBits_getReg c2 _ r1.2 .x5).trans hc2_5))))
  have hd4_11 : d4.getReg .x11 = BitVec.ofNat 64 200 :=
    (hd4_reg_ne .x11 (by decide) (by decide) (by decide)).trans
      ((hq_reg .x11 (by decide)).trans ((hp_reg .x11 (by decide)).trans ((hm7_reg .x11 (by decide)).trans
        ((CheckRec.writeBits_getReg c2 _ r1.2 .x11).trans hc2_11))))
  have hd4_13 : d4.getReg .x13 = 1 :=
    (hd4_reg_ne .x13 (by decide) (by decide) (by decide)).trans
      ((hq_reg .x13 (by decide)).trans ((hp_reg .x13 (by decide)).trans ((hm7_reg .x13 (by decide)).trans
        ((CheckRec.writeBits_getReg c2 _ r1.2 .x13).trans hc2_13))))
  have hd2_gb : ∀ byte < 2 ^ 64, d2.getByte (BitVec.ofNat 64 byte) =
      if SCRATCH_A + 160 ≤ byte ∧ byte < SCRATCH_A + 168
      then (pinnedPositionTag pos).extractLsb' (8 * (byte - (SCRATCH_A + 160))) 8
      else q.getByte (BitVec.ofNat 64 byte) := fun byte hb => by
    have hmem2 : d2.mem = (d1.setMem (BitVec.ofNat 64 (SCRATCH_A + 160)) (pinnedPositionTag pos)).mem := by
      rw [mem_sd d1, htag_addr, htag_a]
    have hgb : d2.getByte (BitVec.ofNat 64 byte) =
        (d1.setMem (BitVec.ofNat 64 (SCRATCH_A + 160)) (pinnedPositionTag pos)).getByte (BitVec.ofNat 64 byte) := by
      simp [MachineState.getByte, MachineState.getMem, hmem2]
    rw [hgb, getByte_setMem_lt d1 (SCRATCH_A + 160) _ byte
        (by unfold SCRATCH_A; decide) (by unfold SCRATCH_A MEM_CAP; norm_num) hb]
    by_cases hin : SCRATCH_A + 160 ≤ byte ∧ byte < SCRATCH_A + 168
    · rw [if_pos hin, if_pos hin]
    · rw [if_neg hin, if_neg hin]
      have hd1m : d1.mem = q.mem := mem_addi q _ _ _
      simp [MachineState.getByte, MachineState.getMem, hd1m]
  have hd4_gb_d2 : ∀ byte, d4.getByte (BitVec.ofNat 64 byte) = d2.getByte (BitVec.ofNat 64 byte) := fun byte => by
    have hm : d4.mem = d2.mem := (mem_addi d3 _ _ _).trans (mem_addi d2 _ _ _)
    simp [MachineState.getByte, MachineState.getMem, hm]
  have hd4_byte : ∀ byte < 2 ^ 64,
      (byte < SCRATCH_A + 160 ∨ SCRATCH_A + 168 ≤ byte) →
      (byte < SCRATCH_A + 200 ∨ SCRATCH_A + 344 ≤ byte) →
      d4.getByte (BitVec.ofNat 64 byte) = w1.getByte (BitVec.ofNat 64 byte) := fun byte hb h160 h200 => by
    rw [hd4_gb_d2, hd2_gb byte hb, if_neg (by omega),
        hq_out byte hb (by omega), hp_out byte hb (by omega), hm7_out byte hb (by omega)]
  -- 5 bands of `readBuffer d4 (SCRATCH_A + 144) 200 = r2.1`
  have hd4_r1a : readBuffer d4 (SCRATCH_A + 144) 16 = r1.2.extractLsb' 1152 128 := by
    have heq : readBuffer d4 (SCRATCH_A + 144) 16 = readBuffer w1 (SCRATCH_A + 144) 16 :=
      readBuffer_eq_of_bytes d4 w1 _ _ 16 fun j hj => hd4_byte _ (by unfold SCRATCH_A; omega) (Or.inl (by omega)) (Or.inl (by omega))
    rw [heq, writeBits_readBuffer_extract c2 SCRATCH_A 144 16 r1.2 (by norm_num [SCRATCH_A, PERMUTATION_WIDTH]) (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hd4_tag : readBuffer d4 (SCRATCH_A + 160) 8 = pinnedPositionTag pos := by
    apply BitVec.eq_of_toNat_eq
    rw [readBuffer_toNat, Finset.sum_congr rfl (fun j hj => by
      have hj8 : j < 8 := Finset.mem_range.mp hj
      rw [hd4_gb_d2, hd2_gb (SCRATCH_A + 160 + j) (by unfold SCRATCH_A; omega),
          if_pos ⟨by omega, by omega⟩, show SCRATCH_A + 160 + j - (SCRATCH_A + 160) = j by omega,
          BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow])]
    rw [sum_range_bytes_extract (pinnedPositionTag pos).toNat 8]
    exact Nat.mod_eq_of_lt (pinnedPositionTag pos).isLt
  have hd4_r1b : readBuffer d4 (SCRATCH_A + 168) 32 = r1.2.extractLsb' 1344 256 := by
    have heq : readBuffer d4 (SCRATCH_A + 168) 32 = readBuffer w1 (SCRATCH_A + 168) 32 :=
      readBuffer_eq_of_bytes d4 w1 _ _ 32 fun j hj => hd4_byte _ (by unfold SCRATCH_A; omega) (Or.inr (by omega)) (Or.inl (by omega))
    rw [heq, writeBits_readBuffer_extract c2 SCRATCH_A 168 32 r1.2 (by norm_num [SCRATCH_A, PERMUTATION_WIDTH]) (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hd4_msg : readBuffer d4 (SCRATCH_A + 200) 128 = val.extractLsb' 0 1024 := by
    have heq : readBuffer d4 (SCRATCH_A + 200) 128 = readBuffer s (VALUES_BASE + 256 * idx) 128 := by
      apply readBuffer_eq_of_bytes; intro j hj
      have hb_lt : SCRATCH_A + 200 + j < 2 ^ 64 := by unfold SCRATCH_A; omega
      rw [hd4_gb_d2, hd2_gb _ hb_lt, if_neg (by omega), hq_out _ hb_lt (Or.inl (by omega))]
      by_cases hj56 : j < 56
      · rw [hp_out _ hb_lt (Or.inl (by omega))]
        have hm1_out := hm1.2.2.2.1; have hm2_out := hm2.2.2.2.1; have hm3_out := hm3.2.2.2.1
        have hm4_out := hm4.2.2.2.1; have hm5_out := hm5.2.2.2.1; have hm6_out := hm6.2.2.2.1
        have hm7_out' := hm7.2.2.2.1
        have hm1_in := hm1.2.2.1; have hm2_in := hm2.2.2.1; have hm3_in := hm3.2.2.1
        have hm4_in := hm4.2.2.1; have hm5_in := hm5.2.2.1; have hm6_in := hm6.2.2.1
        have hm7_in := hm7.2.2.1
        have hvb_lt : VALUES_BASE + 256 * idx + j < 2 ^ 64 := by unfold VALUES_BASE; omega
        have hvb_gt : SCRATCH_A + 256 ≤ VALUES_BASE + 256 * idx + j := by unfold SCRATCH_A VALUES_BASE; omega
        have hpick : m7.getByte (BitVec.ofNat 64 (SCRATCH_A + 200 + j)) =
            w1.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + j)) := by
          have hsrc_m1 : ∀ v < 56, m1.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + v)) =
              w1.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + v)) := fun v hv =>
            hm1_out _ (by unfold VALUES_BASE; omega) (Or.inr (by unfold SCRATCH_A VALUES_BASE; omega))
          have hsrc_m2 : ∀ v < 56, m2.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + v)) =
              w1.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + v)) := fun v hv =>
            (hm2_out _ (by unfold VALUES_BASE; omega) (Or.inr (by unfold SCRATCH_A VALUES_BASE; omega))).trans (hsrc_m1 v hv)
          have hsrc_m3 : ∀ v < 56, m3.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + v)) =
              w1.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + v)) := fun v hv =>
            (hm3_out _ (by unfold VALUES_BASE; omega) (Or.inr (by unfold SCRATCH_A VALUES_BASE; omega))).trans (hsrc_m2 v hv)
          have hsrc_m4 : ∀ v < 56, m4.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + v)) =
              w1.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + v)) := fun v hv =>
            (hm4_out _ (by unfold VALUES_BASE; omega) (Or.inr (by unfold SCRATCH_A VALUES_BASE; omega))).trans (hsrc_m3 v hv)
          have hsrc_m5 : ∀ v < 56, m5.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + v)) =
              w1.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + v)) := fun v hv =>
            (hm5_out _ (by unfold VALUES_BASE; omega) (Or.inr (by unfold SCRATCH_A VALUES_BASE; omega))).trans (hsrc_m4 v hv)
          have hsrc_m6 : ∀ v < 56, m6.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + v)) =
              w1.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + v)) := fun v hv =>
            (hm6_out _ (by unfold VALUES_BASE; omega) (Or.inr (by unfold SCRATCH_A VALUES_BASE; omega))).trans (hsrc_m5 v hv)
          by_cases h8 : j < 8
          · rw [hm7_out' _ hb_lt (Or.inl (by omega)), hm6_out _ hb_lt (Or.inl (by omega)),
                hm5_out _ hb_lt (Or.inl (by omega)), hm4_out _ hb_lt (Or.inl (by omega)),
                hm3_out _ hb_lt (Or.inl (by omega)), hm2_out _ hb_lt (Or.inl (by omega))]
            simpa [show 56 - 56 = 0 by decide] using hm1_in j h8
          by_cases h16 : j < 16
          · rw [hm7_out' _ hb_lt (Or.inl (by omega)), hm6_out _ hb_lt (Or.inl (by omega)),
                hm5_out _ hb_lt (Or.inl (by omega)), hm4_out _ hb_lt (Or.inl (by omega)),
                hm3_out _ hb_lt (Or.inl (by omega)),
                show SCRATCH_A + 200 + j = SCRATCH_A + 208 + (j - 8) by omega]
            refine (hm2_in (j - 8) (by omega)).trans ?_
            rw [show VALUES_BASE + 256 * idx + (56 - 48) + (j - 8) = VALUES_BASE + 256 * idx + j by omega]
            exact hsrc_m1 j hj56
          by_cases h24 : j < 24
          · rw [hm7_out' _ hb_lt (Or.inl (by omega)), hm6_out _ hb_lt (Or.inl (by omega)),
                hm5_out _ hb_lt (Or.inl (by omega)), hm4_out _ hb_lt (Or.inl (by omega)),
                show SCRATCH_A + 200 + j = SCRATCH_A + 216 + (j - 16) by omega]
            refine (hm3_in (j - 16) (by omega)).trans ?_
            rw [show VALUES_BASE + 256 * idx + (56 - 40) + (j - 16) = VALUES_BASE + 256 * idx + j by omega]
            exact hsrc_m2 j hj56
          by_cases h32 : j < 32
          · rw [hm7_out' _ hb_lt (Or.inl (by omega)), hm6_out _ hb_lt (Or.inl (by omega)),
                hm5_out _ hb_lt (Or.inl (by omega)),
                show SCRATCH_A + 200 + j = SCRATCH_A + 224 + (j - 24) by omega]
            refine (hm4_in (j - 24) (by omega)).trans ?_
            rw [show VALUES_BASE + 256 * idx + (56 - 32) + (j - 24) = VALUES_BASE + 256 * idx + j by omega]
            exact hsrc_m3 j hj56
          by_cases h40 : j < 40
          · rw [hm7_out' _ hb_lt (Or.inl (by omega)), hm6_out _ hb_lt (Or.inl (by omega)),
                show SCRATCH_A + 200 + j = SCRATCH_A + 232 + (j - 32) by omega]
            refine (hm5_in (j - 32) (by omega)).trans ?_
            rw [show VALUES_BASE + 256 * idx + (56 - 24) + (j - 32) = VALUES_BASE + 256 * idx + j by omega]
            exact hsrc_m4 j hj56
          by_cases h48 : j < 48
          · rw [hm7_out' _ hb_lt (Or.inl (by omega)),
                show SCRATCH_A + 200 + j = SCRATCH_A + 240 + (j - 40) by omega]
            refine (hm6_in (j - 40) (by omega)).trans ?_
            rw [show VALUES_BASE + 256 * idx + (56 - 16) + (j - 40) = VALUES_BASE + 256 * idx + j by omega]
            exact hsrc_m5 j hj56
          · rw [show SCRATCH_A + 200 + j = SCRATCH_A + 248 + (j - 48) by omega]
            refine (hm7_in (j - 48) (by omega)).trans ?_
            rw [show VALUES_BASE + 256 * idx + (56 - 8) + (j - 48) = VALUES_BASE + 256 * idx + j by omega]
            exact hsrc_m6 j hj56
        rw [hpick, writeBits_getByte_lt c2 SCRATCH_A r1.2 _ (by norm_num [SCRATCH_A, PERMUTATION_WIDTH]) (by unfold VALUES_BASE; omega),
            if_neg (by norm_num [SCRATCH_A, VALUES_BASE, PERMUTATION_WIDTH]; omega)]
        exact (hb_out _ (by unfold VALUES_BASE; omega) (Or.inr (by unfold SALT_BUF VALUES_BASE; omega))).trans
          (by simp [MachineState.getByte, MachineState.getMem, ha5_mem])
      · have hpin := hp_in (j - 56) (by omega)
        rw [show SCRATCH_A + 256 + (j - 56) = SCRATCH_A + 200 + j by omega,
            show VALUES_BASE + 256 * idx + 56 + 0 + (j - 56) = VALUES_BASE + 256 * idx + j by omega] at hpin
        rw [hpin, hm7_out _ (by unfold VALUES_BASE; omega) (Or.inr (by unfold SCRATCH_A VALUES_BASE; omega)),
            writeBits_getByte_lt c2 SCRATCH_A r1.2 _ (by norm_num [SCRATCH_A, PERMUTATION_WIDTH]) (by unfold VALUES_BASE; omega),
            if_neg (by norm_num [SCRATCH_A, VALUES_BASE, PERMUTATION_WIDTH]; omega)]
        exact (hb_out _ (by unfold VALUES_BASE; omega) (Or.inr (by unfold SALT_BUF VALUES_BASE; omega))).trans
          (by simp [MachineState.getByte, MachineState.getMem, ha5_mem])
    rw [heq, ← hval]; unfold readEntry
    apply BitVec.eq_of_toNat_eq
    have hex_tn := BitVec.extractLsb'_toNat 0 1024 (readBuffer s (VALUES_BASE + 256 * idx) 256)
    refine Eq.trans ?_ hex_tn.symm
    rw [readBuffer_toNat, Nat.shiftRight_zero, readBuffer_toNat]
    have hlo : (∑ j ∈ Finset.range 128, (s.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + j))).toNat * 2 ^ (8 * j)) < 2 ^ 1024 :=
      sum_range_bytes_lt (fun j => s.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + j))) 128
    rw [show (256 : Nat) = 128 + 128 by decide, Finset.sum_range_add]
    have hdiv : (∑ j ∈ Finset.range 128,
        (s.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + (128 + j)))).toNat * 2 ^ (8 * (128 + j))) =
        2 ^ 1024 * (∑ j ∈ Finset.range 128,
          (s.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + (128 + j)))).toNat * 2 ^ (8 * j)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [show 8 * (128 + j) = 1024 + 8 * j by omega, Nat.pow_add]; ring
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have hd4_salt : readBuffer d4 (SCRATCH_A + 328) 16 = readBuffer s REC_BUF 16 := by
    apply readBuffer_eq_of_bytes; intro j hj
    have hb_lt : SCRATCH_A + 328 + j < 2 ^ 64 := by unfold SCRATCH_A; omega
    rw [hd4_gb_d2, hd2_gb _ hb_lt, if_neg (by omega), hq_in j hj,
        hp_out (SALT_BUF + j) (by unfold SALT_BUF; omega) (Or.inr (by unfold SALT_BUF SCRATCH_A; omega)),
        hm7_out (SALT_BUF + j) (by unfold SALT_BUF; omega) (Or.inr (by unfold SALT_BUF SCRATCH_A; omega)),
        writeBits_getByte_lt c2 SCRATCH_A r1.2 (SALT_BUF + j) (by norm_num [SCRATCH_A, PERMUTATION_WIDTH]) (by unfold SALT_BUF; omega),
        if_neg (by norm_num [SALT_BUF, SCRATCH_A, PERMUTATION_WIDTH]; omega)]
    exact (hb_salt j hj).trans (by simp [MachineState.getByte, MachineState.getMem, ha5_mem])
  have hd4_key : readBuffer d4 (SCRATCH_A + 144) 200 = r2.1 :=
    hsecond_eq d4 hd4_r1a hd4_tag hd4_r1b hd4_msg hd4_salt
  -- 64..66: ECALL (second perm: SCRATCH_A+144 -> OUT_BUF); ADDI x21, x21, 16; JAL x0, 367
  let w2 := writeBits d4 (BitVec.ofNat 64 OUT_BUF) r2.2
  let t1 := execInstrBr w2 (.ADDI .x21 .x21 (BitVec.ofNat 12 16))
  let t := execInstrBr t1 (.JAL .x0 (BitVec.ofNat 21 2096356))
  have pt1 : t1.pc = wordPC 566 := pc_addi w2 _ _ _ 565 (by dsimp only [w2]; rw [writeBits_pc, pd4]; rfl)
  have ht_pc : t.pc = wordPC 367 := by
    rw [pc_jal_x0 t1, pt1]
    exact se21_neg_at 566 796 367 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have ht_reg_ne : ∀ r, r ≠ .x21 → t.getReg r = d4.getReg r := fun r h21 =>
    (getReg_jal_x0 t1 _ r).trans ((reg_addi_ne w2 .x21 .x21 _ r h21).trans (CheckRec.writeBits_getReg d4 _ r2.2 r))
  have ht_11 : t.getReg .x11 = BitVec.ofNat 64 200 := (ht_reg_ne .x11 (by decide)).trans hd4_11
  have ht_13 : t.getReg .x13 = 1 := (ht_reg_ne .x13 (by decide)).trans hd4_13
  have ht_21 : t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16) := by
    rw [getReg_jal_x0 t1, reg_addi_eq w2 .x21 .x21 _ (by decide), CheckRec.writeBits_getReg d4 _ r2.2 .x21,
        hd4_reg_ne .x21 (by decide) (by decide) (by decide),
        hq_reg .x21 (by decide), hp_reg .x21 (by decide), hm7_reg .x21 (by decide),
        CheckRec.writeBits_getReg c2 _ r1.2 .x21, hc2_reg_ne .x21 (by decide) (by decide), h5_21,
        se12_ofNat_lt 16 (by omega)]
    exact bv_add_ofNat REC_BUF 16 (by norm_num [REC_BUF, CheckUnpack.REC_BUF])
  have ht_out : readBuf32 t OUT_BUF = outputDigest r2.2 := by
    have htm : t.mem = w2.mem := (mem_jal_x0 t1 _).trans (mem_addi w2 _ _ _)
    have h := writeBits_readBuffer_extract d4 OUT_BUF 0 32 r2.2 (by norm_num [OUT_BUF, CheckHard.OUT_BUF, PERMUTATION_WIDTH]) (by decide)
    rw [show readBuf32 t OUT_BUF = readBuffer w2 OUT_BUF 32 from
      readBuffer_congr t w2 OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, htm]),
      show OUT_BUF = OUT_BUF + 0 by omega, h]
    unfold outputDigest; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
  have ht_reg : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x21 → r ≠ .x28 → r ≠ .x31 →
      t.getReg r = s.getReg r := fun r h10 h11 h12 h13 h21 h28 h31 =>
    (ht_reg_ne r h21).trans
      ((hd4_reg_ne r h10 h12 h31).trans
        ((hq_reg r h31).trans ((hp_reg r h31).trans ((hm7_reg r h31).trans
          ((CheckRec.writeBits_getReg c2 _ r1.2 r).trans
            ((hc2_reg_ne r h12 h31).trans (ha5_reg r h10 h11 h13 h28)))))))
  have ht_frame : ∀ byte < 2 ^ 64, (byte < SCRATCH_A ∨ SCRATCH_A + 344 ≤ byte) →
      (byte < SALT_BUF ∨ OUT_BUF + 200 ≤ byte) →
      t.getByte (BitVec.ofNat 64 byte) = s.getByte (BitVec.ofNat 64 byte) := fun byte hb hsa hsb => by
    have htm : t.mem = w2.mem := (mem_jal_x0 t1 _).trans (mem_addi w2 _ _ _)
    have hgb : t.getByte (BitVec.ofNat 64 byte) = w2.getByte (BitVec.ofNat 64 byte) := by
      simp [MachineState.getByte, MachineState.getMem, htm]
    rw [hgb, writeBits_getByte_lt d4 OUT_BUF r2.2 byte (by norm_num [OUT_BUF, CheckHard.OUT_BUF, PERMUTATION_WIDTH]) hb,
        if_neg (by norm_num [SALT_BUF, OUT_BUF, CheckHard.OUT_BUF, PERMUTATION_WIDTH] at hsb ⊢; omega),
        hd4_byte byte hb (by omega) (by omega),
        writeBits_getByte_lt c2 SCRATCH_A r1.2 byte (by norm_num [SCRATCH_A, PERMUTATION_WIDTH]) hb,
        if_neg (by norm_num [SCRATCH_A, PERMUTATION_WIDTH] at hsa ⊢; omega)]
    exact (hb_out byte hb (by norm_num [SALT_BUF, OUT_BUF, CheckHard.OUT_BUF] at hsb ⊢; omega)).trans
      (by simp [MachineState.getByte, MachineState.getMem, ha5_mem])
  refine ⟨t, ht_pc, ht_11, ht_13, ht_21, ht_out, ht_reg, ht_frame, ?_⟩
  have hstep1 : ∀ (u v : MachineState) (i : Instr) (k : Nat) (ex : Execution) (rs : List PublicRow) (m : Nat),
      fetch cimg u = some (.base i) →
      ordinaryStep u (.base i) = some v →
      checkEvaluation oracle (recordRows (execute cimg k v false)) = ((ex, rs), m) →
      checkEvaluation oracle (recordRows (execute cimg (1 + k) u false)) =
        ((ex.charge (instructionCycles (.base i)) 0, rs), m) := fun u v i k ex rs m hf ho hk => by
    rw [eval_record_step_one oracle u v i k hf ho, hk]
  have hbind1 : ∀ (u v : MachineState) (a cyc k : Nat) (ex : Execution) (rs : List PublicRow) (m : Nat),
      (∀ f : Nat, execute cimg (a + f) u false = (do let z ← execute cimg f v false; pure (z.charge cyc 0))) →
      checkEvaluation oracle (recordRows (execute cimg k v false)) = ((ex, rs), m) →
      checkEvaluation oracle (recordRows (execute cimg (a + k) u false)) =
        ((ex.charge cyc 0, rs), m) := fun u v a cyc k ex rs m hrun hk => by
    rw [eval_record_exec_bind oracle u v cyc 0 a hrun, hk]
  have hperm1 : ∀ (u : MachineState) (inp out k : Nat) (inpBits : BitVec (8 * 200)) (ans : Block)
      (ex : Execution) (rs : List PublicRow) (m : Nat),
      fetch cimg u = some (.base .ECALL) →
      u.getReg .x5 = 0 →
      u.getReg .x10 = BitVec.ofNat 64 inp →
      u.getReg .x11 = BitVec.ofNat 64 200 →
      u.getReg .x12 = BitVec.ofNat 64 out →
      u.getReg .x13 = 1 →
      inp % 8 = 0 → inp + 200 ≤ MEM_CAP →
      out % 8 = 0 → out + 200 ≤ MEM_CAP →
      readBuffer u inp 200 = inpBits →
      oracle.permutation inpBits = ans →
      checkEvaluation oracle (recordRows (execute cimg k (writeBits u (BitVec.ofNat 64 out) ans) false)) =
        ((ex, rs), m) →
      checkEvaluation oracle (recordRows (execute cimg (1 + k) u false)) =
        ((ex.charge PERMUTATION_CYCLES 1, PublicRow.permutation inpBits ans :: rs), 1 + m) :=
    fun u inp out k inpBits ans ex rs m hf h5 h10 h11 h12 h13 hia hif hoa hof hkey hans hk => by
      rw [eval_record_perm_ecall oracle u k inp out hf h5 h10 h11 h12 h13 hia hif hoa hof, hkey, hans, hk]
  cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
  | mk pq m =>
    rcases pq with ⟨ex, rs⟩
    have hc_base : ∀ (c1 c2 ca1 ca2 : Nat),
        (ex.charge c2 ca2).charge c1 ca1 = ex.charge (c1 + c2) (ca1 + ca2) := fun c1 c2 ca1 ca2 => by
      cases ex; simp only [Execution.charge, Nat.add_assoc]
    have ht0 := hstep1 t1 t _ fuel ex rs m (fetch_leafAInstrs 66 (by decide) t1 (by rw [pt1])) (ord_jal t1 _ _) hres
    have ht1 := hstep1 w2 t1 _ (1 + fuel) _ _ _ (fetch_leafAInstrs 65 (by decide) w2 (by dsimp only [w2]; rw [writeBits_pc, pd4]; rfl)) (ord_addi w2 _ _ _) ht0
    have hd4' := hperm1 d4 (SCRATCH_A + 144) OUT_BUF (1 + (1 + fuel)) r2.1 r2.2 _ _ _
      (fetch_leafAInstrs 64 (by decide) d4 (by rw [pd4]))
      hd4_5 hd4_10 hd4_11 hd4_12 hd4_13
      (by unfold SCRATCH_A; decide) (by unfold SCRATCH_A MEM_CAP; norm_num)
      (by norm_num [OUT_BUF, CheckHard.OUT_BUF]) (by norm_num [OUT_BUF, CheckHard.OUT_BUF, MEM_CAP])
      hd4_key rfl ht1
    have hd3' := hstep1 d3 d4 _ _ _ _ _ (fetch_leafAInstrs 63 (by decide) d3 (by rw [pd3])) (ord_addi d3 _ _ _) hd4'
    have hd2' := hstep1 d2 d3 _ _ _ _ _ (fetch_leafAInstrs 62 (by decide) d2 (by rw [pd2])) (ord_addi d2 _ _ _) hd3'
    have hd1' := hstep1 d1 d2 _ _ _ _ _ (fetch_leafAInstrs 61 (by decide) d1 (by rw [pd1]))
      (ord_sd d1 _ _ _
        (by rw [htag_addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show SCRATCH_A + 160 < 2 ^ 64 by norm_num [SCRATCH_A])]; norm_num [SCRATCH_A])
        (by rw [htag_addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show SCRATCH_A + 160 < 2 ^ 64 by norm_num [SCRATCH_A])]; norm_num [SCRATCH_A, MEM_CAP])) hd2'
    have hq0' := hstep1 q d1 _ _ _ _ _ (fetch_leafAInstrs 60 (by decide) q (by rw [hq_pc])) (ord_addi q _ _ _) hd1'
    have hqb' := hbind1 p q 4 4 _ _ _ _ hq_run hq0'
    have hpb' := hbind1 m7 p 18 18 _ _ _ _ hp_run hqb'
    have hm7' := hbind1 m6 m7 2 2 _ _ _ _ hm7.2.2.2.2 hpb'
    have hm6' := hbind1 m5 m6 2 2 _ _ _ _ hm6.2.2.2.2 hm7'
    have hm5' := hbind1 m4 m5 2 2 _ _ _ _ hm5.2.2.2.2 hm6'
    have hm4' := hbind1 m3 m4 2 2 _ _ _ _ hm4.2.2.2.2 hm5'
    have hm3' := hbind1 m2 m3 2 2 _ _ _ _ hm3.2.2.2.2 hm4'
    have hm2' := hbind1 m1 m2 2 2 _ _ _ _ hm2.2.2.2.2 hm3'
    have hm1' := hbind1 w1 m1 2 2 _ _ _ _ hm1.2.2.2.2 hm2'
    have hc2' := hperm1 c2 (VALUES_BASE + 256 * idx + 56) SCRATCH_A _ r1.1 r1.2 _ _ _
      (fetch_leafAInstrs 23 (by decide) c2 (by rw [hc2_pc]))
      hc2_5 hc2_10 hc2_11 hc2_12 hc2_13
      (by unfold VALUES_BASE; omega) (by unfold VALUES_BASE MEM_CAP; omega)
      (by unfold SCRATCH_A; decide) (by unfold SCRATCH_A MEM_CAP; norm_num)
      hc2_key rfl hm1'
    have hc1' := hstep1 c1 c2 _ _ _ _ _ (fetch_leafAInstrs 22 (by decide) c1 (by rw [hc1_pc])) (ord_addi c1 _ _ _) hc2'
    have hb1' := hstep1 b c1 _ _ _ _ _ (fetch_leafAInstrs 21 (by decide) b (by rw [hb_pc])) (ord_lui b _ _) hc1'
    have hbb' := hbind1 a5 b 16 16 _ _ _ _ hb_run hb1'
    have ha4' := hstep1 a4 a5 _ _ _ _ _ (fetch_leafAInstrs 4 (by decide) a4 (by rw [pa4])) (ord_addi a4 _ _ _) hbb'
    have ha3' := hstep1 a3 a4 _ _ _ _ _ (fetch_leafAInstrs 3 (by decide) a3 (by rw [pa3])) (ord_addi a3 _ _ _) ha4'
    have ha2' := hstep1 a2 a3 _ _ _ _ _ (fetch_leafAInstrs 2 (by decide) a2 (by rw [pa2])) (ord_addi a2 _ _ _) ha3'
    have ha1' := hstep1 a1 a2 _ _ _ _ _ (fetch_leafAInstrs 1 (by decide) a1 (by rw [pa1])) (ord_add a1 _ _ _) ha2'
    have hs0' := hstep1 s a1 _ _ _ _ _ (fetch_leafAInstrs 0 (by decide) s (by rw [hpc])) (ord_slli s _ _ _) ha1'
    rw [show 67 + fuel = 1 + (1 + (1 + (1 + (1 + (16 + (1 + (1 + (1 + (2 + (2 + (2 + (2 + (2 + (2 + (2 + (18 + (4 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + fuel)))))))))))))))))))))))) by omega, hs0']
    have hcy : ∀ idx : Fin 67, instructionCycles (.base (leafAInstrs.getD idx.val .EBREAK)) = 1 := by
      decide +kernel
    simp only [hc_base, PERMUTATION_CYCLES,
      hcy ⟨0, by decide⟩, hcy ⟨1, by decide⟩, hcy ⟨2, by decide⟩, hcy ⟨3, by decide⟩,
      hcy ⟨4, by decide⟩, hcy ⟨21, by decide⟩, hcy ⟨22, by decide⟩, hcy ⟨60, by decide⟩,
      hcy ⟨61, by decide⟩, hcy ⟨62, by decide⟩, hcy ⟨63, by decide⟩, hcy ⟨65, by decide⟩,
      hcy ⟨66, by decide⟩]
    exact Prod.ext (Prod.ext (congrArg₂ ex.charge (by omega) (by omega)) rfl) (by omega)

/-! ### Section 3: `quartet_run_exact` (`ch[367..493]` + `ch[567..572]`, `132`/`133` steps, `139`/`140` cycles) -/

theorem quartet_run_exact (oracle : Oracle) (s : MachineState) (pos : Index) (leafDigest : BitVec 256)
    (hpc : s.pc = wordPC 367)
    (hx5 : s.getReg .x5 = 0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 pos.val)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 200)
    (hx13 : s.getReg .x13 = 1)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 QUART_BASE)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hleaf : readBuf32 s OUT_BUF = leafDigest)
    (hqzero : ∀ j < 72, s.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) :
    ∃ (t : MachineState) (qPayload : BitVec 1024) (qReply : Block) (steps cyc : Nat),
      t.pc = wordPC 60 ∧
      t.getReg .x6 = BitVec.ofNat 64 (QUART_BASE + (pos.val / 4 ^^^ 1)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112) ∧
      qPayload.extractLsb' (256 * (pos.val % 4)) 256 = leafDigest ∧
      readBuf32 t OUT_BUF = quartetNode (pos.val / 4) qReply ∧
      (∀ j < 72, t.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) ∧
      steps ≤ 133 ∧ cyc ≤ 140 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
            r ≠ .x21 → r ≠ .x28 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < 12120 ∨ QUART_BUF + 200 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat,
        let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
        checkEvaluation oracle (recordRows (execute cimg (steps + f) s false)) =
          ((rest.1.1.charge cyc 1,
            PublicRow.permutation (quartetEncode qPayload) qReply :: rest.1.2),
           1 + rest.2)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hpos_lt : pos.val < 2 ^ 24 := by have := pos.isLt; unfold LENGTH LOG_LENGTH at this; exact this
  have hr_lt : pos.val % 4 < 4 := Nat.mod_lt _ (by decide)
  -- 0..5: x10 = QUART_BUF; x7 = pos % 4; x28 = QUART_BUF + 32 * (pos % 4)
  let p1 := execInstrBr s (.LUI .x10 (BitVec.ofNat 20 3))
  let p2 := execInstrBr p1 (.ADDI .x10 .x10 (BitVec.ofNat 12 1024))
  let p3 := execInstrBr p2 (.ANDI .x7 .x6 (BitVec.ofNat 12 3))
  let p4 := execInstrBr p3 (.XORI .x28 .x7 (BitVec.ofNat 12 0))
  let p5 := execInstrBr p4 (.SLLI .x28 .x28 (BitVec.ofNat 6 5))
  let p6 := execInstrBr p5 (.ADD .x28 .x10 .x28)
  have pp1 : p1.pc = wordPC 368 := pc_lui s _ _ 367 hpc
  have pp2 : p2.pc = wordPC 369 := pc_addi p1 _ _ _ 368 pp1
  have pp3 : p3.pc = wordPC 370 := pc_andi p2 _ _ _ 369 pp2
  have pp4 : p4.pc = wordPC 371 := pc_xori p3 _ _ _ 370 pp3
  have pp5 : p5.pc = wordPC 372 := pc_slli p4 _ _ _ 371 pp4
  have pp6 : p6.pc = wordPC 373 := pc_add_reg p5 _ _ _ 372 pp5
  have hp2_10 : p2.getReg .x10 = BitVec.ofNat 64 QUART_BUF := by
    have h1 : p1.getReg .x10 = BitVec.ofNat 64 (3 * 4096) := by
      rw [reg_lui_eq s .x10 _ (by decide)]; exact lui_val 3 (by decide)
    rw [reg_addi_eq p1 .x10 .x10 _ (by decide), h1, se12_ofNat_lt 1024 (by omega),
        bv_add_ofNat (3 * 4096) 1024 (by norm_num)]
  have hp3_7 : p3.getReg .x7 = BitVec.ofNat 64 (pos.val % 4) := by
    have h6 : p2.getReg .x6 = BitVec.ofNat 64 pos.val :=
      (reg_addi_ne p1 .x10 .x10 _ .x6 (by decide)).trans ((reg_lui_ne s .x10 _ .x6 (by decide)).trans hx6)
    rw [reg_andi_eq p2 .x7 .x6 _ (by decide), h6, se12_ofNat_lt 3 (by omega),
        bv_and_ofNat pos.val 3 (by omega) (by decide)]
    congr 1; exact Nat.and_two_pow_sub_one_eq_mod pos.val 2
  have hp6_10 : p6.getReg .x10 = BitVec.ofNat 64 QUART_BUF :=
    (reg_add_ne p5 .x28 .x10 .x28 .x10 (by decide)).trans
      ((reg_slli_ne p4 .x28 .x28 _ .x10 (by decide)).trans
        ((reg_xori_ne p3 .x28 .x7 _ .x10 (by decide)).trans
          ((reg_andi_ne p2 .x7 .x6 _ .x10 (by decide)).trans hp2_10)))
  have hp6_7 : p6.getReg .x7 = BitVec.ofNat 64 (pos.val % 4) :=
    (reg_add_ne p5 .x28 .x10 .x28 .x7 (by decide)).trans
      ((reg_slli_ne p4 .x28 .x28 _ .x7 (by decide)).trans
        ((reg_xori_ne p3 .x28 .x7 _ .x7 (by decide)).trans hp3_7))
  have hp6_28 : p6.getReg .x28 = BitVec.ofNat 64 (QUART_BUF + 32 * (pos.val % 4)) := by
    have h28_4 : p4.getReg .x28 = BitVec.ofNat 64 (pos.val % 4) := by
      rw [reg_xori_eq p3 .x28 .x7 _ (by decide), hp3_7, se12_ofNat_lt 0 (by omega)]; simp
    have h28_5 : p5.getReg .x28 = BitVec.ofNat 64 (32 * (pos.val % 4)) := by
      rw [reg_slli_eq p4 .x28 .x28 _ (by decide), h28_4, show (BitVec.ofNat 6 5).toNat = 5 from rfl,
          bv_shl_ofNat (pos.val % 4) 5 (by omega)]
      congr 1; ring
    have h10_5 : p5.getReg .x10 = BitVec.ofNat 64 QUART_BUF :=
      (reg_slli_ne p4 .x28 .x28 _ .x10 (by decide)).trans
        ((reg_xori_ne p3 .x28 .x7 _ .x10 (by decide)).trans
          ((reg_andi_ne p2 .x7 .x6 _ .x10 (by decide)).trans hp2_10))
    rw [reg_add_eq p5 .x28 .x10 .x28 (by decide), h10_5, h28_5]
    exact bv_add_ofNat QUART_BUF (32 * (pos.val % 4)) (by unfold QUART_BUF; omega)
  have hp6_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x28 → p6.getReg r = s.getReg r := fun r h7 h10 h28 =>
    (reg_add_ne p5 .x28 .x10 .x28 r h28).trans
      ((reg_slli_ne p4 .x28 .x28 _ r h28).trans
        ((reg_xori_ne p3 .x28 .x7 _ r h28).trans
          ((reg_andi_ne p2 .x7 .x6 _ r h7).trans
            ((reg_addi_ne p1 .x10 .x10 _ r h10).trans (reg_lui_ne s .x10 _ r h10)))))
  have hp6_mem : p6.mem = s.mem :=
    (mem_add p5 _ _ _).trans ((mem_slli p4 _ _ _).trans ((mem_xori p3 _ _ _).trans
      ((mem_andi p2 _ _ _).trans ((mem_addi p1 _ _ _).trans (mem_lui s _ _)))))
  -- 6..13: copy 4 dwords OUT_BUF -> QUART_BUF + 72 + 32 * (pos % 4)
  have hf_d0 : ∀ j < 8, ∀ u : MachineState, u.pc = wordPC (373 + j) →
      fetch cimg u = some (.base ((dwordCopySeq .x23 .x28 0 72 4).getD j .EBREAK)) := fun j hj u hu => by
    have hf := fetch_quartetCopyInstrs (6 + j) (by omega) u (by rw [hu]; congr 1; omega)
    have aux : ∀ k : Fin 8, quartetCopyInstrs.getD (6 + k.val) .EBREAK = (dwordCopySeq .x23 .x28 0 72 4).getD k.val .EBREAK := by
      decide +kernel
    rwa [aux ⟨j, hj⟩] at hf
  obtain ⟨c0, hc0_pc, hc0_reg, hc0_in, hc0_out, hc0_run⟩ :=
    copy_dwords_run_all p6 .x23 .x28 OUT_BUF (QUART_BUF + 32 * (pos.val % 4)) 0 72 4 373
      (by decide) (by decide) ((hp6_reg .x23 (by decide) (by decide) (by decide)).trans hx23) hp6_28 pp6
      (by unfold OUT_BUF CheckHard.OUT_BUF; decide) (by unfold QUART_BUF; omega) (by decide) (by decide)
      (by decide) (by decide) (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num)
      (by unfold QUART_BUF MEM_CAP; omega) (Or.inl (by unfold OUT_BUF CheckHard.OUT_BUF QUART_BUF; omega)) hf_d0
  -- Sibling slot copy helper (`k = 1, 2, 3`, `36` steps each)
  have hslot_step : ∀ (u : MachineState) (k pBase : Nat),
      (k = 1 ∨ k = 2 ∨ k = 3) →
      u.pc = wordPC pBase →
      u.getReg .x7 = BitVec.ofNat 64 (pos.val % 4) →
      u.getReg .x10 = BitVec.ofNat 64 QUART_BUF →
      u.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16 + 32 * (k - 1)) →
      (∀ w : MachineState, w.pc = wordPC pBase → fetch cimg w = some (.base (.XORI .x28 .x7 (BitVec.ofNat 12 k)))) →
      (∀ w : MachineState, w.pc = wordPC (pBase + 1) → fetch cimg w = some (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 5)))) →
      (∀ w : MachineState, w.pc = wordPC (pBase + 2) → fetch cimg w = some (.base (.ADD .x28 .x10 .x28))) →
      (∀ j < 32, ∀ w : MachineState, w.pc = wordPC (pBase + 3 + j) →
        fetch cimg w = some (.base ((hwordCopySeq .x21 .x28 0 72 16).getD j .EBREAK))) →
      (∀ w : MachineState, w.pc = wordPC (pBase + 35) → fetch cimg w = some (.base (.ADDI .x21 .x21 (BitVec.ofNat 12 32)))) →
      ∃ v : MachineState,
        v.pc = wordPC (pBase + 36) ∧
        v.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16 + 32 * k) ∧
        (∀ r, r ≠ .x21 → r ≠ .x28 → r ≠ .x31 → v.getReg r = u.getReg r) ∧
        (∀ b < 2 ^ 64, (b < QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) ∨
                        QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) + 32 ≤ b) →
          v.getByte (BitVec.ofNat 64 b) = u.getByte (BitVec.ofNat 64 b)) ∧
        (∀ f : Nat, execute cimg (36 + f) u false =
          (do let z ← execute cimg f v false; pure (z.charge 36 0))) := by
    intro u k pBase hk upc hu7 hu10 hu21 hf0 hf1 hf2 hf_hw hf35
    let u1 := execInstrBr u (.XORI .x28 .x7 (BitVec.ofNat 12 k))
    let u2 := execInstrBr u1 (.SLLI .x28 .x28 (BitVec.ofNat 6 5))
    let u3 := execInstrBr u2 (.ADD .x28 .x10 .x28)
    have pu1 : u1.pc = wordPC (pBase + 1) := pc_xori u _ _ _ pBase upc
    have pu2 : u2.pc = wordPC (pBase + 2) := pc_slli u1 _ _ _ (pBase + 1) pu1
    have pu3 : u3.pc = wordPC (pBase + 3) := pc_add_reg u2 _ _ _ (pBase + 2) pu2
    have hx_lt : (pos.val % 4) ^^^ k < 4 := by
      have hp4 : pos.val % 4 < 4 := Nat.mod_lt _ (by decide)
      rcases hk with rfl|rfl|rfl <;> interval_cases (pos.val % 4) <;> decide
    have h28_1 : u1.getReg .x28 = BitVec.ofNat 64 ((pos.val % 4) ^^^ k) := by
      rw [reg_xori_eq u .x28 .x7 _ (by decide), hu7,
          se12_ofNat_lt k (by rcases hk with rfl|rfl|rfl <;> omega),
          bv_xor_ofNat (pos.val % 4) k (by omega) (by rcases hk with rfl|rfl|rfl <;> omega) (by omega)]
    have h28_2 : u2.getReg .x28 = BitVec.ofNat 64 (32 * ((pos.val % 4) ^^^ k)) := by
      rw [reg_slli_eq u1 .x28 .x28 _ (by decide), h28_1, show (BitVec.ofNat 6 5).toNat = 5 from rfl,
          bv_shl_ofNat ((pos.val % 4) ^^^ k) 5 (by omega)]
      congr 1; ring
    have h10_2 : u2.getReg .x10 = BitVec.ofNat 64 QUART_BUF :=
      (reg_slli_ne u1 .x28 .x28 _ .x10 (by decide)).trans ((reg_xori_ne u .x28 .x7 _ .x10 (by decide)).trans hu10)
    have h28_3 : u3.getReg .x28 = BitVec.ofNat 64 (QUART_BUF + 32 * ((pos.val % 4) ^^^ k)) := by
      rw [reg_add_eq u2 .x28 .x10 .x28 (by decide), h10_2, h28_2]
      exact bv_add_ofNat QUART_BUF (32 * ((pos.val % 4) ^^^ k)) (by unfold QUART_BUF; omega)
    have hu3_reg : ∀ r, r ≠ .x28 → u3.getReg r = u.getReg r := fun r h28 =>
      (reg_add_ne u2 .x28 .x10 .x28 r h28).trans
        ((reg_slli_ne u1 .x28 .x28 _ r h28).trans (reg_xori_ne u .x28 .x7 _ r h28))
    have hu3_mem : u3.mem = u.mem :=
      (mem_add u2 _ _ _).trans ((mem_slli u1 _ _ _).trans (mem_xori u _ _ _))
    obtain ⟨m, hm_pc, hm_reg, _, hm_out, hm_run⟩ :=
      copy_hwords_run_all u3 .x21 .x28 (REC_BUF + 16 + 32 * (k - 1))
        (QUART_BUF + 32 * ((pos.val % 4) ^^^ k)) 0 72 16 (pBase + 3)
        (by decide) (by decide) ((hu3_reg .x21 (by decide)).trans hu21) h28_3 pu3
        (by unfold REC_BUF CheckUnpack.REC_BUF; omega) (by unfold QUART_BUF; omega) (by decide) (by decide)
        (by decide) (by decide) (by unfold REC_BUF CheckUnpack.REC_BUF MEM_CAP; omega) (by unfold QUART_BUF MEM_CAP; omega)
        (Or.inr (by unfold QUART_BUF REC_BUF CheckUnpack.REC_BUF; omega)) hf_hw
    let v := execInstrBr m (.ADDI .x21 .x21 (BitVec.ofNat 12 32))
    have pm : m.pc = wordPC (pBase + 35) := by rw [hm_pc]
    have pv : v.pc = wordPC (pBase + 36) := by rw [pc_addi m _ _ _ (pBase + 35) pm]
    have hv21 : v.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16 + 32 * k) := by
      rw [reg_addi_eq m .x21 .x21 _ (by decide), hm_reg .x21 (by decide),
          hu3_reg .x21 (by decide), hu21, se12_ofNat_lt 32 (by omega),
          bv_add_ofNat (REC_BUF + 16 + 32 * (k - 1)) 32 (by unfold REC_BUF CheckUnpack.REC_BUF; omega)]
      congr 1; omega
    refine ⟨v, pv, hv21,
      fun r h21 h28 h31 => (reg_addi_ne m .x21 .x21 _ r h21).trans ((hm_reg r h31).trans (hu3_reg r h28)),
      fun b hb hbd => by
        have hvm : v.mem = m.mem := mem_addi m _ _ _
        have hg : v.getByte (BitVec.ofNat 64 b) = m.getByte (BitVec.ofNat 64 b) := by
          simp [MachineState.getByte, MachineState.getMem, hvm]
        rw [hg, hm_out b hb (by omega)]
        simp [MachineState.getByte, MachineState.getMem, hu3_mem],
      fun f => ?_⟩
    rw [show 36 + f = 1 + (1 + (1 + (32 + (1 + f)))) by omega,
        exec_step_one u u1 _ _ (hf0 u upc) (ord_xori u _ _ _),
        exec_step_one u1 u2 _ _ (hf1 u1 pu1) (ord_slli u1 _ _ _),
        exec_step_one u2 u3 _ _ (hf2 u2 pu2) (ord_add u2 _ _ _),
        hm_run (1 + f),
        exec_step_one m v _ _ (hf35 m pm) (ord_addi m _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]
  have hc0_7 : c0.getReg .x7 = BitVec.ofNat 64 (pos.val % 4) := (hc0_reg .x7 (by decide)).trans hp6_7
  have hc0_10 : c0.getReg .x10 = BitVec.ofNat 64 QUART_BUF := (hc0_reg .x10 (by decide)).trans hp6_10
  have hc0_21 : c0.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16) :=
    (hc0_reg .x21 (by decide)).trans ((hp6_reg .x21 (by decide) (by decide) (by decide)).trans hx21)
  obtain ⟨c1, hc1_pc, hc1_21, hc1_reg, hc1_out, hc1_run⟩ :=
    hslot_step c0 1 381 (Or.inl rfl) (by rw [hc0_pc]) hc0_7 hc0_10 (by simpa using hc0_21)
      (fun w hw => fetch_quartetCopyInstrs 14 (by decide) w (by rw [hw]))
      (fun w hw => fetch_quartetCopyInstrs 15 (by decide) w (by rw [hw]))
      (fun w hw => fetch_quartetCopyInstrs 16 (by decide) w (by rw [hw]))
      (fun j hj w hw => by
        have hf := fetch_quartetCopyInstrs (17 + j) (by omega) w (by rw [hw]; congr 1; omega)
        have aux : ∀ i : Fin 32, quartetCopyInstrs.getD (17 + i.val) .EBREAK =
          (hwordCopySeq .x21 .x28 0 72 16).getD i.val .EBREAK := by decide +kernel
        rwa [aux ⟨j, hj⟩] at hf)
      (fun w hw => fetch_quartetCopyInstrs 49 (by decide) w (by rw [hw]))
  obtain ⟨c2, hc2_pc, hc2_21, hc2_reg, hc2_out, hc2_run⟩ :=
    hslot_step c1 2 417 (Or.inr (Or.inl rfl)) (by rw [hc1_pc])
      ((hc1_reg .x7 (by decide) (by decide) (by decide)).trans hc0_7)
      ((hc1_reg .x10 (by decide) (by decide) (by decide)).trans hc0_10)
      (by simpa using hc1_21)
      (fun w hw => fetch_quartetCopyInstrs 50 (by decide) w (by rw [hw]))
      (fun w hw => fetch_quartetCopyInstrs 51 (by decide) w (by rw [hw]))
      (fun w hw => fetch_quartetCopyInstrs 52 (by decide) w (by rw [hw]))
      (fun j hj w hw => by
        have hf := fetch_quartetCopyInstrs (53 + j) (by omega) w (by rw [hw]; congr 1; omega)
        have aux : ∀ i : Fin 32, quartetCopyInstrs.getD (53 + i.val) .EBREAK =
          (hwordCopySeq .x21 .x28 0 72 16).getD i.val .EBREAK := by decide +kernel
        rwa [aux ⟨j, hj⟩] at hf)
      (fun w hw => fetch_quartetCopyInstrs 85 (by decide) w (by rw [hw]))
  obtain ⟨c3, hc3_pc, hc3_21, hc3_reg, hc3_out, hc3_run⟩ :=
    hslot_step c2 3 453 (Or.inr (Or.inr rfl)) (by rw [hc2_pc])
      ((hc2_reg .x7 (by decide) (by decide) (by decide)).trans ((hc1_reg .x7 (by decide) (by decide) (by decide)).trans hc0_7))
      ((hc2_reg .x10 (by decide) (by decide) (by decide)).trans ((hc1_reg .x10 (by decide) (by decide) (by decide)).trans hc0_10))
      (by simpa using hc2_21)
      (fun w hw => fetch_quartetCopyInstrs 86 (by decide) w (by rw [hw]))
      (fun w hw => fetch_quartetCopyInstrs 87 (by decide) w (by rw [hw]))
      (fun w hw => fetch_quartetCopyInstrs 88 (by decide) w (by rw [hw]))
      (fun j hj w hw => by
        have hf := fetch_quartetCopyInstrs (89 + j) (by omega) w (by rw [hw]; congr 1; omega)
        have aux : ∀ i : Fin 32, quartetCopyInstrs.getD (89 + i.val) .EBREAK =
          (hwordCopySeq .x21 .x28 0 72 16).getD i.val .EBREAK := by decide +kernel
        rwa [aux ⟨j, hj⟩] at hf)
      (fun w hw => fetch_quartetCopyInstrs 121 (by decide) w (by rw [hw]))
  let qPayload : BitVec 1024 := readBuffer c3 (QUART_BUF + 72) 128
  let qReply : Block := oracle.permutation (quartetEncode qPayload)
  -- ch[489..490]: XORI x6, x6, 4; JAL x0, 567
  let q1 := execInstrBr c3 (.XORI .x6 .x6 (BitVec.ofNat 12 4))
  let q2 := execInstrBr q1 (.JAL .x0 (BitVec.ofNat 21 308))
  have pq1 : q1.pc = wordPC 490 := pc_xori c3 _ _ _ 489 (by rw [hc3_pc])
  have pq2 : q2.pc = wordPC 567 := by
    rw [pc_jal_x0 q1, pq1]
    exact se21_pos_at 490 308 567 (by decide) (by decide) (by decide) (by decide)
  have hc3_reg_s : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x21 → r ≠ .x28 → r ≠ .x31 → c3.getReg r = s.getReg r :=
    fun r h7 h10 h21 h28 h31 =>
      (hc3_reg r h21 h28 h31).trans ((hc2_reg r h21 h28 h31).trans
        ((hc1_reg r h21 h28 h31).trans ((hc0_reg r h31).trans (hp6_reg r h7 h10 h28))))
  have hq2_6 : q2.getReg .x6 = BitVec.ofNat 64 (pos.val ^^^ 4) := by
    have hpx_lt : pos.val ^^^ 4 < 2 ^ 24 := Nat.xor_lt_two_pow hpos_lt (by decide)
    rw [getReg_jal_x0 q1, reg_xori_eq c3 .x6 .x6 _ (by decide),
        hc3_reg_s .x6 (by decide) (by decide) (by decide) (by decide) (by decide), hx6,
        se12_ofNat_lt 4 (by omega), bv_xor_ofNat pos.val 4 (by omega) (by decide) (by omega)]
  have hq2_reg_ne : ∀ r, r ≠ .x6 → q2.getReg r = c3.getReg r := fun r h6 =>
    (getReg_jal_x0 q1 _ r).trans (reg_xori_ne c3 .x6 .x6 _ r h6)
  have hq2_mem : q2.mem = c3.mem := (mem_jal_x0 q1 _).trans (mem_xori c3 _ _ _)
  -- Bytes `0..72` of `QUART_BUF` stay zero; `readBuffer c3 QUART_BUF 200 = quartetEncode qPayload`.
  have hqzero3 : ∀ j < 72, c3.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0 := fun j hj => by
    have hb : QUART_BUF + j < 2 ^ 64 := by unfold QUART_BUF; omega
    exact (hc3_out _ hb (Or.inl (by omega))).trans ((hc2_out _ hb (Or.inl (by omega))).trans
      ((hc1_out _ hb (Or.inl (by omega))).trans ((hc0_out _ hb (Or.inl (by omega))).trans
        ((by simp [MachineState.getByte, MachineState.getMem, hp6_mem] : p6.getByte _ = s.getByte _).trans (hqzero j hj)))))
  have hqkey : readBuffer c3 QUART_BUF 200 = quartetEncode qPayload := by
    apply BitVec.eq_of_toNat_eq
    rw [readBuffer_toNat, quartetEncode, TwoPermutationPrototype.Sampling.quartetEncode, BitVec.toNat_append,
        show (0 : BitVec 576).toNat = 0 from rfl, Nat.or_zero, Nat.shiftLeft_eq,
        show (200 : Nat) = 72 + 128 by decide, Finset.sum_range_add]
    have hzsum : (∑ j ∈ Finset.range 72, (c3.getByte (BitVec.ofNat 64 (QUART_BUF + j))).toNat * 2 ^ (8 * j)) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hqzero3 j (Finset.mem_range.mp hj)]; simp
    rw [hzsum, Nat.zero_add]
    change _ = qPayload.toNat * 2 ^ 576
    rw [show qPayload.toNat = _ from readBuffer_toNat c3 (QUART_BUF + 72) 128, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [show QUART_BUF + (72 + j) = QUART_BUF + 72 + j by omega,
        show 8 * (72 + j) = 8 * j + 576 by omega, Nat.pow_add]; ring
  -- Slot `pos % 4` in `qPayload` equals `leafDigest`
  have hslot_eq : qPayload.extractLsb' (256 * (pos.val % 4)) 256 = leafDigest := by
    have hrb_eq : readBuf32 c3 (QUART_BUF + 72 + 32 * (pos.val % 4)) = leafDigest := by
      have hc3_c0 : readBuf32 c3 (QUART_BUF + 72 + 32 * (pos.val % 4)) =
          readBuf32 c0 (QUART_BUF + 72 + 32 * (pos.val % 4)) :=
        readBuffer_eq_of_bytes c3 c0 _ _ 32 fun j hj => by
          have hb : QUART_BUF + 72 + 32 * (pos.val % 4) + j < 2 ^ 64 := by unfold QUART_BUF; omega
          have hd : ∀ k, (k = 1 ∨ k = 2 ∨ k = 3) →
              QUART_BUF + 72 + 32 * (pos.val % 4) + j < QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) ∨
              QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) + 32 ≤ QUART_BUF + 72 + 32 * (pos.val % 4) + j :=
            fun k hk => by
              have aux : ∀ a < 4, ∀ k, (k = 1 ∨ k = 2 ∨ k = 3) → ∀ j < 32,
                  QUART_BUF + 72 + 32 * a + j < QUART_BUF + 72 + 32 * (a ^^^ k) ∨
                  QUART_BUF + 72 + 32 * (a ^^^ k) + 32 ≤ QUART_BUF + 72 + 32 * a + j := by
                intro a ha k hk j hj
                have hne : a ≠ a ^^^ k := by
                  rcases hk with rfl|rfl|rfl <;> interval_cases a <;> decide
                omega
              exact aux (pos.val % 4) (Nat.mod_lt _ (by decide)) k hk j hj
          exact (hc3_out _ hb (hd 3 (Or.inr (Or.inr rfl)))).trans
            ((hc2_out _ hb (hd 2 (Or.inr (Or.inl rfl)))).trans (hc1_out _ hb (hd 1 (Or.inl rfl))))
      rw [hc3_c0, ← hleaf]
      apply readBuffer_eq_of_bytes; intro j hj
      have hin := hc0_in j hj
      rw [show QUART_BUF + 32 * (pos.val % 4) + 72 + j = QUART_BUF + 72 + 32 * (pos.val % 4) + j by omega] at hin
      exact hin.trans (by simp [MachineState.getByte, MachineState.getMem, hp6_mem])
    rw [← hrb_eq]
    apply BitVec.eq_of_toNat_eq
    unfold qPayload readBuf32
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, readBuffer_toNat, readBuffer_toNat]
    have hsplit : ∀ k (hk : k ≤ 128),
        (∑ j ∈ Finset.range 128, (c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + j))).toNat * 2 ^ (8 * j)) =
        (∑ j ∈ Finset.range k, (c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + j))).toNat * 2 ^ (8 * j)) +
        2 ^ (8 * k) * (∑ j ∈ Finset.range (128 - k), (c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + k + j))).toNat * 2 ^ (8 * j)) := by
      intro k hk
      rw [Finset.mul_sum, show (128 : Nat) = k + (128 - k) by omega, Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr (congrArg Finset.range (by omega)); intro j _
      rw [show QUART_BUF + 72 + (k + j) = QUART_BUF + 72 + k + j by omega,
          show 8 * (k + j) = 8 * k + 8 * j by omega, Nat.pow_add]; ring
    rw [hsplit (32 * (pos.val % 4)) (by omega),
        show 8 * (32 * (pos.val % 4)) = 256 * (pos.val % 4) by omega,
        Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ (256 * (pos.val % 4))),
        Nat.div_eq_of_lt (by rw [show 256 * (pos.val % 4) = 8 * (32 * (pos.val % 4)) by omega]
                             exact sum_range_bytes_lt (fun j => c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + j))) _),
        Nat.zero_add,
        show 128 - 32 * (pos.val % 4) = 32 + (96 - 32 * (pos.val % 4)) by omega,
        Finset.sum_range_add]
    have hdiv32 : (∑ j ∈ Finset.range (96 - 32 * (pos.val % 4)),
        (c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + 32 * (pos.val % 4) + (32 + j)))).toNat * 2 ^ (8 * (32 + j))) =
        2 ^ 256 * (∑ j ∈ Finset.range (96 - 32 * (pos.val % 4)),
          (c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + 32 * (pos.val % 4) + (32 + j)))).toNat * 2 ^ (8 * j)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [show 8 * (32 + j) = 256 + 8 * j by omega, Nat.pow_add]; ring
    rw [hdiv32, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (sum_range_bytes_lt (fun j => c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + 32 * (pos.val % 4) + j))) 32)]
  -- Byte frame of `c3` back to `s`: outside `[QUART_BUF, QUART_BUF + 200)` unchanged.
  have hx_lt4 : ∀ k, (k = 1 ∨ k = 2 ∨ k = 3) → (pos.val % 4) ^^^ k < 4 := by
    have aux : ∀ a < 4, ∀ k, (k = 1 ∨ k = 2 ∨ k = 3) → a ^^^ k < 4 := by
      intro a ha k hk; rcases hk with rfl|rfl|rfl <;> interval_cases a <;> decide
    exact fun k hk => aux (pos.val % 4) (Nat.mod_lt _ (by decide)) k hk
  have hc3_frame : ∀ b < 2 ^ 64, (b < QUART_BUF ∨ QUART_BUF + 200 ≤ b) →
      c3.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b) := fun b hb hbd =>
    (hc3_out b hb (by have := hx_lt4 3 (Or.inr (Or.inr rfl)); omega)).trans
      ((hc2_out b hb (by have := hx_lt4 2 (Or.inr (Or.inl rfl)); omega)).trans
        ((hc1_out b hb (by have := hx_lt4 1 (Or.inl rfl); omega)).trans
          ((hc0_out b hb (by omega)).trans
            (by simp [MachineState.getByte, MachineState.getMem, hp6_mem]))))
  -- ch[567..568]: ANDI x28, x6, 4; ADDI x12, x23, 0 (`126` steps total from `367` to `569`)
  let u1 := execInstrBr q2 (.ANDI .x28 .x6 (BitVec.ofNat 12 4))
  let u2 := execInstrBr u1 (.ADDI .x12 .x23 (BitVec.ofNat 12 0))
  let u3 := execInstrBr u2 (.BNE .x28 .x0 (BitVec.ofNat 13 8))
  have pu1 : u1.pc = wordPC 568 := pc_andi q2 _ _ _ 567 pq2
  have pu2 : u2.pc = wordPC 569 := pc_addi u1 _ _ _ 568 pu1
  have h28_u1 : u1.getReg .x28 = BitVec.ofNat 64 ((pos.val ^^^ 4) &&& 4) := by
    have hpx_lt : pos.val ^^^ 4 < 2 ^ 24 := Nat.xor_lt_two_pow hpos_lt (by decide)
    rw [reg_andi_eq q2 .x28 .x6 _ (by decide), hq2_6, se12_ofNat_lt 4 (by omega),
        bv_and_ofNat (pos.val ^^^ 4) 4 (by omega) (by decide)]
  have hu2_reg_ne : ∀ r, r ≠ .x12 → r ≠ .x28 → u2.getReg r = q2.getReg r := fun r h12 h28 =>
    (reg_addi_ne u1 .x12 .x23 _ r h12).trans (reg_andi_ne q2 .x28 .x6 _ r h28)
  have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 ((pos.val ^^^ 4) &&& 4) :=
    (reg_addi_ne u1 .x12 .x23 _ .x28 (by decide)).trans h28_u1
  have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 OUT_BUF := by
    rw [reg_addi_eq u1 .x12 .x23 _ (by decide), reg_andi_ne q2 .x28 .x6 _ .x23 (by decide),
        hq2_reg_ne .x23 (by decide),
        hc3_reg_s .x23 (by decide) (by decide) (by decide) (by decide) (by decide),
        hx23, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hu2_5 : u2.getReg .x5 = 0 :=
    (hu2_reg_ne .x5 (by decide) (by decide)).trans ((hq2_reg_ne .x5 (by decide)).trans
      ((hc3_reg_s .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5))
  have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 (pos.val ^^^ 4) :=
    (hu2_reg_ne .x6 (by decide) (by decide)).trans hq2_6
  have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 QUART_BUF :=
    (hu2_reg_ne .x10 (by decide) (by decide)).trans ((hq2_reg_ne .x10 (by decide)).trans
      ((hc3_reg .x10 (by decide) (by decide) (by decide)).trans
        ((hc2_reg .x10 (by decide) (by decide) (by decide)).trans
          ((hc1_reg .x10 (by decide) (by decide) (by decide)).trans hc0_10))))
  have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 200 :=
    (hu2_reg_ne .x11 (by decide) (by decide)).trans ((hq2_reg_ne .x11 (by decide)).trans
      ((hc3_reg_s .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11))
  have hu2_13 : u2.getReg .x13 = 1 :=
    (hu2_reg_ne .x13 (by decide) (by decide)).trans ((hq2_reg_ne .x13 (by decide)).trans
      ((hc3_reg_s .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13))
  have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 QUART_BASE :=
    (hu2_reg_ne .x20 (by decide) (by decide)).trans ((hq2_reg_ne .x20 (by decide)).trans
      ((hc3_reg_s .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20))
  have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112) := by
    rw [hu2_reg_ne .x21 (by decide) (by decide), hq2_reg_ne .x21 (by decide), hc3_21]
  have hu2_23 : u2.getReg .x23 = BitVec.ofNat 64 OUT_BUF :=
    (hu2_reg_ne .x23 (by decide) (by decide)).trans ((hq2_reg_ne .x23 (by decide)).trans
      ((hc3_reg_s .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx23))
  have hu2_mem : u2.mem = c3.mem := (mem_addi u1 _ _ _).trans ((mem_andi q2 _ _ _).trans hq2_mem)
  have hrun_pre : ∀ f : Nat, execute cimg (126 + f) s false =
      (do let z ← execute cimg f u2 false; pure (z.charge 126 0)) := fun f => by
    rw [show 126 + f = 1 + (1 + (1 + (1 + (1 + (1 + (8 + (36 + (36 + (36 + (1 + (1 + (1 + (1 + f))))))))))))) by omega,
        exec_step_one s p1 _ _ (fetch_quartetCopyInstrs 0 (by decide) s (by rw [hpc])) (ord_lui s _ _),
        exec_step_one p1 p2 _ _ (fetch_quartetCopyInstrs 1 (by decide) p1 (by rw [pp1])) (ord_addi p1 _ _ _),
        exec_step_one p2 p3 _ _ (fetch_quartetCopyInstrs 2 (by decide) p2 (by rw [pp2])) (ord_andi p2 _ _ _),
        exec_step_one p3 p4 _ _ (fetch_quartetCopyInstrs 3 (by decide) p3 (by rw [pp3])) (ord_xori p3 _ _ _),
        exec_step_one p4 p5 _ _ (fetch_quartetCopyInstrs 4 (by decide) p4 (by rw [pp4])) (ord_slli p4 _ _ _),
        exec_step_one p5 p6 _ _ (fetch_quartetCopyInstrs 5 (by decide) p5 (by rw [pp5])) (ord_add p5 _ _ _),
        hc0_run, hc1_run, hc2_run, hc3_run,
        exec_step_one c3 q1 _ _ (fetch_quartetCopyInstrs 122 (by decide) c3 (by rw [hc3_pc])) (ord_xori c3 _ _ _),
        exec_step_one q1 q2 _ _ (fetch_quartetCopyInstrs 123 (by decide) q1 (by rw [pq1])) (ord_jal q1 _ _),
        exec_step_one q2 u1 _ _ (fetch_quartetTailInstrs 0 (by decide) q2 (by rw [pq2])) (ord_andi q2 _ _ _),
        exec_step_one u1 u2 _ _ (fetch_quartetTailInstrs 1 (by decide) u1 (by rw [pu1])) (ord_addi u1 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  -- Shared exit tail `ch[571..572]` + `ch[491..493]` (`5` steps, `12` cycles, `1` perm call)
  have htail_exit : ∀ (ec : MachineState) (dst : Nat),
      dst = (if pos.val / 4 % 2 = 0 then OUT_BUF else 12120) →
      ec.pc = wordPC 571 →
      ec.getReg .x5 = 0 → ec.getReg .x6 = BitVec.ofNat 64 (pos.val ^^^ 4) →
      ec.getReg .x10 = BitVec.ofNat 64 QUART_BUF → ec.getReg .x11 = BitVec.ofNat 64 200 →
      ec.getReg .x12 = BitVec.ofNat 64 dst → ec.getReg .x13 = 1 →
      ec.getReg .x20 = BitVec.ofNat 64 QUART_BASE → ec.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112) →
      ec.mem = c3.mem →
      let w := writeBits ec (BitVec.ofNat 64 dst) qReply
      let e1 := execInstrBr w (.JAL .x0 (BitVec.ofNat 21 2096828))
      let e2 := execInstrBr e1 (.SRLI .x6 .x6 (BitVec.ofNat 6 2))
      let e3 := execInstrBr e2 (.ADD .x6 .x6 .x20)
      let t := execInstrBr e3 (.JAL .x0 (BitVec.ofNat 21 2095420))
      t.pc = wordPC 60 ∧
      t.getReg .x6 = BitVec.ofNat 64 (QUART_BASE + (pos.val / 4 ^^^ 1)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112) ∧
      readBuf32 t OUT_BUF = quartetNode (pos.val / 4) qReply ∧
      (∀ j < 72, t.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) ∧
      (∀ r, r ≠ .x6 → t.getReg r = ec.getReg r) ∧
      (∀ b < 2 ^ 64, (b < 12120 ∨ QUART_BUF + 200 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat,
        let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
        checkEvaluation oracle (recordRows (execute cimg (5 + f) ec false)) =
          ((rest.1.1.charge 12 1, PublicRow.permutation (quartetEncode qPayload) qReply :: rest.1.2), 1 + rest.2)) := by
    intro ec dst hdst epc ec5 ec6 ec10 ec11 ec12 ec13 ec20 ec21 ecmem
    let w := writeBits ec (BitVec.ofNat 64 dst) qReply
    let e1 := execInstrBr w (.JAL .x0 (BitVec.ofNat 21 2096828))
    let e2 := execInstrBr e1 (.SRLI .x6 .x6 (BitVec.ofNat 6 2))
    let e3 := execInstrBr e2 (.ADD .x6 .x6 .x20)
    let t := execInstrBr e3 (.JAL .x0 (BitVec.ofNat 21 2095420))
    have pw : w.pc = wordPC 572 := by dsimp only [w]; rw [writeBits_pc, epc]; rfl
    have pe1 : e1.pc = wordPC 491 := by
      rw [pc_jal_x0 w, pw]
      exact se21_neg_at 572 324 491 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    have pe2 : e2.pc = wordPC 492 := pc_srli e1 _ _ _ 491 pe1
    have pe3 : e3.pc = wordPC 493 := pc_add_reg e2 _ _ _ 492 pe2
    have pt : t.pc = wordPC 60 := by
      rw [pc_jal_x0 e3, pe3]
      exact se21_neg_at 493 1732 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    have h6_t : t.getReg .x6 = BitVec.ofNat 64 (QUART_BASE + (pos.val / 4 ^^^ 1)) := by
      have h6_e2 : e2.getReg .x6 = BitVec.ofNat 64 (pos.val / 4 ^^^ 1) := by
        have hpx_lt : pos.val ^^^ 4 < 2 ^ 24 := Nat.xor_lt_two_pow hpos_lt (by decide)
        rw [reg_srli_eq e1 .x6 .x6 _ (by decide), getReg_jal_x0 w, CheckRec.writeBits_getReg ec _ qReply .x6,
            ec6, show (BitVec.ofNat 6 2).toNat = 2 from rfl, bv_shr_ofNat (pos.val ^^^ 4) 2 (by omega)]
        congr 1; apply Nat.eq_of_testBit_eq; intro i
        rw [show (4 : Nat) = 2 ^ 2 by decide, Nat.testBit_div_two_pow,
            Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two_pow,
            Nat.testBit_two_pow,
            show (1 : Nat) = 2 ^ 0 by decide, Nat.testBit_two_pow]
        simp [show (2 = i + 2) ↔ (0 = i) by omega]; exact eq_comm
      have h20_e2 : e2.getReg .x20 = BitVec.ofNat 64 QUART_BASE :=
        (reg_srli_ne e1 .x6 .x6 _ .x20 (by decide)).trans
          ((getReg_jal_x0 w _ .x20).trans ((CheckRec.writeBits_getReg ec _ qReply .x20).trans ec20))
      have hd4x_lt : pos.val / 4 ^^^ 1 < 2 ^ 22 := Nat.xor_lt_two_pow (by omega) (by decide)
      rw [getReg_jal_x0 e3, reg_add_eq e2 .x6 .x6 .x20 (by decide), h6_e2, h20_e2,
          bv_add_ofNat (pos.val / 4 ^^^ 1) QUART_BASE (by unfold QUART_BASE; omega)]
      congr 1; exact Nat.add_comm _ _
    have ht_reg : ∀ r, r ≠ .x6 → t.getReg r = ec.getReg r := fun r hr =>
      (getReg_jal_x0 e3 _ r).trans
        ((reg_add_ne e2 .x6 .x6 .x20 r hr).trans
          ((reg_srli_ne e1 .x6 .x6 _ r hr).trans
            ((getReg_jal_x0 w _ r).trans (CheckRec.writeBits_getReg ec _ qReply r))))
    have htm : t.mem = w.mem :=
      (mem_jal_x0 e3 _).trans ((mem_add e2 _ _ _).trans ((mem_srli e1 _ _ _).trans (mem_jal_x0 w _)))
    have hdst_al : dst % 8 = 0 := by rw [hdst]; split <;> norm_num [OUT_BUF, CheckHard.OUT_BUF]
    have hdst_fit : dst + 200 ≤ MEM_CAP := by rw [hdst]; split <;> norm_num [OUT_BUF, CheckHard.OUT_BUF, MEM_CAP]
    have hdst_u64 : dst + (PERMUTATION_WIDTH + 7) / 8 ≤ 2 ^ 64 := by
      rw [hdst]; split <;> norm_num [OUT_BUF, CheckHard.OUT_BUF, PERMUTATION_WIDTH]
    have hkey_ec : readBuffer ec QUART_BUF 200 = quartetEncode qPayload :=
      (readBuffer_eq_of_bytes ec c3 _ _ 200 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ecmem])).trans hqkey
    have hout_t : readBuf32 t OUT_BUF = quartetNode (pos.val / 4) qReply := by
      have htw : readBuf32 t OUT_BUF = readBuffer w OUT_BUF 32 :=
        readBuffer_congr t w OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, htm])
      rw [htw]; unfold quartetNode TwoPermutationPrototype.Sampling.quartetNode
      by_cases he : pos.val / 4 % 2 = 0
      · have hd' : dst = OUT_BUF := by rw [hdst, if_pos he]
        rw [if_pos he]
        dsimp only [w]
        rw [hd',
            show readBuffer (writeBits ec (BitVec.ofNat 64 OUT_BUF) qReply) OUT_BUF 32 =
              readBuffer (writeBits ec (BitVec.ofNat 64 OUT_BUF) qReply) (OUT_BUF + 0) 32 by congr 1,
            writeBits_readBuffer_extract ec OUT_BUF 0 32 qReply (by norm_num [OUT_BUF, CheckHard.OUT_BUF, PERMUTATION_WIDTH]) (by decide)]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]
      · have hd' : dst = 12120 := by rw [hdst, if_neg he]
        rw [if_neg he]
        dsimp only [w]
        rw [hd',
            show readBuffer (writeBits ec (BitVec.ofNat 64 12120) qReply) OUT_BUF 32 =
              readBuffer (writeBits ec (BitVec.ofNat 64 12120) qReply) (12120 + 168) 32 by congr 1,
            writeBits_readBuffer_extract ec 12120 168 32 qReply (by norm_num [PERMUTATION_WIDTH]) (by decide)]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    refine ⟨pt, h6_t, (ht_reg .x21 (by decide)).trans ec21, hout_t,
      fun j hj => by
        have hgb : t.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = w.getByte (BitVec.ofNat 64 (QUART_BUF + j)) := by
          simp [MachineState.getByte, MachineState.getMem, htm]
        rw [hgb, writeBits_getByte_lt ec dst qReply (QUART_BUF + j) hdst_u64 (by unfold QUART_BUF; omega),
            if_neg (by rw [hdst]; split <;> (norm_num [OUT_BUF, CheckHard.OUT_BUF, QUART_BUF, PERMUTATION_WIDTH]; omega))]
        exact (by simp [MachineState.getByte, MachineState.getMem, ecmem] : ec.getByte _ = c3.getByte _).trans (hqzero3 j hj),
      ht_reg,
      fun b hb hbd => by
        have hgb : t.getByte (BitVec.ofNat 64 b) = w.getByte (BitVec.ofNat 64 b) := by
          simp [MachineState.getByte, MachineState.getMem, htm]
        rw [hgb, writeBits_getByte_lt ec dst qReply b hdst_u64 hb,
            if_neg (by rw [hdst]; split <;> (norm_num [OUT_BUF, CheckHard.OUT_BUF, QUART_BUF, PERMUTATION_WIDTH] at hbd ⊢; omega))]
        exact (by simp [MachineState.getByte, MachineState.getMem, ecmem] : ec.getByte _ = c3.getByte _).trans
          (hc3_frame b hb (by unfold QUART_BUF at hbd ⊢; omega)),
      fun f => ?_⟩
    rw [show 5 + f = 1 + (1 + (1 + (1 + (1 + f)))) by omega,
        eval_record_perm_ecall oracle ec _ QUART_BUF dst
          (fetch_quartetTailInstrs 4 (by decide) ec (by rw [epc]))
          ec5 ec10 ec11 ec12 ec13 (by unfold QUART_BUF; decide) (by unfold QUART_BUF MEM_CAP; norm_num) hdst_al hdst_fit,
        hkey_ec,
        eval_record_step_one oracle w e1 _ _ (fetch_quartetTailInstrs 5 (by decide) w (by rw [pw])) (ord_jal w _ _),
        eval_record_step_one oracle e1 e2 _ _ (fetch_quartetCopyInstrs 124 (by decide) e1 (by rw [pe1])) (ord_srli e1 _ _ _),
        eval_record_step_one oracle e2 e3 _ _ (fetch_quartetCopyInstrs 125 (by decide) e2 (by rw [pe2])) (ord_add e2 _ _ _),
        eval_record_step_one oracle e3 t _ _ (fetch_quartetCopyInstrs 126 (by decide) e3 (by rw [pe3])) (ord_jal e3 _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge, PERMUTATION_CYCLES, List.cons_append,
        show instructionCycles (.base (quartetTailInstrs.getD 5 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (quartetCopyInstrs.getD 124 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (quartetCopyInstrs.getD 125 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (quartetCopyInstrs.getD 126 .EBREAK)) = 1 by decide +kernel]
      exact Prod.ext (Prod.ext (by simp only [Execution.charge]; congr 1 <;> omega) rfl) (by omega)
  have hf569 := fetch_quartetTailInstrs 2 (by decide) u2 (by rw [pu2])
  have hbit_eq : ∀ (n : Nat), (n ^^^ 4) &&& 4 = if n / 4 % 2 = 0 then 4 else 0 := fun n => by
    have hm : ((n ^^^ 4) &&& 4) = ((n % 8) ^^^ 4) &&& 4 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
          show (4 : Nat) = 2 ^ 2 by decide, Nat.testBit_two_pow]
      by_cases hi : i = 2
      · subst hi; rw [show (8 : Nat) = 2 ^ 3 by decide, Nat.testBit_mod_two_pow]; rfl
      · rw [decide_eq_false (Ne.symm hi)]; simp
    rw [hm, show n / 4 % 2 = (n % 8) / 4 by omega]
    have hlt8 : n % 8 < 8 := Nat.mod_lt n (by decide)
    interval_cases (n % 8) <;> decide
  by_cases he : pos.val / 4 % 2 = 0
  · -- Even `q`: `(pos ^^^ 4) &&& 4 = 4 ≠ 0`, `BNE` taken -> `571`, `132` steps / `139` cycles.
    have hbit : (pos.val ^^^ 4) &&& 4 = 4 := by rw [hbit_eq, if_pos he]
    have hne : u2.getReg .x28 ≠ u2.getReg .x0 := by
      rw [hu2_28, hbit, getReg_x0]; intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat] at ht; change 4 % 2 ^ 64 = 0 at ht; omega
    have hu3_eq : u3 = u2.setPC (u2.pc + signExtend13 (BitVec.ofNat 13 8)) := bne_taken_eq u2 .x28 .x0 _ hne
    have pu3 : u3.pc = wordPC 571 := by
      rw [hu3_eq, pc_setPC, pu2, se13_ofNat_lt 8 (by omega)]; rfl
    have htail := htail_exit u3 OUT_BUF (by rw [if_pos he]) pu3
      (by rw [hu3_eq, getReg_pc4, hu2_5]) (by rw [hu3_eq, getReg_pc4, hu2_6])
      (by rw [hu3_eq, getReg_pc4, hu2_10]) (by rw [hu3_eq, getReg_pc4, hu2_11])
      (by rw [hu3_eq, getReg_pc4, hu2_12]) (by rw [hu3_eq, getReg_pc4, hu2_13])
      (by rw [hu3_eq, getReg_pc4, hu2_20]) (by rw [hu3_eq, getReg_pc4, hu2_21])
      (by rw [hu3_eq, mem_setPC, hu2_mem])
    refine ⟨_, qPayload, qReply, 132, 139, htail.1, htail.2.1, htail.2.2.1, hslot_eq,
      htail.2.2.2.1, htail.2.2.2.2.1, by decide, by decide,
      fun r h6 h7 h10 h11 h12 h13 h21 h28 h31 =>
        (htail.2.2.2.2.2.1 r h6).trans (by
          rw [hu3_eq, getReg_pc4, hu2_reg_ne r h12 h28, hq2_reg_ne r h6]
          exact hc3_reg_s r h7 h10 h21 h28 h31),
      htail.2.2.2.2.2.2.1,
      fun f => ?_⟩
    rw [show 132 + f = 126 + (1 + (5 + f)) by omega,
        eval_record_exec_bind oracle s u2 126 0 126 hrun_pre,
        eval_record_step_one oracle u2 u3 _ _ hf569 (ord_bne u2 _ _ _),
        htail.2.2.2.2.2.2.2 f]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f _ false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge, show instructionCycles (.base (quartetTailInstrs.getD 2 .EBREAK)) = 1 by decide +kernel]
      exact Prod.ext (Prod.ext (by simp only [Nat.zero_add, ← Nat.add_assoc]) rfl) rfl
  · -- Odd `q`: `(pos ^^^ 4) &&& 4 = 0`, `BNE` not taken -> `570: x12 = 12120` -> `571`, `133` steps / `140` cycles.
    have hbit : (pos.val ^^^ 4) &&& 4 = 0 := by rw [hbit_eq, if_neg he]
    have heq : u2.getReg .x28 = u2.getReg .x0 := by
      rw [hu2_28, hbit, getReg_x0]; rfl
    have hu3_eq : u3 = u2.setPC (u2.pc + 4) := bne_not_eq u2 .x28 .x0 _ heq
    have pu3 : u3.pc = wordPC 570 := by rw [hu3_eq, pc_setPC, pu2, wordPC_add4]
    let u4 := execInstrBr u3 (.ADDI .x12 .x23 (BitVec.ofNat 12 3928))
    have pu4 : u4.pc = wordPC 571 := pc_addi u3 _ _ _ 570 pu3
    have hu4_12 : u4.getReg .x12 = BitVec.ofNat 64 12120 := by
      rw [reg_addi_eq u3 .x12 .x23 _ (by decide), hu3_eq, getReg_pc4, hu2_23,
          bv_sub_ofNat OUT_BUF 168 (by unfold OUT_BUF CheckHard.OUT_BUF; decide) (by unfold OUT_BUF CheckHard.OUT_BUF; norm_num) (by decide) (by decide)]
      rfl
    have htail := htail_exit u4 12120 (by rw [if_neg he]) pu4
      ((reg_addi_ne u3 .x12 .x23 _ .x5 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_5]))
      ((reg_addi_ne u3 .x12 .x23 _ .x6 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_6]))
      ((reg_addi_ne u3 .x12 .x23 _ .x10 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_10]))
      ((reg_addi_ne u3 .x12 .x23 _ .x11 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_11]))
      hu4_12
      ((reg_addi_ne u3 .x12 .x23 _ .x13 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_13]))
      ((reg_addi_ne u3 .x12 .x23 _ .x20 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_20]))
      ((reg_addi_ne u3 .x12 .x23 _ .x21 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_21]))
      ((mem_addi u3 _ _ _).trans (by rw [hu3_eq, mem_setPC, hu2_mem]))
    refine ⟨_, qPayload, qReply, 133, 140, htail.1, htail.2.1, htail.2.2.1, hslot_eq,
      htail.2.2.2.1, htail.2.2.2.2.1, by decide, by decide,
      fun r h6 h7 h10 h11 h12 h13 h21 h28 h31 =>
        (htail.2.2.2.2.2.1 r h6).trans ((reg_addi_ne u3 .x12 .x23 _ r h12).trans (by
          rw [hu3_eq, getReg_pc4, hu2_reg_ne r h12 h28, hq2_reg_ne r h6]
          exact hc3_reg_s r h7 h10 h21 h28 h31)),
      htail.2.2.2.2.2.2.1,
      fun f => ?_⟩
    rw [show 133 + f = 126 + (1 + (1 + (5 + f))) by omega,
        eval_record_exec_bind oracle s u2 126 0 126 hrun_pre,
        eval_record_step_one oracle u2 u3 _ _ hf569 (ord_bne u2 _ _ _),
        eval_record_step_one oracle u3 u4 _ _ (fetch_quartetTailInstrs 3 (by decide) u3 (by rw [pu3])) (ord_addi u3 _ _ _),
        htail.2.2.2.2.2.2.2 f]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f _ false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge,
        show instructionCycles (.base (quartetTailInstrs.getD 2 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (quartetTailInstrs.getD 3 .EBREAK)) = 1 by decide +kernel]
      exact Prod.ext (Prod.ext (by simp only [Nat.zero_add, ← Nat.add_assoc]) rfl) rfl

/-! ### Section 4: `pair_copy_high_run`, `pair_copy_low_run`, dispatch helpers, and `level_step_run` -/

/-- `ch[148..231]` (`x29 ∈ {13, 14}`): copies full 32B child + full 32B sibling into `PAIR_BUF`,
sets `x30 = 32`, lands at `wordPC 232` in `44` (odd) or `43` (even) steps. -/
theorem pair_copy_high_run (s : MachineState) (node sibSrc : Nat)
    (hpc : s.pc = wordPC 148)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 node)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sibSrc)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hsib_al : sibSrc % 2 = 0) (hsib_lo : PAIR_BUF + 64 ≤ sibSrc) (hsib_fit : sibSrc + 32 ≤ MEM_CAP)
    (hnode : node < 2 ^ 64) :
    ∃ (t : MachineState) (steps : Nat),
      t.pc = wordPC 232 ∧
      t.getReg .x30 = BitVec.ofNat 64 32 ∧
      readBuf64 t PAIR_BUF = pathPair node (readBuf32 s OUT_BUF) (readBuf32 s sibSrc) ∧
      steps ≤ 44 ∧
      (∀ r, r ≠ .x7 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < PAIR_BUF ∨ PAIR_BUF + 64 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat, execute cimg (steps + f) s false =
        (do let z ← execute cimg f t false; pure (z.charge steps 0))) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  let a1 := execInstrBr s (.ADDI .x30 .x0 (BitVec.ofNat 12 32))
  let a2 := execInstrBr a1 (.ANDI .x7 .x6 (BitVec.ofNat 12 1))
  let a3 := execInstrBr a2 (.BEQ .x7 .x0 (BitVec.ofNat 13 168))
  have pa1 : a1.pc = wordPC 149 := pc_addi s _ _ _ 148 hpc
  have pa2 : a2.pc = wordPC 150 := pc_andi a1 _ _ _ 149 pa1
  have h2_30 : a2.getReg .x30 = BitVec.ofNat 64 32 := by
    rw [reg_andi_ne a1 .x7 .x6 _ .x30 (by decide), reg_addi_eq s .x30 .x0 _ (by decide),
        getReg_x0, se12_ofNat_lt 32 (by omega)]; rfl
  have h2_7 : a2.getReg .x7 = BitVec.ofNat 64 (node % 2) := by
    rw [reg_andi_eq a1 .x7 .x6 _ (by decide), reg_addi_ne s .x30 .x0 _ .x6 (by decide), hx6,
        se12_ofNat_lt 1 (by omega), bv_and_ofNat node 1 hnode (by decide)]
    congr 1; exact Nat.and_two_pow_sub_one_eq_mod node 1
  have h2_reg : ∀ r, r ≠ .x7 → r ≠ .x30 → a2.getReg r = s.getReg r := fun r h7 h30 =>
    (reg_andi_ne a1 .x7 .x6 _ r h7).trans (reg_addi_ne s .x30 .x0 _ r h30)
  have h2_mem : a2.mem = s.mem := (mem_andi a1 _ _ _).trans (mem_addi s _ _ _)
  by_cases he : node % 2 = 0
  · -- Even: `BEQ` taken -> `192`, copy 4 dw `OUT_BUF -> PAIR_BUF+0`, 16 hw `sibSrc -> PAIR_BUF+32`, falls into `232`.
    have heq : a2.getReg .x7 = a2.getReg .x0 := by rw [h2_7, he, getReg_x0]; rfl
    have ha3_eq : a3 = a2.setPC (a2.pc + signExtend13 (BitVec.ofNat 13 168)) := beq_taken_eq a2 .x7 .x0 _ heq
    have pa3 : a3.pc = wordPC 192 := by
      rw [ha3_eq, pc_setPC, pa2, se13_ofNat_lt 168 (by omega)]; rfl
    have hfd : ∀ j < 8, ∀ u : MachineState, u.pc = wordPC (192 + j) →
        fetch cimg u = some (.base ((dwordCopySeq .x23 .x24 0 0 4).getD j .EBREAK)) := fun j hj u hu => by
      have hf := fetch_levelHighInstrs (44 + j) (by omega) u (by rw [hu]; congr 1; omega)
      have aux : ∀ k : Fin 8, levelHighInstrs.getD (44 + k.val) .EBREAK = (dwordCopySeq .x23 .x24 0 0 4).getD k.val .EBREAK := by
        decide +kernel
      rwa [aux ⟨j, hj⟩] at hf
    obtain ⟨b, hb_pc, hb_reg, hb_in, hb_out, hb_run⟩ :=
      copy_dwords_run_all a3 .x23 .x24 OUT_BUF PAIR_BUF 0 0 4 192
        (by decide) (by decide) (by rw [ha3_eq, getReg_pc4, h2_reg .x23 (by decide) (by decide), hx23])
        (by rw [ha3_eq, getReg_pc4, h2_reg .x24 (by decide) (by decide), hx24]) pa3
        (by unfold OUT_BUF CheckHard.OUT_BUF; decide) (by unfold PAIR_BUF CheckHard.PAIR_BUF; decide) (by decide) (by decide)
        (by decide) (by decide) (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num) (by unfold PAIR_BUF CheckHard.PAIR_BUF MEM_CAP; norm_num)
        (Or.inl (by unfold OUT_BUF CheckHard.OUT_BUF PAIR_BUF CheckHard.PAIR_BUF; norm_num)) hfd
    have hfh : ∀ j < 32, ∀ u : MachineState, u.pc = wordPC (200 + j) →
        fetch cimg u = some (.base ((hwordCopySeq .x21 .x24 0 32 16).getD j .EBREAK)) := fun j hj u hu => by
      have hf := fetch_levelHighInstrs (52 + j) (by omega) u (by rw [hu]; congr 1; omega)
      have aux : ∀ k : Fin 32, levelHighInstrs.getD (52 + k.val) .EBREAK = (hwordCopySeq .x21 .x24 0 32 16).getD k.val .EBREAK := by
        decide +kernel
      rwa [aux ⟨j, hj⟩] at hf
    obtain ⟨t, ht_pc, ht_reg, ht_in, ht_out, ht_run⟩ :=
      copy_hwords_run_all b .x21 .x24 sibSrc PAIR_BUF 0 32 16 200
        (by decide) (by decide) ((hb_reg .x21 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_reg .x21 (by decide) (by decide), hx21]))
        ((hb_reg .x24 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_reg .x24 (by decide) (by decide), hx24]))
        (by rw [hb_pc]) hsib_al (by unfold PAIR_BUF CheckHard.PAIR_BUF; decide) (by decide) (by decide)
        (by decide) (by decide) (by omega) (by unfold PAIR_BUF CheckHard.PAIR_BUF MEM_CAP; norm_num)
        (Or.inr (by omega)) hfh
    have ht_ch : readBuf32 t PAIR_BUF = readBuf32 s OUT_BUF :=
      readBuffer_eq_of_bytes t s _ _ 32 fun j hj =>
        (ht_out (PAIR_BUF + j) (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega) (Or.inl (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega))).trans
          ((hb_in j hj).trans (by rw [ha3_eq]; simp [MachineState.getByte, MachineState.getMem, mem_setPC, h2_mem]))
    have ht_sb : readBuf32 t (PAIR_BUF + 32) = readBuf32 s sibSrc :=
      readBuffer_eq_of_bytes t s _ _ 32 fun j hj =>
        (ht_in j hj).trans ((hb_out (sibSrc + j) (by omega) (Or.inr (by unfold PAIR_BUF CheckHard.PAIR_BUF at hsib_lo ⊢; omega))).trans
          (by rw [ha3_eq]; simp [MachineState.getByte, MachineState.getMem, mem_setPC, h2_mem]))
    refine ⟨t, 43, by rw [ht_pc],
      (ht_reg .x30 (by decide)).trans ((hb_reg .x30 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_30])),
      readBuf64_eq_pathPair t node _ _ (by rw [if_neg (by omega)]; exact ht_ch) (by rw [if_neg (by omega)]; exact ht_sb),
      by decide,
      fun r h7 h30 h31 => (ht_reg r h31).trans ((hb_reg r h31).trans (by rw [ha3_eq, getReg_pc4]; exact h2_reg r h7 h30)),
      fun b' hb' hbd => (ht_out b' hb' (by unfold PAIR_BUF CheckHard.PAIR_BUF at hbd ⊢; omega)).trans ((hb_out b' hb' (by unfold PAIR_BUF CheckHard.PAIR_BUF at hbd ⊢; omega)).trans
        (by rw [ha3_eq]; simp [MachineState.getByte, MachineState.getMem, mem_setPC, h2_mem])),
      fun f => ?_⟩
    rw [show 43 + f = 1 + (1 + (1 + (8 + (32 + f)))) by omega,
        exec_step_one s a1 _ _ (fetch_levelHighInstrs 0 (by decide) s (by rw [hpc])) (ord_addi s _ _ _),
        exec_step_one a1 a2 _ _ (fetch_levelHighInstrs 1 (by decide) a1 (by rw [pa1])) (ord_andi a1 _ _ _),
        exec_step_one a2 a3 _ _ (fetch_levelHighInstrs 2 (by decide) a2 (by rw [pa2])) (ord_beq a2 _ _ _),
        hb_run, ht_run]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  · -- Odd: `BEQ` not taken -> `151`, 16 hw `sibSrc -> PAIR_BUF+0`, 4 dw `OUT_BUF -> PAIR_BUF+32`, `JAL 232`.
    have h1 : node % 2 = 1 := by omega
    have hne : a2.getReg .x7 ≠ a2.getReg .x0 := by
      rw [h2_7, h1, getReg_x0]; intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat] at ht; change 1 % 2 ^ 64 = 0 at ht; omega
    have ha3_eq : a3 = a2.setPC (a2.pc + 4) := beq_not_eq a2 .x7 .x0 _ hne
    have pa3 : a3.pc = wordPC 151 := by rw [ha3_eq, pc_setPC, pa2, wordPC_add4]
    have hfh : ∀ j < 32, ∀ u : MachineState, u.pc = wordPC (151 + j) →
        fetch cimg u = some (.base ((hwordCopySeq .x21 .x24 0 0 16).getD j .EBREAK)) := fun j hj u hu => by
      have hf := fetch_levelHighInstrs (3 + j) (by omega) u (by rw [hu]; congr 1; omega)
      have aux : ∀ k : Fin 32, levelHighInstrs.getD (3 + k.val) .EBREAK = (hwordCopySeq .x21 .x24 0 0 16).getD k.val .EBREAK := by
        decide +kernel
      rwa [aux ⟨j, hj⟩] at hf
    obtain ⟨b, hb_pc, hb_reg, hb_in, hb_out, hb_run⟩ :=
      copy_hwords_run_all a3 .x21 .x24 sibSrc PAIR_BUF 0 0 16 151
        (by decide) (by decide) (by rw [ha3_eq, getReg_pc4, h2_reg .x21 (by decide) (by decide), hx21])
        (by rw [ha3_eq, getReg_pc4, h2_reg .x24 (by decide) (by decide), hx24]) pa3
        hsib_al (by unfold PAIR_BUF CheckHard.PAIR_BUF; decide) (by decide) (by decide)
        (by decide) (by decide) (by omega) (by unfold PAIR_BUF CheckHard.PAIR_BUF MEM_CAP; norm_num)
        (Or.inr (by omega)) hfh
    have hfd : ∀ j < 8, ∀ u : MachineState, u.pc = wordPC (183 + j) →
        fetch cimg u = some (.base ((dwordCopySeq .x23 .x24 0 32 4).getD j .EBREAK)) := fun j hj u hu => by
      have hf := fetch_levelHighInstrs (35 + j) (by omega) u (by rw [hu]; congr 1; omega)
      have aux : ∀ k : Fin 8, levelHighInstrs.getD (35 + k.val) .EBREAK = (dwordCopySeq .x23 .x24 0 32 4).getD k.val .EBREAK := by
        decide +kernel
      rwa [aux ⟨j, hj⟩] at hf
    obtain ⟨c, hc_pc, hc_reg, hc_in, hc_out, hc_run⟩ :=
      copy_dwords_run_all b .x23 .x24 OUT_BUF PAIR_BUF 0 32 4 183
        (by decide) (by decide) ((hb_reg .x23 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_reg .x23 (by decide) (by decide), hx23]))
        ((hb_reg .x24 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_reg .x24 (by decide) (by decide), hx24]))
        (by rw [hb_pc]) (by unfold OUT_BUF CheckHard.OUT_BUF; decide) (by unfold PAIR_BUF CheckHard.PAIR_BUF; decide) (by decide) (by decide)
        (by decide) (by decide) (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num) (by unfold PAIR_BUF CheckHard.PAIR_BUF MEM_CAP; norm_num)
        (Or.inl (by unfold OUT_BUF CheckHard.OUT_BUF PAIR_BUF CheckHard.PAIR_BUF; norm_num)) hfd
    let t := execInstrBr c (.JAL .x0 (BitVec.ofNat 21 164))
    have pt : t.pc = wordPC 232 := by
      rw [pc_jal_x0 c, hc_pc]
      exact se21_pos_at 191 164 232 (by decide) (by decide) (by decide) (by decide)
    have htm : t.mem = c.mem := mem_jal_x0 c _
    have ht_sb : readBuf32 t PAIR_BUF = readBuf32 s sibSrc :=
      readBuffer_eq_of_bytes t s _ _ 32 fun j hj => by
        have hg : t.getByte (BitVec.ofNat 64 (PAIR_BUF + j)) = c.getByte (BitVec.ofNat 64 (PAIR_BUF + j)) := by
          simp [MachineState.getByte, MachineState.getMem, htm]
        have hin := hb_in j hj
        rw [show PAIR_BUF + 0 + j = PAIR_BUF + j by omega] at hin
        rw [hg, hc_out (PAIR_BUF + j) (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega) (Or.inl (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega)), hin]
        rw [ha3_eq]; simp [MachineState.getByte, MachineState.getMem, mem_setPC, h2_mem]
    have ht_ch : readBuf32 t (PAIR_BUF + 32) = readBuf32 s OUT_BUF :=
      readBuffer_eq_of_bytes t s _ _ 32 fun j hj => by
        have hg : t.getByte (BitVec.ofNat 64 (PAIR_BUF + 32 + j)) = c.getByte (BitVec.ofNat 64 (PAIR_BUF + 32 + j)) := by
          simp [MachineState.getByte, MachineState.getMem, htm]
        have hin := hc_in j hj
        rw [show OUT_BUF + 0 + j = OUT_BUF + j by omega] at hin
        rw [hg, hin, hb_out (OUT_BUF + j) (by unfold OUT_BUF CheckHard.OUT_BUF; omega) (Or.inl (by unfold OUT_BUF CheckHard.OUT_BUF PAIR_BUF CheckHard.PAIR_BUF; omega))]
        rw [ha3_eq]; simp [MachineState.getByte, MachineState.getMem, mem_setPC, h2_mem]
    refine ⟨t, 44, pt,
      (getReg_jal_x0 c _ .x30).trans ((hc_reg .x30 (by decide)).trans ((hb_reg .x30 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_30]))),
      readBuf64_eq_pathPair t node _ _ (by rw [if_pos h1]; exact ht_ch) (by rw [if_pos h1]; exact ht_sb),
      by decide,
      fun r h7 h30 h31 => (getReg_jal_x0 c _ r).trans ((hc_reg r h31).trans ((hb_reg r h31).trans (by rw [ha3_eq, getReg_pc4]; exact h2_reg r h7 h30))),
      fun b' hb' hbd => by
        have hg : t.getByte (BitVec.ofNat 64 b') = c.getByte (BitVec.ofNat 64 b') := by
          simp [MachineState.getByte, MachineState.getMem, htm]
        rw [hg, hc_out b' hb' (by unfold PAIR_BUF CheckHard.PAIR_BUF at hbd ⊢; omega), hb_out b' hb' (by unfold PAIR_BUF CheckHard.PAIR_BUF at hbd ⊢; omega)]
        rw [ha3_eq]; simp [MachineState.getByte, MachineState.getMem, mem_setPC, h2_mem],
      fun f => ?_⟩
    rw [show 44 + f = 1 + (1 + (1 + (32 + (8 + (1 + f))))) by omega,
        exec_step_one s a1 _ _ (fetch_levelHighInstrs 0 (by decide) s (by rw [hpc])) (ord_addi s _ _ _),
        exec_step_one a1 a2 _ _ (fetch_levelHighInstrs 1 (by decide) a1 (by rw [pa1])) (ord_andi a1 _ _ _),
        exec_step_one a2 a3 _ _ (fetch_levelHighInstrs 2 (by decide) a2 (by rw [pa2])) (ord_beq a2 _ _ _),
        hb_run, hc_run,
        exec_step_one c t _ _ (fetch_levelHighInstrs 43 (by decide) c (by rw [hc_pc])) (ord_jal c _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl

/-- `ch[65..147]` (`x29 ≤ 12`): copies 32B child + 30B sibling (zeroing top 16b -> `wideStore sib`)
into `PAIR_BUF`, sets `x30 = 32`, lands at `wordPC 232` in `43` steps / `43` cycles. -/
theorem pair_copy_low_run (s : MachineState) (node sibSrc : Nat)
    (hpc : s.pc = wordPC 65)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 node)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sibSrc)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hsib_al : sibSrc % 2 = 0) (hsib_lo : PAIR_BUF + 64 ≤ sibSrc) (hsib_fit : sibSrc + 32 ≤ MEM_CAP)
    (hnode : node < 2 ^ 64) :
    ∃ t : MachineState,
      t.pc = wordPC 232 ∧
      t.getReg .x30 = BitVec.ofNat 64 32 ∧
      readBuf32 t (PAIR_BUF + (if node % 2 = 1 then 32 else 0)) = readBuf32 s OUT_BUF ∧
      readBuf32 t (PAIR_BUF + (if node % 2 = 1 then 0 else 32)) = wideStore (readBuf32 s sibSrc) ∧
      readBuf64 t PAIR_BUF = pathPair node (readBuf32 s OUT_BUF) (wideStore (readBuf32 s sibSrc)) ∧
      (∀ r, r ≠ .x7 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < PAIR_BUF ∨ PAIR_BUF + 64 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat, execute cimg (43 + f) s false =
        (do let z ← execute cimg f t false; pure (z.charge 43 0))) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  let a1 := execInstrBr s (.ADDI .x30 .x0 (BitVec.ofNat 12 32))
  let a2 := execInstrBr a1 (.ANDI .x7 .x6 (BitVec.ofNat 12 1))
  let a3 := execInstrBr a2 (.BEQ .x7 .x0 (BitVec.ofNat 13 164))
  have pa1 : a1.pc = wordPC 66 := pc_addi s _ _ _ 65 hpc
  have pa2 : a2.pc = wordPC 67 := pc_andi a1 _ _ _ 66 pa1
  have h2_30 : a2.getReg .x30 = BitVec.ofNat 64 32 := by
    rw [reg_andi_ne a1 .x7 .x6 _ .x30 (by decide), reg_addi_eq s .x30 .x0 _ (by decide),
        getReg_x0, se12_ofNat_lt 32 (by omega)]; rfl
  have h2_7 : a2.getReg .x7 = BitVec.ofNat 64 (node % 2) := by
    rw [reg_andi_eq a1 .x7 .x6 _ (by decide), reg_addi_ne s .x30 .x0 _ .x6 (by decide), hx6,
        se12_ofNat_lt 1 (by omega), bv_and_ofNat node 1 hnode (by decide)]
    congr 1; exact Nat.and_two_pow_sub_one_eq_mod node 1
  have h2_reg : ∀ r, r ≠ .x7 → r ≠ .x30 → a2.getReg r = s.getReg r := fun r h7 h30 =>
    (reg_andi_ne a1 .x7 .x6 _ r h7).trans (reg_addi_ne s .x30 .x0 _ r h30)
  have h2_mem : a2.mem = s.mem := (mem_andi a1 _ _ _).trans (mem_addi s _ _ _)
  by_cases he : node % 2 = 0
  · -- Even: `108..147`: 4 dw `OUT_BUF -> PAIR_BUF+0`, 15 hw `sibSrc -> PAIR_BUF+32`, `SH x0, 62(x24)`, `JAL 232`.
    have heq : a2.getReg .x7 = a2.getReg .x0 := by rw [h2_7, he, getReg_x0]; rfl
    have ha3_eq : a3 = a2.setPC (a2.pc + signExtend13 (BitVec.ofNat 13 164)) := beq_taken_eq a2 .x7 .x0 _ heq
    have pa3 : a3.pc = wordPC 108 := by
      rw [ha3_eq, pc_setPC, pa2, se13_ofNat_lt 164 (by omega)]; rfl
    have hfd : ∀ j < 8, ∀ u : MachineState, u.pc = wordPC (108 + j) →
        fetch cimg u = some (.base ((dwordCopySeq .x23 .x24 0 0 4).getD j .EBREAK)) := fun j hj u hu => by
      have hf := fetch_levelLowEvenInstrs j (by omega) u (by rw [hu])
      have aux : ∀ k : Fin 8, levelLowEvenInstrs.getD k.val .EBREAK = (dwordCopySeq .x23 .x24 0 0 4).getD k.val .EBREAK := by
        decide +kernel
      rwa [aux ⟨j, hj⟩] at hf
    obtain ⟨b, hb_pc, hb_reg, hb_in, hb_out, hb_run⟩ :=
      copy_dwords_run_all a3 .x23 .x24 OUT_BUF PAIR_BUF 0 0 4 108
        (by decide) (by decide) (by rw [ha3_eq, getReg_pc4, h2_reg .x23 (by decide) (by decide), hx23])
        (by rw [ha3_eq, getReg_pc4, h2_reg .x24 (by decide) (by decide), hx24]) pa3
        (by unfold OUT_BUF CheckHard.OUT_BUF; decide) (by unfold PAIR_BUF CheckHard.PAIR_BUF; decide) (by decide) (by decide)
        (by decide) (by decide) (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num) (by unfold PAIR_BUF CheckHard.PAIR_BUF MEM_CAP; norm_num)
        (Or.inl (by unfold OUT_BUF CheckHard.OUT_BUF PAIR_BUF CheckHard.PAIR_BUF; norm_num)) hfd
    have hfh : ∀ j < 30, ∀ u : MachineState, u.pc = wordPC (116 + j) →
        fetch cimg u = some (.base ((hwordCopySeq .x21 .x24 0 32 15).getD j .EBREAK)) := fun j hj u hu => by
      have hf := fetch_levelLowEvenInstrs (8 + j) (by omega) u (by rw [hu]; congr 1; omega)
      have aux : ∀ k : Fin 30, levelLowEvenInstrs.getD (8 + k.val) .EBREAK = (hwordCopySeq .x21 .x24 0 32 15).getD k.val .EBREAK := by
        decide +kernel
      rwa [aux ⟨j, hj⟩] at hf
    obtain ⟨c, hc_pc, hc_reg, hc_in, hc_out, hc_run⟩ :=
      copy_hwords_run_all b .x21 .x24 sibSrc PAIR_BUF 0 32 15 116
        (by decide) (by decide) ((hb_reg .x21 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_reg .x21 (by decide) (by decide), hx21]))
        ((hb_reg .x24 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_reg .x24 (by decide) (by decide), hx24]))
        (by rw [hb_pc]) hsib_al (by unfold PAIR_BUF CheckHard.PAIR_BUF; decide) (by decide) (by decide)
        (by decide) (by decide) (by omega) (by unfold PAIR_BUF CheckHard.PAIR_BUF MEM_CAP; norm_num)
        (Or.inr (by omega)) hfh
    have hc_24 : c.getReg .x24 = BitVec.ofNat 64 PAIR_BUF :=
      (hc_reg .x24 (by decide)).trans ((hb_reg .x24 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_reg .x24 (by decide) (by decide), hx24]))
    have h62 : c.getReg .x24 + signExtend12 (BitVec.ofNat 12 62) = BitVec.ofNat 64 (PAIR_BUF + 62) := by
      rw [hc_24, se12_ofNat_lt 62 (by omega)]; exact bv_add_ofNat PAIR_BUF 62 (by unfold PAIR_BUF CheckHard.PAIR_BUF; norm_num)
    let z := execInstrBr c (.SH .x24 .x0 (BitVec.ofNat 12 62))
    let t := execInstrBr z (.JAL .x0 (BitVec.ofNat 21 340))
    have pz : z.pc = wordPC 147 := pc_sh c _ _ _ 146 (by rw [hc_pc])
    have pt : t.pc = wordPC 232 := by
      rw [pc_jal_x0 z, pz]
      exact se21_pos_at 147 340 232 (by decide) (by decide) (by decide) (by decide)
    have htm : t.mem = (c.setHalfword (BitVec.ofNat 64 (PAIR_BUF + 62)) 0).mem := by
      rw [mem_jal_x0 z, mem_sh c, h62, getReg_x0]; rfl
    have ht_gb : ∀ b' < 2 ^ 64, t.getByte (BitVec.ofNat 64 b') =
        if b' = PAIR_BUF + 62 then 0 else if b' = PAIR_BUF + 63 then 0 else c.getByte (BitVec.ofNat 64 b') := fun b' hb' => by
      have hg : t.getByte (BitVec.ofNat 64 b') =
          (c.setHalfword (BitVec.ofNat 64 (PAIR_BUF + 62)) 0).getByte (BitVec.ofNat 64 b') := by
        simp [MachineState.getByte, MachineState.getMem, htm]
      rw [hg, getByte_setHalfword_lt c (PAIR_BUF + 62) 0 b' (by unfold PAIR_BUF CheckHard.PAIR_BUF; decide)
          (by unfold PAIR_BUF CheckHard.PAIR_BUF MEM_CAP; norm_num) hb']
      rfl
    have ht_ch : readBuf32 t PAIR_BUF = readBuf32 s OUT_BUF :=
      readBuffer_eq_of_bytes t s _ _ 32 fun j hj => by
        have hin := hb_in j hj
        rw [show PAIR_BUF + 0 + j = PAIR_BUF + j by omega] at hin
        rw [ht_gb (PAIR_BUF + j) (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega),
            if_neg (by omega), if_neg (by omega),
            hc_out (PAIR_BUF + j) (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega) (Or.inl (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega)),
            hin, ha3_eq]
        simp [MachineState.getByte, MachineState.getMem, mem_setPC, h2_mem]
    have ht_sb : readBuf32 t (PAIR_BUF + 32) = wideStore (readBuf32 s sibSrc) :=
      readBuf32_eq_wideStore_of_bytes t s (PAIR_BUF + 32) sibSrc
        (fun j hj => by
          have hin_c := hc_in j hj
          rw [show sibSrc + 0 + j = sibSrc + j by omega] at hin_c
          rw [ht_gb (PAIR_BUF + 32 + j) (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega),
              if_neg (by omega), if_neg (by omega),
              hin_c, hb_out (sibSrc + j) (by omega) (Or.inr (by unfold PAIR_BUF CheckHard.PAIR_BUF at hsib_lo ⊢; omega)), ha3_eq]
          simp [MachineState.getByte, MachineState.getMem, mem_setPC, h2_mem])
        (by rw [ht_gb (PAIR_BUF + 32 + 30) (by unfold PAIR_BUF CheckHard.PAIR_BUF; norm_num), if_pos (by omega)])
        (by rw [ht_gb (PAIR_BUF + 32 + 31) (by unfold PAIR_BUF CheckHard.PAIR_BUF; norm_num), if_neg (by omega), if_pos (by omega)])
    have h0 : node % 2 ≠ 1 := by omega
    refine ⟨t, pt,
      (getReg_jal_x0 z _ .x30).trans ((reg_sh c _ _ _ .x30).trans ((hc_reg .x30 (by decide)).trans ((hb_reg .x30 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_30])))),
      by rw [if_neg h0]; exact ht_ch,
      by rw [if_neg h0]; exact ht_sb,
      readBuf64_eq_pathPair t node _ _ (by rw [if_neg h0]; exact ht_ch) (by rw [if_neg h0]; exact ht_sb),
      fun r h7 h30 h31 => (getReg_jal_x0 z _ r).trans ((reg_sh c _ _ _ r).trans ((hc_reg r h31).trans ((hb_reg r h31).trans (by rw [ha3_eq, getReg_pc4]; exact h2_reg r h7 h30)))),
      fun b' hb' hbd => by
        rw [ht_gb b' hb', if_neg (by unfold PAIR_BUF CheckHard.PAIR_BUF at hbd ⊢; omega), if_neg (by unfold PAIR_BUF CheckHard.PAIR_BUF at hbd ⊢; omega),
            hc_out b' hb' (by unfold PAIR_BUF CheckHard.PAIR_BUF at hbd ⊢; omega),
            hb_out b' hb' (by unfold PAIR_BUF CheckHard.PAIR_BUF at hbd ⊢; omega), ha3_eq]
        simp [MachineState.getByte, MachineState.getMem, mem_setPC, h2_mem],
      fun f => ?_⟩
    rw [show 43 + f = 1 + (1 + (1 + (8 + (30 + (1 + (1 + f)))))) by omega,
        exec_step_one s a1 _ _ (fetch_levelHeadInstrs 5 (by decide) s (by rw [hpc])) (ord_addi s _ _ _),
        exec_step_one a1 a2 _ _ (fetch_levelHeadInstrs 6 (by decide) a1 (by rw [pa1])) (ord_andi a1 _ _ _),
        exec_step_one a2 a3 _ _ (fetch_levelHeadInstrs 7 (by decide) a2 (by rw [pa2])) (ord_beq a2 _ _ _),
        hb_run, hc_run,
        exec_step_one c z _ _ (fetch_levelLowEvenInstrs 38 (by decide) c (by rw [hc_pc]))
          (ord_sh c _ _ _
            (by rw [h62, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show PAIR_BUF + 62 < 2 ^ 64 by norm_num [PAIR_BUF, CheckHard.PAIR_BUF])]; norm_num [PAIR_BUF, CheckHard.PAIR_BUF])
            (by rw [h62, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show PAIR_BUF + 62 < 2 ^ 64 by norm_num [PAIR_BUF, CheckHard.PAIR_BUF])]; norm_num [PAIR_BUF, CheckHard.PAIR_BUF, MEM_CAP])),
        exec_step_one z t _ _ (fetch_levelLowEvenInstrs 39 (by decide) z (by rw [pz])) (ord_jal z _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  · -- Odd: `68..107`: 15 hw `sibSrc -> PAIR_BUF+0`, `SH x0, 30(x24)`, 4 dw `OUT_BUF -> PAIR_BUF+32`, `JAL 232`.
    have h1 : node % 2 = 1 := by omega
    have hne : a2.getReg .x7 ≠ a2.getReg .x0 := by
      rw [h2_7, h1, getReg_x0]; intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat] at ht; change 1 % 2 ^ 64 = 0 at ht; omega
    have ha3_eq : a3 = a2.setPC (a2.pc + 4) := beq_not_eq a2 .x7 .x0 _ hne
    have pa3 : a3.pc = wordPC 68 := by rw [ha3_eq, pc_setPC, pa2, wordPC_add4]
    have hfh : ∀ j < 30, ∀ u : MachineState, u.pc = wordPC (68 + j) →
        fetch cimg u = some (.base ((hwordCopySeq .x21 .x24 0 0 15).getD j .EBREAK)) := fun j hj u hu => by
      have hf := fetch_levelLowOddInstrs j (by omega) u (by rw [hu])
      have aux : ∀ k : Fin 30, levelLowOddInstrs.getD k.val .EBREAK = (hwordCopySeq .x21 .x24 0 0 15).getD k.val .EBREAK := by
        decide +kernel
      rwa [aux ⟨j, hj⟩] at hf
    obtain ⟨b, hb_pc, hb_reg, hb_in, hb_out, hb_run⟩ :=
      copy_hwords_run_all a3 .x21 .x24 sibSrc PAIR_BUF 0 0 15 68
        (by decide) (by decide) (by rw [ha3_eq, getReg_pc4, h2_reg .x21 (by decide) (by decide), hx21])
        (by rw [ha3_eq, getReg_pc4, h2_reg .x24 (by decide) (by decide), hx24]) pa3
        hsib_al (by unfold PAIR_BUF CheckHard.PAIR_BUF; decide) (by decide) (by decide)
        (by decide) (by decide) (by omega) (by unfold PAIR_BUF CheckHard.PAIR_BUF MEM_CAP; norm_num)
        (Or.inr (by omega)) hfh
    have hb_24 : b.getReg .x24 = BitVec.ofNat 64 PAIR_BUF :=
      (hb_reg .x24 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_reg .x24 (by decide) (by decide), hx24])
    have h30 : b.getReg .x24 + signExtend12 (BitVec.ofNat 12 30) = BitVec.ofNat 64 (PAIR_BUF + 30) := by
      rw [hb_24, se12_ofNat_lt 30 (by omega)]; exact bv_add_ofNat PAIR_BUF 30 (by unfold PAIR_BUF CheckHard.PAIR_BUF; norm_num)
    let z := execInstrBr b (.SH .x24 .x0 (BitVec.ofNat 12 30))
    have pz : z.pc = wordPC 99 := pc_sh b _ _ _ 98 (by rw [hb_pc])
    have hzm : z.mem = (b.setHalfword (BitVec.ofNat 64 (PAIR_BUF + 30)) 0).mem := by
      rw [mem_sh b, h30, getReg_x0]; rfl
    have hz_gb : ∀ b' < 2 ^ 64, z.getByte (BitVec.ofNat 64 b') =
        if b' = PAIR_BUF + 30 then 0 else if b' = PAIR_BUF + 31 then 0 else b.getByte (BitVec.ofNat 64 b') := fun b' hb' => by
      have hg : z.getByte (BitVec.ofNat 64 b') =
          (b.setHalfword (BitVec.ofNat 64 (PAIR_BUF + 30)) 0).getByte (BitVec.ofNat 64 b') := by
        simp [MachineState.getByte, MachineState.getMem, hzm]
      rw [hg, getByte_setHalfword_lt b (PAIR_BUF + 30) 0 b' (by unfold PAIR_BUF CheckHard.PAIR_BUF; decide)
          (by unfold PAIR_BUF CheckHard.PAIR_BUF MEM_CAP; norm_num) hb']
      rfl
    have hfd : ∀ j < 8, ∀ u : MachineState, u.pc = wordPC (99 + j) →
        fetch cimg u = some (.base ((dwordCopySeq .x23 .x24 0 32 4).getD j .EBREAK)) := fun j hj u hu => by
      have hf := fetch_levelLowOddInstrs (31 + j) (by omega) u (by rw [hu]; congr 1; omega)
      have aux : ∀ k : Fin 8, levelLowOddInstrs.getD (31 + k.val) .EBREAK = (dwordCopySeq .x23 .x24 0 32 4).getD k.val .EBREAK := by
        decide +kernel
      rwa [aux ⟨j, hj⟩] at hf
    obtain ⟨c, hc_pc, hc_reg, hc_in, hc_out, hc_run⟩ :=
      copy_dwords_run_all z .x23 .x24 OUT_BUF PAIR_BUF 0 32 4 99
        (by decide) (by decide) ((reg_sh b _ _ _ .x23).trans ((hb_reg .x23 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_reg .x23 (by decide) (by decide), hx23])))
        ((reg_sh b _ _ _ .x24).trans hb_24) pz
        (by unfold OUT_BUF CheckHard.OUT_BUF; decide) (by unfold PAIR_BUF CheckHard.PAIR_BUF; decide) (by decide) (by decide)
        (by decide) (by decide) (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num) (by unfold PAIR_BUF CheckHard.PAIR_BUF MEM_CAP; norm_num)
        (Or.inl (by unfold OUT_BUF CheckHard.OUT_BUF PAIR_BUF CheckHard.PAIR_BUF; norm_num)) hfd
    let t := execInstrBr c (.JAL .x0 (BitVec.ofNat 21 500))
    have pt : t.pc = wordPC 232 := by
      rw [pc_jal_x0 c, hc_pc]
      exact se21_pos_at 107 500 232 (by decide) (by decide) (by decide) (by decide)
    have htm : t.mem = c.mem := mem_jal_x0 c _
    have ht_gb : ∀ b', t.getByte (BitVec.ofNat 64 b') = c.getByte (BitVec.ofNat 64 b') := fun b' => by
      simp [MachineState.getByte, MachineState.getMem, htm]
    have ht_ch : readBuf32 t (PAIR_BUF + 32) = readBuf32 s OUT_BUF :=
      readBuffer_eq_of_bytes t s _ _ 32 fun j hj => by
        have hin := hc_in j hj
        rw [show OUT_BUF + 0 + j = OUT_BUF + j by omega] at hin
        rw [ht_gb, hin, hz_gb (OUT_BUF + j) (by unfold OUT_BUF CheckHard.OUT_BUF; omega),
            if_neg (by unfold OUT_BUF CheckHard.OUT_BUF PAIR_BUF CheckHard.PAIR_BUF; omega), if_neg (by unfold OUT_BUF CheckHard.OUT_BUF PAIR_BUF CheckHard.PAIR_BUF; omega),
            hb_out (OUT_BUF + j) (by unfold OUT_BUF CheckHard.OUT_BUF; omega) (Or.inl (by unfold OUT_BUF CheckHard.OUT_BUF PAIR_BUF CheckHard.PAIR_BUF; omega)), ha3_eq]
        simp [MachineState.getByte, MachineState.getMem, mem_setPC, h2_mem]
    have ht_sb : readBuf32 t PAIR_BUF = wideStore (readBuf32 s sibSrc) :=
      readBuf32_eq_wideStore_of_bytes t s PAIR_BUF sibSrc
        (fun j hj => by
          have hin := hb_in j hj
          rw [show PAIR_BUF + 0 + j = PAIR_BUF + j by omega] at hin
          rw [ht_gb, hc_out (PAIR_BUF + j) (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega) (Or.inl (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega)),
              hz_gb (PAIR_BUF + j) (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega), if_neg (by omega), if_neg (by omega),
              hin, ha3_eq]
          simp [MachineState.getByte, MachineState.getMem, mem_setPC, h2_mem])
        (by rw [ht_gb, hc_out (PAIR_BUF + 30) (by unfold PAIR_BUF CheckHard.PAIR_BUF; norm_num) (Or.inl (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega)),
                hz_gb (PAIR_BUF + 30) (by unfold PAIR_BUF CheckHard.PAIR_BUF; norm_num), if_pos rfl])
        (by rw [ht_gb, hc_out (PAIR_BUF + 31) (by unfold PAIR_BUF CheckHard.PAIR_BUF; norm_num) (Or.inl (by unfold PAIR_BUF CheckHard.PAIR_BUF; omega)),
                hz_gb (PAIR_BUF + 31) (by unfold PAIR_BUF CheckHard.PAIR_BUF; norm_num), if_neg (by omega), if_pos rfl])
    refine ⟨t, pt,
      (getReg_jal_x0 c _ .x30).trans ((hc_reg .x30 (by decide)).trans ((reg_sh b _ _ _ .x30).trans ((hb_reg .x30 (by decide)).trans (by rw [ha3_eq, getReg_pc4, h2_30])))),
      by rw [if_pos h1]; exact ht_ch,
      by rw [if_pos h1]; exact ht_sb,
      readBuf64_eq_pathPair t node _ _ (by rw [if_pos h1]; exact ht_ch) (by rw [if_pos h1]; exact ht_sb),
      fun r h7 h30 h31 => (getReg_jal_x0 c _ r).trans ((hc_reg r h31).trans ((reg_sh b _ _ _ r).trans ((hb_reg r h31).trans (by rw [ha3_eq, getReg_pc4]; exact h2_reg r h7 h30)))),
      fun b' hb' hbd => by
        rw [ht_gb, hc_out b' hb' (by unfold PAIR_BUF CheckHard.PAIR_BUF at hbd ⊢; omega), hz_gb b' hb',
            if_neg (by unfold PAIR_BUF CheckHard.PAIR_BUF at hbd ⊢; omega), if_neg (by unfold PAIR_BUF CheckHard.PAIR_BUF at hbd ⊢; omega),
            hb_out b' hb' (by unfold PAIR_BUF CheckHard.PAIR_BUF at hbd ⊢; omega), ha3_eq]
        simp [MachineState.getByte, MachineState.getMem, mem_setPC, h2_mem],
      fun f => ?_⟩
    rw [show 43 + f = 1 + (1 + (1 + (30 + (1 + (8 + (1 + f)))))) by omega,
        exec_step_one s a1 _ _ (fetch_levelHeadInstrs 5 (by decide) s (by rw [hpc])) (ord_addi s _ _ _),
        exec_step_one a1 a2 _ _ (fetch_levelHeadInstrs 6 (by decide) a1 (by rw [pa1])) (ord_andi a1 _ _ _),
        exec_step_one a2 a3 _ _ (fetch_levelHeadInstrs 7 (by decide) a2 (by rw [pa2])) (ord_beq a2 _ _ _),
        hb_run,
        exec_step_one b z _ _ (fetch_levelLowOddInstrs 30 (by decide) b (by rw [hb_pc]))
          (ord_sh b _ _ _
            (by rw [h30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show PAIR_BUF + 30 < 2 ^ 64 by norm_num [PAIR_BUF, CheckHard.PAIR_BUF])]; norm_num [PAIR_BUF, CheckHard.PAIR_BUF])
            (by rw [h30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show PAIR_BUF + 30 < 2 ^ 64 by norm_num [PAIR_BUF, CheckHard.PAIR_BUF])]; norm_num [PAIR_BUF, CheckHard.PAIR_BUF, MEM_CAP])),
        hc_run,
        exec_step_one c t _ _ (fetch_levelLowOddInstrs 39 (by decide) c (by rw [hc_pc])) (ord_jal c _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl

/-- `ch[232] -> 577..579 -> 233..235 -> 573..576 -> 236` for `10 ≤ x29 ≤ 14`:
runs 1 compression `ECALL` (`COMPRESSION_CYCLES = 8`), leaves `reply` (`x29 = 14`) or `wideStore reply` (`x29 ≤ 13`)
in `OUT_BUF`, in `10`/`11` steps and `17`/`18` cycles. -/
private theorem high_compress_run (oracle : Oracle) (s : MachineState) (x29 : Nat)
    (hlo : 10 ≤ x29) (hhi : x29 ≤ 14)
    (hpc : s.pc = wordPC 232)
    (hx5 : s.getReg .x5 = 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 x29) :
    let key := readBuf64 s PAIR_BUF
    let ans := oracle.compression key
    ∃ (t : MachineState) (steps cyc : Nat),
      t.pc = wordPC 236 ∧
      readBuf32 t OUT_BUF = (if x29 = 14 then ans else wideStore ans) ∧
      steps ≤ 11 ∧ cyc ≤ 18 ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < OUT_BUF ∨ OUT_BUF + 32 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat,
        let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
        checkEvaluation oracle (recordRows (execute cimg (steps + f) s false)) =
          ((rest.1.1.charge cyc 1, PublicRow.compression key ans :: rest.1.2), 1 + rest.2)) := by
  intro key ans
  let j1 := execInstrBr s (.JAL .x0 (BitVec.ofNat 21 1380))
  let d1 := execInstrBr j1 (.ADDI .x10 .x24 (BitVec.ofNat 12 0))
  let d2 := execInstrBr d1 (.ADDI .x7 .x0 (BitVec.ofNat 12 10))
  let d3 := execInstrBr d2 (.BGEU .x29 .x7 (BitVec.ofNat 13 6808))
  let c1 := execInstrBr d3 (.ADDI .x12 .x23 (BitVec.ofNat 12 0))
  have pj1 : j1.pc = wordPC 577 := by
    rw [pc_jal_x0 s, hpc]; exact se21_pos_at 232 1380 577 (by decide) (by decide) (by decide) (by decide)
  have pd1 : d1.pc = wordPC 578 := pc_addi j1 _ _ _ 577 pj1
  have pd2 : d2.pc = wordPC 579 := pc_addi d1 _ _ _ 578 pd1
  have hge : BitVec.ult (d2.getReg .x29) (d2.getReg .x7) ≠ true := by
    rw [reg_addi_ne d1 .x7 .x0 _ .x29 (by decide), reg_addi_ne j1 .x10 .x24 _ .x29 (by decide),
        getReg_jal_x0 s _ .x29, hx29, reg_addi_eq d1 .x7 .x0 _ (by decide), getReg_x0,
        se12_ofNat_lt 10 (by omega), show (0 : Word) + 10#64 = BitVec.ofNat 64 10 from rfl,
        Ne, bv_ult_iff_nat x29 10 (by omega) (by decide)]
    omega
  have hd3_eq : d3 = d2.setPC (d2.pc + signExtend13 (BitVec.ofNat 13 6808)) := bgeu_taken_eq d2 .x29 .x7 _ hge
  have pd3 : d3.pc = wordPC 233 := by
    rw [hd3_eq, pc_setPC, pd2]
    exact se13_neg_at 579 1384 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have pc1 : c1.pc = wordPC 234 := pc_addi d3 _ _ _ 233 pd3
  have hc1_reg_ne : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → c1.getReg r = s.getReg r := fun r h7 h10 h12 =>
    (reg_addi_ne d3 .x12 .x23 _ r h12).trans (by
      rw [hd3_eq, getReg_pc4]
      exact (reg_addi_ne d1 .x7 .x0 _ r h7).trans ((reg_addi_ne j1 .x10 .x24 _ r h10).trans (getReg_jal_x0 s _ r)))
  have hc1_10 : c1.getReg .x10 = BitVec.ofNat 64 PAIR_BUF := by
    rw [reg_addi_ne d3 .x12 .x23 _ .x10 (by decide), hd3_eq, getReg_pc4,
        reg_addi_ne d1 .x7 .x0 _ .x10 (by decide), reg_addi_eq j1 .x10 .x24 _ (by decide),
        getReg_jal_x0 s _ .x24, hx24, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hc1_12 : c1.getReg .x12 = BitVec.ofNat 64 OUT_BUF := by
    rw [reg_addi_eq d3 .x12 .x23 _ (by decide), hd3_eq, getReg_pc4,
        reg_addi_ne d1 .x7 .x0 _ .x23 (by decide), reg_addi_ne j1 .x10 .x24 _ .x23 (by decide),
        getReg_jal_x0 s _ .x23, hx23, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hc1_mem : c1.mem = s.mem :=
    (mem_addi d3 _ _ _).trans (by
      rw [hd3_eq, mem_setPC]
      exact (mem_addi d1 _ _ _).trans ((mem_addi j1 _ _ _).trans (mem_jal_x0 s _)))
  have hc1_key : readBuf64 c1 PAIR_BUF = key :=
    readBuffer_congr c1 s PAIR_BUF 64 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hc1_mem])
  let w := writeBits c1 (BitVec.ofNat 64 OUT_BUF) ans
  let j2 := execInstrBr w (.JAL .x0 (BitVec.ofNat 21 1352))
  let e1 := execInstrBr j2 (.ADDI .x7 .x0 (BitVec.ofNat 12 14))
  let e2 := execInstrBr e1 (.BEQ .x29 .x7 (BitVec.ofNat 13 8))
  have pw : w.pc = wordPC 235 := by dsimp only [w]; rw [writeBits_pc, pc1]; rfl
  have pj2 : j2.pc = wordPC 573 := by
    rw [pc_jal_x0 w, pw]; exact se21_pos_at 235 1352 573 (by decide) (by decide) (by decide) (by decide)
  have pe1 : e1.pc = wordPC 574 := pc_addi j2 _ _ _ 573 pj2
  have he1_29 : e1.getReg .x29 = BitVec.ofNat 64 x29 :=
    (reg_addi_ne j2 .x7 .x0 _ .x29 (by decide)).trans
      ((getReg_jal_x0 w _ .x29).trans ((CheckRec.writeBits_getReg c1 _ ans .x29).trans
        ((hc1_reg_ne .x29 (by decide) (by decide) (by decide)).trans hx29)))
  have he1_7 : e1.getReg .x7 = BitVec.ofNat 64 14 := by
    rw [reg_addi_eq j2 .x7 .x0 _ (by decide), getReg_x0, se12_ofNat_lt 14 (by omega)]; rfl
  have he1_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → e1.getReg r = s.getReg r := fun r h7 h10 h12 =>
    (reg_addi_ne j2 .x7 .x0 _ r h7).trans
      ((getReg_jal_x0 w _ r).trans ((CheckRec.writeBits_getReg c1 _ ans r).trans (hc1_reg_ne r h7 h10 h12)))
  have he1_mem : e1.mem = w.mem := (mem_addi j2 _ _ _).trans (mem_jal_x0 w _)
  have hpre8 : ∀ f : Nat,
      let rest := checkEvaluation oracle (recordRows (execute cimg f e1 false))
      checkEvaluation oracle (recordRows (execute cimg (8 + f) s false)) =
        ((rest.1.1.charge (7 + COMPRESSION_CYCLES) 1, PublicRow.compression key ans :: rest.1.2), 1 + rest.2) := fun f => by
    rw [show 8 + f = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + f))))))) by omega,
        eval_record_step_one oracle s j1 _ _ (fetch_levelHighInstrs 84 (by decide) s (by rw [hpc])) (ord_jal s _ _),
        eval_record_step_one oracle j1 d1 _ _ (fetch_levelDispatchInstrs 4 (by decide) j1 (by rw [pj1])) (ord_addi j1 _ _ _),
        eval_record_step_one oracle d1 d2 _ _ (fetch_levelDispatchInstrs 5 (by decide) d1 (by rw [pd1])) (ord_addi d1 _ _ _),
        eval_record_step_one oracle d2 d3 _ _ (fetch_levelDispatchInstrs 6 (by decide) d2 (by rw [pd2])) (ord_bgeu d2 _ _ _),
        eval_record_step_one oracle d3 c1 _ _ (fetch_levelHighInstrs 85 (by decide) d3 (by rw [pd3])) (ord_addi d3 _ _ _),
        eval_record_compress_ecall oracle c1 _ (fetch_levelHighInstrs 86 (by decide) c1 (by rw [pc1]))
          ((hc1_reg_ne .x5 (by decide) (by decide) (by decide)).trans hx5) hc1_10
          ((hc1_reg_ne .x11 (by decide) (by decide) (by decide)).trans hx11) hc1_12
          ((hc1_reg_ne .x13 (by decide) (by decide) (by decide)).trans hx13),
        hc1_key,
        eval_record_step_one oracle w j2 _ _ (fetch_levelHighInstrs 87 (by decide) w (by rw [pw])) (ord_jal w _ _),
        eval_record_step_one oracle j2 e1 _ _ (fetch_levelDispatchInstrs 0 (by decide) j2 (by rw [pj2])) (ord_addi j2 _ _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f e1 false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge, List.cons_append,
        show instructionCycles (.base (levelHighInstrs.getD 84 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 4 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 5 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 6 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelHighInstrs.getD 85 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelHighInstrs.getD 87 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 0 .EBREAK)) = 1 by decide +kernel]
      exact Prod.ext (Prod.ext (by simp only [Execution.charge]; congr 1 <;> omega) rfl) (by omega)
  have hf574 := fetch_levelDispatchInstrs 1 (by decide) e1 (by rw [pe1])
  have hcc : COMPRESSION_CYCLES = 8 := rfl
  by_cases h14 : x29 = 14
  · have heq : e1.getReg .x29 = e1.getReg .x7 := by rw [he1_29, h14, he1_7]
    have he2_eq : e2 = e1.setPC (e1.pc + signExtend13 (BitVec.ofNat 13 8)) := beq_taken_eq e1 .x29 .x7 _ heq
    have pe2 : e2.pc = wordPC 576 := by rw [he2_eq, pc_setPC, pe1, se13_ofNat_lt 8 (by omega)]; rfl
    let t := execInstrBr e2 (.JAL .x0 (BitVec.ofNat 21 2095792))
    have pt : t.pc = wordPC 236 := by
      rw [pc_jal_x0 e2, pe2]
      exact se21_neg_at 576 1360 236 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    have htm : t.mem = w.mem := (mem_jal_x0 e2 _).trans (by rw [he2_eq, mem_setPC, he1_mem])
    have htw : readBuf32 t OUT_BUF = readBuf32 w OUT_BUF :=
      readBuffer_congr t w OUT_BUF 32
        (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, htm])
    have hres_eq : readBuf32 t OUT_BUF = (if x29 = 14 then ans else wideStore ans) := by
      simp only [h14, ↓reduceIte]
      exact htw.trans (writeBits_readBuf32 c1 ans (by norm_num [OUT_BUF, CheckHard.OUT_BUF, COMPRESSION_OUTPUT_LENGTH, MEM_CAP]))
    refine ⟨t, 10, 17, pt, hres_eq,
      by decide, by decide,
      fun r h7 h10 h12 => (getReg_jal_x0 e2 _ r).trans (by rw [he2_eq, getReg_pc4]; exact he1_reg r h7 h10 h12),
      fun b hb hbd => by
        have hg : t.getByte (BitVec.ofNat 64 b) = w.getByte (BitVec.ofNat 64 b) := by
          simp [MachineState.getByte, MachineState.getMem, htm]
        rw [hg, writeBits_getByte_lt c1 OUT_BUF ans b (by norm_num [OUT_BUF, CheckHard.OUT_BUF, COMPRESSION_OUTPUT_LENGTH]) hb,
            if_neg (by norm_num [OUT_BUF, CheckHard.OUT_BUF, COMPRESSION_OUTPUT_LENGTH] at hbd ⊢; omega)]
        simp [MachineState.getByte, MachineState.getMem, hc1_mem],
      fun f => ?_⟩
    rw [show 10 + f = 8 + (1 + (1 + f)) by omega, hpre8 (1 + (1 + f)),
        eval_record_step_one oracle e1 e2 _ _ hf574 (ord_beq e1 _ _ _),
        eval_record_step_one oracle e2 t _ _ (fetch_levelDispatchInstrs 3 (by decide) e2 (by rw [pe2])) (ord_jal e2 _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge, hcc,
        show instructionCycles (.base (levelDispatchInstrs.getD 1 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 2 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 3 .EBREAK)) = 1 by decide +kernel]
      exact Prod.ext (Prod.ext (by simp only [Execution.charge, Nat.zero_add, ← Nat.add_assoc]) rfl) rfl
  · have hne : e1.getReg .x29 ≠ e1.getReg .x7 := by
      rw [he1_29, he1_7]; intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x29 < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 14 < 2 ^ 64)] at ht
      exact h14 ht
    have he2_eq : e2 = e1.setPC (e1.pc + 4) := beq_not_eq e1 .x29 .x7 _ hne
    have pe2 : e2.pc = wordPC 575 := by rw [he2_eq, pc_setPC, pe1, wordPC_add4]
    let e3 := execInstrBr e2 (.SH .x23 .x0 (BitVec.ofNat 12 30))
    let t := execInstrBr e3 (.JAL .x0 (BitVec.ofNat 21 2095792))
    have pe3 : e3.pc = wordPC 576 := pc_sh e2 _ _ _ 575 pe2
    have pt : t.pc = wordPC 236 := by
      rw [pc_jal_x0 e3, pe3]
      exact se21_neg_at 576 1360 236 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    have he2_23 : e2.getReg .x23 = BitVec.ofNat 64 OUT_BUF := by
      rw [he2_eq, getReg_pc4]; exact (he1_reg .x23 (by decide) (by decide) (by decide)).trans hx23
    have h30 : e2.getReg .x23 + signExtend12 (BitVec.ofNat 12 30) = BitVec.ofNat 64 (OUT_BUF + 30) := by
      rw [he2_23, se12_ofNat_lt 30 (by omega)]; exact bv_add_ofNat OUT_BUF 30 (by unfold OUT_BUF CheckHard.OUT_BUF; norm_num)
    have htm : t.mem = (w.setHalfword (BitVec.ofNat 64 (OUT_BUF + 30)) 0).mem := by
      rw [mem_jal_x0 e3, mem_sh e2, h30, getReg_x0]
      have hm2 : e2.mem = w.mem := by rw [he2_eq, mem_setPC, he1_mem]
      simp only [MachineState.setHalfword, MachineState.setMem, MachineState.getMem, hm2]; rfl
    have htw : readBuf32 t OUT_BUF = readBuf32 (w.setHalfword (BitVec.ofNat 64 (OUT_BUF + 30)) 0) OUT_BUF :=
      readBuffer_congr t (w.setHalfword (BitVec.ofNat 64 (OUT_BUF + 30)) 0) OUT_BUF 32
        (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, htm])
    have hres_eq : readBuf32 t OUT_BUF = (if x29 = 14 then ans else wideStore ans) := by
      simp only [h14, ↓reduceIte]
      exact htw.trans ((sh_zero_hi16_effect w OUT_BUF (by unfold OUT_BUF CheckHard.OUT_BUF; decide) (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num)).trans
        (congrArg wideStore (writeBits_readBuf32 c1 ans (by norm_num [OUT_BUF, CheckHard.OUT_BUF, COMPRESSION_OUTPUT_LENGTH, MEM_CAP]))))
    refine ⟨t, 11, 18, pt, hres_eq,
      by decide, by decide,
      fun r h7 h10 h12 => (getReg_jal_x0 e3 _ r).trans ((reg_sh e2 _ _ _ r).trans (by rw [he2_eq, getReg_pc4]; exact he1_reg r h7 h10 h12)),
      fun b hb hbd => by
        have hg : t.getByte (BitVec.ofNat 64 b) = (w.setHalfword (BitVec.ofNat 64 (OUT_BUF + 30)) 0).getByte (BitVec.ofNat 64 b) := by
          simp [MachineState.getByte, MachineState.getMem, htm]
        rw [hg, getByte_setHalfword_lt w (OUT_BUF + 30) 0 b (by unfold OUT_BUF CheckHard.OUT_BUF; decide)
            (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num) hb,
            if_neg (by norm_num [OUT_BUF, CheckHard.OUT_BUF] at hbd ⊢; omega),
            if_neg (by norm_num [OUT_BUF, CheckHard.OUT_BUF] at hbd ⊢; omega),
            writeBits_getByte_lt c1 OUT_BUF ans b (by norm_num [OUT_BUF, CheckHard.OUT_BUF, COMPRESSION_OUTPUT_LENGTH]) hb,
            if_neg (by norm_num [OUT_BUF, CheckHard.OUT_BUF, COMPRESSION_OUTPUT_LENGTH] at hbd ⊢; omega)]
        simp [MachineState.getByte, MachineState.getMem, hc1_mem],
      fun f => ?_⟩
    rw [show 11 + f = 8 + (1 + (1 + (1 + f))) by omega, hpre8 (1 + (1 + (1 + f))),
        eval_record_step_one oracle e1 e2 _ _ hf574 (ord_beq e1 _ _ _),
        eval_record_step_one oracle e2 e3 _ _ (fetch_levelDispatchInstrs 2 (by decide) e2 (by rw [pe2]))
          (ord_sh e2 _ _ _
            (by rw [h30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show OUT_BUF + 30 < 2 ^ 64 by norm_num [OUT_BUF, CheckHard.OUT_BUF])]; norm_num [OUT_BUF, CheckHard.OUT_BUF])
            (by rw [h30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show OUT_BUF + 30 < 2 ^ 64 by norm_num [OUT_BUF, CheckHard.OUT_BUF])]; norm_num [OUT_BUF, CheckHard.OUT_BUF, MEM_CAP])),
        eval_record_step_one oracle e3 t _ _ (fetch_levelDispatchInstrs 3 (by decide) e3 (by rw [pe3])) (ord_jal e3 _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge, hcc,
        show instructionCycles (.base (levelDispatchInstrs.getD 1 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 2 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 3 .EBREAK)) = 1 by decide +kernel]
      exact Prod.ext (Prod.ext (by simp only [Execution.charge, Nat.zero_add, ← Nat.add_assoc]) rfl) rfl

/-- `ch[232] -> 577..581 -> 621` when `x29 = 9` (`6` steps / `6` cycles / `0` calls). -/
private theorem low_to_narrow9_run (s : MachineState)
    (hpc : s.pc = wordPC 232)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 9) :
    ∃ t : MachineState,
      t.pc = wordPC 621 ∧
      t.getReg .x10 = BitVec.ofNat 64 PAIR_BUF ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧
      (∀ f : Nat, execute cimg (6 + f) s false =
        (do let z ← execute cimg f t false; pure (z.charge 6 0))) := by
  let j1 := execInstrBr s (.JAL .x0 (BitVec.ofNat 21 1380))
  let d1 := execInstrBr j1 (.ADDI .x10 .x24 (BitVec.ofNat 12 0))
  let d2 := execInstrBr d1 (.ADDI .x7 .x0 (BitVec.ofNat 12 10))
  let d3 := execInstrBr d2 (.BGEU .x29 .x7 (BitVec.ofNat 13 6808))
  let d4 := execInstrBr d3 (.ADDI .x7 .x0 (BitVec.ofNat 12 9))
  let t := execInstrBr d4 (.BEQ .x29 .x7 (BitVec.ofNat 13 160))
  have pj1 : j1.pc = wordPC 577 := by
    rw [pc_jal_x0 s, hpc]; exact se21_pos_at 232 1380 577 (by decide) (by decide) (by decide) (by decide)
  have pd1 : d1.pc = wordPC 578 := pc_addi j1 _ _ _ 577 pj1
  have pd2 : d2.pc = wordPC 579 := pc_addi d1 _ _ _ 578 pd1
  have hlt : BitVec.ult (d2.getReg .x29) (d2.getReg .x7) = true := by
    rw [reg_addi_ne d1 .x7 .x0 _ .x29 (by decide), reg_addi_ne j1 .x10 .x24 _ .x29 (by decide),
        getReg_jal_x0 s _ .x29, hx29, reg_addi_eq d1 .x7 .x0 _ (by decide), getReg_x0,
        se12_ofNat_lt 10 (by omega), show (0 : Word) + 10#64 = BitVec.ofNat 64 10 from rfl,
        bv_ult_iff_nat 9 10 (by decide) (by decide)]; decide
  have hd3_eq : d3 = d2.setPC (d2.pc + 4) := bgeu_not_eq d2 .x29 .x7 _ hlt
  have pd3 : d3.pc = wordPC 580 := by rw [hd3_eq, pc_setPC, pd2, wordPC_add4]
  have pd4 : d4.pc = wordPC 581 := pc_addi d3 _ _ _ 580 pd3
  have hd4_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → d4.getReg r = s.getReg r := fun r h7 h10 =>
    (reg_addi_ne d3 .x7 .x0 _ r h7).trans (by
      rw [hd3_eq, getReg_pc4]
      exact (reg_addi_ne d1 .x7 .x0 _ r h7).trans ((reg_addi_ne j1 .x10 .x24 _ r h10).trans (getReg_jal_x0 s _ r)))
  have heq : d4.getReg .x29 = d4.getReg .x7 := by
    rw [hd4_reg .x29 (by decide) (by decide), hx29, reg_addi_eq d3 .x7 .x0 _ (by decide),
        getReg_x0, se12_ofNat_lt 9 (by omega), show (0 : Word) + 9#64 = BitVec.ofNat 64 9 from rfl]
  have ht_eq : t = d4.setPC (d4.pc + signExtend13 (BitVec.ofNat 13 160)) := beq_taken_eq d4 .x29 .x7 _ heq
  have pt : t.pc = wordPC 621 := by
    rw [ht_eq, pc_setPC, pd4, se13_ofNat_lt 160 (by omega)]; rfl
  refine ⟨t, pt,
    by rw [ht_eq, getReg_pc4, reg_addi_ne d3 .x7 .x0 _ .x10 (by decide), hd3_eq, getReg_pc4,
           reg_addi_ne d1 .x7 .x0 _ .x10 (by decide), reg_addi_eq j1 .x10 .x24 _ (by decide),
           getReg_jal_x0 s _ .x24, hx24, se12_ofNat_lt 0 (by omega), BitVec.add_zero],
    fun r h7 h10 => by rw [ht_eq, getReg_pc4]; exact hd4_reg r h7 h10,
    by rw [ht_eq, mem_setPC, mem_addi d3, hd3_eq, mem_setPC, mem_addi d1, mem_addi j1, mem_jal_x0 s],
    fun f => ?_⟩
  rw [show 6 + f = 1 + (1 + (1 + (1 + (1 + (1 + f))))) by omega,
      exec_step_one s j1 _ _ (fetch_levelHighInstrs 84 (by decide) s (by rw [hpc])) (ord_jal s _ _),
      exec_step_one j1 d1 _ _ (fetch_levelDispatchInstrs 4 (by decide) j1 (by rw [pj1])) (ord_addi j1 _ _ _),
      exec_step_one d1 d2 _ _ (fetch_levelDispatchInstrs 5 (by decide) d1 (by rw [pd1])) (ord_addi d1 _ _ _),
      exec_step_one d2 d3 _ _ (fetch_levelDispatchInstrs 6 (by decide) d2 (by rw [pd2])) (ord_bgeu d2 _ _ _),
      exec_step_one d3 d4 _ _ (fetch_levelDispatchInstrs 7 (by decide) d3 (by rw [pd3])) (ord_addi d3 _ _ _),
      exec_step_one d4 t _ _ (fetch_levelDispatchInstrs 8 (by decide) d4 (by rw [pd4])) (ord_beq d4 _ _ _)]
  simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl

/-- `ch[232] -> 577..588 -> 1585` when `1 ≤ x29 ≤ 8` (`12`/`13` steps, `0` calls). -/
private theorem low_to_hard_run (s : MachineState) (x29 node : Nat)
    (hlo : 1 ≤ x29) (hhi : x29 ≤ 8) (hnode : node < 2 ^ 64)
    (hpc : s.pc = wordPC 232)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 node)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 x29) :
    ∃ (t : MachineState) (steps : Nat),
      t.pc = wordPC 1585 ∧
      t.getReg .x10 = BitVec.ofNat 64 PAIR_BUF ∧
      t.getReg .x28 = BitVec.ofNat 64 (PAIR_BUF + (if node % 2 = 1 then 28 else 60)) ∧
      steps ≤ 13 ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x28 → t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧
      (∀ f : Nat, execute cimg (steps + f) s false =
        (do let z ← execute cimg f t false; pure (z.charge steps 0))) := by
  let j1 := execInstrBr s (.JAL .x0 (BitVec.ofNat 21 1380))
  let d1 := execInstrBr j1 (.ADDI .x10 .x24 (BitVec.ofNat 12 0))
  let d2 := execInstrBr d1 (.ADDI .x7 .x0 (BitVec.ofNat 12 10))
  let d3 := execInstrBr d2 (.BGEU .x29 .x7 (BitVec.ofNat 13 6808))
  let d4 := execInstrBr d3 (.ADDI .x7 .x0 (BitVec.ofNat 12 9))
  let d5 := execInstrBr d4 (.BEQ .x29 .x7 (BitVec.ofNat 13 160))
  have pj1 : j1.pc = wordPC 577 := by
    rw [pc_jal_x0 s, hpc]; exact se21_pos_at 232 1380 577 (by decide) (by decide) (by decide) (by decide)
  have pd1 : d1.pc = wordPC 578 := pc_addi j1 _ _ _ 577 pj1
  have pd2 : d2.pc = wordPC 579 := pc_addi d1 _ _ _ 578 pd1
  have hlt10 : BitVec.ult (d2.getReg .x29) (d2.getReg .x7) = true := by
    rw [reg_addi_ne d1 .x7 .x0 _ .x29 (by decide), reg_addi_ne j1 .x10 .x24 _ .x29 (by decide),
        getReg_jal_x0 s _ .x29, hx29, reg_addi_eq d1 .x7 .x0 _ (by decide), getReg_x0,
        se12_ofNat_lt 10 (by omega), show (0 : Word) + 10#64 = BitVec.ofNat 64 10 from rfl, bv_ult_iff_nat x29 10 (by omega) (by decide)]
    omega
  have hd3_eq : d3 = d2.setPC (d2.pc + 4) := bgeu_not_eq d2 .x29 .x7 _ hlt10
  have pd3 : d3.pc = wordPC 580 := by rw [hd3_eq, pc_setPC, pd2, wordPC_add4]
  have pd4 : d4.pc = wordPC 581 := pc_addi d3 _ _ _ 580 pd3
  have hd4_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → d4.getReg r = s.getReg r := fun r h7 h10 =>
    (reg_addi_ne d3 .x7 .x0 _ r h7).trans (by
      rw [hd3_eq, getReg_pc4]
      exact (reg_addi_ne d1 .x7 .x0 _ r h7).trans ((reg_addi_ne j1 .x10 .x24 _ r h10).trans (getReg_jal_x0 s _ r)))
  have hne9 : d4.getReg .x29 ≠ d4.getReg .x7 := by
    rw [hd4_reg .x29 (by decide) (by decide), hx29, reg_addi_eq d3 .x7 .x0 _ (by decide),
        getReg_x0, se12_ofNat_lt 9 (by omega), show (0 : Word) + 9#64 = BitVec.ofNat 64 9 from rfl]
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x29 < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 9 < 2 ^ 64)] at ht
    omega
  have hd5_eq : d5 = d4.setPC (d4.pc + 4) := beq_not_eq d4 .x29 .x7 _ hne9
  have pd5 : d5.pc = wordPC 582 := by rw [hd5_eq, pc_setPC, pd4, wordPC_add4]
  let d6 := execInstrBr d5 (.ANDI .x7 .x6 (BitVec.ofNat 12 1))
  let d7 := execInstrBr d6 (.ADDI .x28 .x24 (BitVec.ofNat 12 60))
  let d8 := execInstrBr d7 (.BEQ .x7 .x0 (BitVec.ofNat 13 8))
  have pd6 : d6.pc = wordPC 583 := pc_andi d5 _ _ _ 582 pd5
  have pd7 : d7.pc = wordPC 584 := pc_addi d6 _ _ _ 583 pd6
  have hd7_7 : d7.getReg .x7 = BitVec.ofNat 64 (node % 2) := by
    rw [reg_addi_ne d6 .x28 .x24 _ .x7 (by decide), reg_andi_eq d5 .x7 .x6 _ (by decide),
        hd5_eq, getReg_pc4, hd4_reg .x6 (by decide) (by decide), hx6,
        se12_ofNat_lt 1 (by omega), bv_and_ofNat node 1 hnode (by decide)]
    congr 1; exact Nat.and_two_pow_sub_one_eq_mod node 1
  have hd7_10 : d7.getReg .x10 = BitVec.ofNat 64 PAIR_BUF := by
    rw [reg_addi_ne d6 .x28 .x24 _ .x10 (by decide), reg_andi_ne d5 .x7 .x6 _ .x10 (by decide),
        hd5_eq, getReg_pc4, reg_addi_ne d3 .x7 .x0 _ .x10 (by decide), hd3_eq, getReg_pc4,
        reg_addi_ne d1 .x7 .x0 _ .x10 (by decide), reg_addi_eq j1 .x10 .x24 _ (by decide),
        getReg_jal_x0 s _ .x24, hx24, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hd7_24 : d7.getReg .x24 = BitVec.ofNat 64 PAIR_BUF :=
    (reg_addi_ne d6 .x28 .x24 _ .x24 (by decide)).trans
      ((reg_andi_ne d5 .x7 .x6 _ .x24 (by decide)).trans (by rw [hd5_eq, getReg_pc4]; exact (hd4_reg .x24 (by decide) (by decide)).trans hx24))
  have hd7_28 : d7.getReg .x28 = BitVec.ofNat 64 (PAIR_BUF + 60) := by
    rw [reg_addi_eq d6 .x28 .x24 _ (by decide), reg_andi_ne d5 .x7 .x6 _ .x24 (by decide),
        hd5_eq, getReg_pc4, hd4_reg .x24 (by decide) (by decide), hx24, se12_ofNat_lt 60 (by omega)]
    exact bv_add_ofNat PAIR_BUF 60 (by unfold PAIR_BUF CheckHard.PAIR_BUF; norm_num)
  have hd7_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x28 → d7.getReg r = s.getReg r := fun r h7 h10 h28 =>
    (reg_addi_ne d6 .x28 .x24 _ r h28).trans
      ((reg_andi_ne d5 .x7 .x6 _ r h7).trans (by rw [hd5_eq, getReg_pc4]; exact hd4_reg r h7 h10))
  have hd7_mem : d7.mem = s.mem :=
    (mem_addi d6 _ _ _).trans ((mem_andi d5 _ _ _).trans (by
      rw [hd5_eq, mem_setPC, mem_addi d3, hd3_eq, mem_setPC, mem_addi d1, mem_addi j1, mem_jal_x0 s]))
  -- Shared exit `ch[586..588]` (`3` steps -> `1585`, regardless of whether `x29 = 1`).
  have h586 : ∀ (u : MachineState),
      u.pc = wordPC 586 → u.getReg .x29 = BitVec.ofNat 64 x29 →
      ∃ t : MachineState,
        t.pc = wordPC 1585 ∧
        (∀ r, r ≠ .x7 → t.getReg r = u.getReg r) ∧
        t.mem = u.mem ∧
        (∀ f : Nat, execute cimg (3 + f) u false =
          (do let z ← execute cimg f t false; pure (z.charge 3 0))) := fun u upc u29 => by
    let g1 := execInstrBr u (.ADDI .x7 .x0 (BitVec.ofNat 12 1))
    let g2 := execInstrBr g1 (.BEQ .x29 .x7 (BitVec.ofNat 13 4))
    have pg1 : g1.pc = wordPC 587 := pc_addi u _ _ _ 586 upc
    have pg2 : g2.pc = wordPC 588 := by
      by_cases h1 : x29 = 1
      · have heq : g1.getReg .x29 = g1.getReg .x7 := by
          rw [reg_addi_ne u .x7 .x0 _ .x29 (by decide), u29, h1,
              reg_addi_eq u .x7 .x0 _ (by decide), getReg_x0, se12_ofNat_lt 1 (by omega)]; rfl
        dsimp only [g2]
        rw [beq_taken_eq g1 .x29 .x7 _ heq, pc_setPC, pg1, se13_ofNat_lt 4 (by omega)]; rfl
      · have hne : g1.getReg .x29 ≠ g1.getReg .x7 := by
          rw [reg_addi_ne u .x7 .x0 _ .x29 (by decide), u29,
              reg_addi_eq u .x7 .x0 _ (by decide), getReg_x0, se12_ofNat_lt 1 (by omega)]
          intro h; have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat] at ht
          change x29 % 2 ^ 64 = (0 + 1#64 : Word).toNat at ht
          rw [Nat.mod_eq_of_lt (by omega : x29 < 2 ^ 64)] at ht
          exact h1 ht
        dsimp only [g2]
        rw [beq_not_eq g1 .x29 .x7 _ hne, pc_setPC, pg1, wordPC_add4]
    have hg2_reg : ∀ r, r ≠ .x7 → g2.getReg r = u.getReg r := fun r h7 => by
      have hsame : g2.getReg r = g1.getReg r := by
        by_cases hb : g1.getReg .x29 = g1.getReg .x7
        · rw [show g2 = g1.setPC (g1.pc + signExtend13 (BitVec.ofNat 13 4)) from beq_taken_eq g1 .x29 .x7 _ hb, getReg_pc4]
        · rw [show g2 = g1.setPC (g1.pc + 4) from beq_not_eq g1 .x29 .x7 _ hb, getReg_pc4]
      exact hsame.trans (reg_addi_ne u .x7 .x0 _ r h7)
    have hg2_mem : g2.mem = u.mem := by
      have hsame : g2.mem = g1.mem := by
        by_cases hb : g1.getReg .x29 = g1.getReg .x7
        · rw [show g2 = g1.setPC (g1.pc + signExtend13 (BitVec.ofNat 13 4)) from beq_taken_eq g1 .x29 .x7 _ hb, mem_setPC]
        · rw [show g2 = g1.setPC (g1.pc + 4) from beq_not_eq g1 .x29 .x7 _ hb, mem_setPC]
      exact hsame.trans (mem_addi u _ _ _)
    let t := execInstrBr g2 (.JAL .x0 (BitVec.ofNat 21 3988))
    have pt : t.pc = wordPC 1585 := by
      rw [pc_jal_x0 g2, pg2]; exact se21_pos_at 588 3988 1585 (by decide) (by decide) (by decide) (by decide)
    refine ⟨t, pt, fun r h7 => (getReg_jal_x0 g2 _ r).trans (hg2_reg r h7), (mem_jal_x0 g2 _).trans hg2_mem, fun f => ?_⟩
    rw [show 3 + f = 1 + (1 + (1 + f)) by omega,
        exec_step_one u g1 _ _ (fetch_levelDispatchInstrs 13 (by decide) u (by rw [upc])) (ord_addi u _ _ _),
        exec_step_one g1 g2 _ _ (fetch_levelDispatchInstrs 14 (by decide) g1 (by rw [pg1])) (ord_beq g1 _ _ _),
        exec_step_one g2 t _ _ (fetch_levelDispatchInstrs 15 (by decide) g2 (by rw [pg2])) (ord_jal g2 _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  have hpre8 : ∀ f : Nat, execute cimg (8 + f) s false =
      (do let z ← execute cimg f d7 false; pure (z.charge 8 0)) := fun f => by
    rw [show 8 + f = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + f))))))) by omega,
        exec_step_one s j1 _ _ (fetch_levelHighInstrs 84 (by decide) s (by rw [hpc])) (ord_jal s _ _),
        exec_step_one j1 d1 _ _ (fetch_levelDispatchInstrs 4 (by decide) j1 (by rw [pj1])) (ord_addi j1 _ _ _),
        exec_step_one d1 d2 _ _ (fetch_levelDispatchInstrs 5 (by decide) d1 (by rw [pd1])) (ord_addi d1 _ _ _),
        exec_step_one d2 d3 _ _ (fetch_levelDispatchInstrs 6 (by decide) d2 (by rw [pd2])) (ord_bgeu d2 _ _ _),
        exec_step_one d3 d4 _ _ (fetch_levelDispatchInstrs 7 (by decide) d3 (by rw [pd3])) (ord_addi d3 _ _ _),
        exec_step_one d4 d5 _ _ (fetch_levelDispatchInstrs 8 (by decide) d4 (by rw [pd4])) (ord_beq d4 _ _ _),
        exec_step_one d5 d6 _ _ (fetch_levelDispatchInstrs 9 (by decide) d5 (by rw [pd5])) (ord_andi d5 _ _ _),
        exec_step_one d6 d7 _ _ (fetch_levelDispatchInstrs 10 (by decide) d6 (by rw [pd6])) (ord_addi d6 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  have hf584 := fetch_levelDispatchInstrs 11 (by decide) d7 (by rw [pd7])
  by_cases he : node % 2 = 0
  · have h0 : node % 2 ≠ 1 := by omega
    have heq : d7.getReg .x7 = d7.getReg .x0 := by rw [hd7_7, he, getReg_x0]; rfl
    have hd8_eq : d8 = d7.setPC (d7.pc + signExtend13 (BitVec.ofNat 13 8)) := beq_taken_eq d7 .x7 .x0 _ heq
    have pd8 : d8.pc = wordPC 586 := by rw [hd8_eq, pc_setPC, pd7, se13_ofNat_lt 8 (by omega)]; rfl
    obtain ⟨t, pt, treg, tmem, trun⟩ := h586 d8 pd8 (by rw [hd8_eq, getReg_pc4, hd7_reg .x29 (by decide) (by decide) (by decide), hx29])
    refine ⟨t, 12, pt, by rw [treg .x10 (by decide), hd8_eq, getReg_pc4, hd7_10],
      by rw [if_neg h0, treg .x28 (by decide), hd8_eq, getReg_pc4, hd7_28], by decide,
      fun r h7 h10 h28 => (treg r h7).trans (by rw [hd8_eq, getReg_pc4]; exact hd7_reg r h7 h10 h28),
      tmem.trans (by rw [hd8_eq, mem_setPC, hd7_mem]),
      fun f => ?_⟩
    rw [show 12 + f = 8 + (1 + (3 + f)) by omega, hpre8,
        exec_step_one d7 d8 _ _ hf584 (ord_beq d7 _ _ _), trun f]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  · have h1 : node % 2 = 1 := by omega
    have hne : d7.getReg .x7 ≠ d7.getReg .x0 := by
      rw [hd7_7, h1, getReg_x0]; intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat] at ht; change 1 % 2 ^ 64 = 0 at ht; omega
    have hd8_eq : d8 = d7.setPC (d7.pc + 4) := beq_not_eq d7 .x7 .x0 _ hne
    have pd8 : d8.pc = wordPC 585 := by rw [hd8_eq, pc_setPC, pd7, wordPC_add4]
    let d9 := execInstrBr d8 (.ADDI .x28 .x24 (BitVec.ofNat 12 28))
    have pd9 : d9.pc = wordPC 586 := pc_addi d8 _ _ _ 585 pd8
    have hd9_28 : d9.getReg .x28 = BitVec.ofNat 64 (PAIR_BUF + 28) := by
      rw [reg_addi_eq d8 .x28 .x24 _ (by decide), hd8_eq, getReg_pc4, hd7_24, se12_ofNat_lt 28 (by omega)]
      exact bv_add_ofNat PAIR_BUF 28 (by unfold PAIR_BUF CheckHard.PAIR_BUF; norm_num)
    obtain ⟨t, pt, treg, tmem, trun⟩ := h586 d9 pd9 ((reg_addi_ne d8 .x28 .x24 _ .x29 (by decide)).trans
      (by rw [hd8_eq, getReg_pc4, hd7_reg .x29 (by decide) (by decide) (by decide), hx29]))
    refine ⟨t, 13, pt, by rw [treg .x10 (by decide), reg_addi_ne d8 .x28 .x24 _ .x10 (by decide), hd8_eq, getReg_pc4, hd7_10],
      by rw [if_pos h1, treg .x28 (by decide), hd9_28], by decide,
      fun r h7 h10 h28 => (treg r h7).trans ((reg_addi_ne d8 .x28 .x24 _ r h28).trans (by rw [hd8_eq, getReg_pc4]; exact hd7_reg r h7 h10 h28)),
      tmem.trans ((mem_addi d8 _ _ _).trans (by rw [hd8_eq, mem_setPC, hd7_mem])),
      fun f => ?_⟩
    rw [show 13 + f = 8 + (1 + (1 + (3 + f))) by omega, hpre8,
        exec_step_one d7 d8 _ _ hf584 (ord_beq d7 _ _ _),
        exec_step_one d8 d9 _ _ (fetch_levelDispatchInstrs 12 (by decide) d8 (by rw [pd8])) (ord_addi d8 _ _ _),
        trun f]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl

/-- Framed variant of `CheckHard.hard_dispatch_d15` (`ch[1585..1827]`, `19` steps/cycles, `0` calls)
exposing the exact `mem` frame `∀ a ≠ sibBase + 24, t.getMem a = s.getMem a`. -/
private theorem hard_dispatch_d15_framed (oracle : Oracle) (s : MachineState) (node : Nat)
    (hpc : s.pc = wordPC 1585)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 8)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (PAIR_BUF + (if node % 2 = 1 then 28 else 60))) :
    let sibBase := PAIR_BUF + (if node % 2 = 1 then 0 else 32)
    let othBase := PAIR_BUF + (if node % 2 = 1 then 32 else 0)
    ∃ t : MachineState,
      t.pc = wordPC 621 ∧
      readBuf32 t sibBase = BitVec.ofNat 256 (low 238 (readBuf32 s sibBase)) ∧
      readBuf32 t othBase = readBuf32 s othBase ∧
      readBuf32 t OUT_BUF = readBuf32 s OUT_BUF ∧
      (∀ r, r ≠ .x7 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ a, a ≠ BitVec.ofNat 64 (sibBase + 24) → t.getMem a = s.getMem a) ∧
      (∀ f : Nat,
        let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
        checkEvaluation oracle (recordRows (execute cimg (19 + f) s false)) =
          ((rest.1.1.charge 19 0, rest.1.2), rest.2)) := by
  intro sibBase othBase
  obtain ⟨u, upc, ureg, umem, urun⟩ :=
    hard_skip_arms oracle s 8 7 0 5 (by decide) (by decide) hpc hx29 (fun a _ ha => by omega) (by norm_num)
  have hupc : u.pc = wordPC 1823 := by simpa using upc
  have hux28 : u.getReg .x28 = BitVec.ofNat 64 (sibBase + 28) := by
    rw [ureg .x28 (by decide), hx28]; congr 1; dsimp only [sibBase]; split <;> omega
  have hfmask : ∀ j < 4, ∀ w : MachineState, w.pc = wordPC (1823 + j) →
      fetch cimg w = some (.base (([
        .LHU .x31 .x28 (BitVec.ofNat 12 0),
        .SLLI .x31 .x31 (BitVec.ofNat 6 50),
        .SRLI .x31 .x31 (BitVec.ofNat 6 50),
        .SW .x28 .x31 (BitVec.ofNat 12 0)
      ] : List Instr).getD j .EBREAK)) := fun j hj w wpc => by
    have hf := fetch_hardDispatchInstrs (238 + j) (by omega) w (by rw [wpc]; congr 1; omega)
    interval_cases j <;> simpa [hardDispatchInstrs] using hf
  obtain ⟨v, vpc, hv_sib, hv_reg, hv_mem, hv_run⟩ :=
    mask_tail_run u sibBase 28 50 1823 238 hfmask hupc hux28
      (by dsimp only [sibBase]; unfold PAIR_BUF CheckHard.PAIR_BUF; split <;> norm_num) rfl (by decide) (by decide)
      (by dsimp only [sibBase]; unfold PAIR_BUF CheckHard.PAIR_BUF MEM_CAP; split <;> norm_num)
  have hvpc' : v.pc = wordPC 1827 := by simpa using vpc
  have hfjal : fetch cimg v = some (.base (.JAL .x0 (BitVec.ofNat 21 2092328))) := by
    have hf := fetch_hardDispatchInstrs 242 (by decide) v hvpc'
    simpa [hardDispatchInstrs] using hf
  let t := execInstrBr v (.JAL .x0 (BitVec.ofNat 21 2092328))
  have htpc : t.pc = wordPC 621 := by rw [pc_jal_x0 v, hvpc']; exact se21_d15_621
  have htm : t.mem = v.mem := mem_jal_x0 v _
  have hmem_t : ∀ a, a ≠ BitVec.ofNat 64 (sibBase + 24) → t.getMem a = s.getMem a := fun a hne => by
    have h1 : t.getMem a = v.getMem a := by simp only [MachineState.getMem, htm]
    exact h1.trans ((hv_mem a hne).trans (by simp only [MachineState.getMem, umem]))
  have hrun0 : checkEvaluation oracle (recordRows (execute cimg 19 s false)) =
      ((⟨.unfinished, t, 19, 0⟩, []), 0) := by
    rw [show (19 : Nat) = 2 * (7 - 0) + 5 by decide, urun,
        show (5 : Nat) = 4 + 1 by decide,
        eval_record_exec_bind oracle u v 4 0 4 hv_run 1,
        eval_record_step_one oracle v t _ 0 hfjal (ord_jal v _ _)]
    unfold execute
    simp only [record_rows_pure, check_evaluation_pure, Execution.charge, instructionCycles, Nat.add_zero]
  refine ⟨t, htpc,
    by unfold readBuf32 at hv_sib ⊢
       rw [readBuffer_congr t v sibBase 32 (fun _ _ => by simp only [MachineState.getByte, MachineState.getMem, htm]),
           hv_sib, readBuffer_congr u s sibBase 32 (fun _ _ => by simp only [MachineState.getByte, MachineState.getMem, umem])],
    readBuffer_congr t s othBase 32 (fun i hi => by
      unfold MachineState.getByte; apply congrArg (fun w => extractByte w _)
      apply hmem_t
      rw [alignToDword_ofNat_lt _ (by dsimp only [othBase]; unfold PAIR_BUF CheckHard.PAIR_BUF; split <;> omega)]
      intro heq; have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by dsimp only [othBase]; unfold PAIR_BUF CheckHard.PAIR_BUF; split <;> omega : othBase + i - (othBase + i) % 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by dsimp only [sibBase]; unfold PAIR_BUF CheckHard.PAIR_BUF; split <;> omega : sibBase + 24 < 2 ^ 64)] at this
      dsimp only [othBase, sibBase] at this; unfold PAIR_BUF CheckHard.PAIR_BUF at this; split at this <;> omega),
    readBuffer_congr t s OUT_BUF 32 (fun i hi => by
      unfold MachineState.getByte; apply congrArg (fun w => extractByte w _)
      apply hmem_t
      rw [alignToDword_ofNat_lt _ (by unfold OUT_BUF CheckHard.OUT_BUF; omega)]
      intro heq; have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold OUT_BUF CheckHard.OUT_BUF; omega : OUT_BUF + i - (OUT_BUF + i) % 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by dsimp only [sibBase]; unfold PAIR_BUF CheckHard.PAIR_BUF; split <;> omega : sibBase + 24 < 2 ^ 64)] at this
      dsimp only [sibBase] at this; unfold OUT_BUF CheckHard.OUT_BUF PAIR_BUF CheckHard.PAIR_BUF at this; split at this <;> omega),
    fun r h7 h31 => (getReg_jal_x0 v _ r).trans ((hv_reg r h31).trans (ureg r h7)),
    hmem_t,
    fun f => by simpa only [List.nil_append, Nat.zero_add] using eval_record_add oracle s t 19 f 19 0 [] hrun0⟩

/-- `ch[236..239]`: `x21 += x30 (=32)`, `x6 >>>= 1`, `x29 -= 1`, `BNE x29, x0 -> 63` (else `240`). -/
private theorem level_tail_step (s : MachineState) (x29 node sibSrc : Nat)
    (hlo : 1 ≤ x29) (hhi : x29 ≤ 14) (hnode : node < 2 ^ 64) (hfit : sibSrc + 32 < 2 ^ 64)
    (hpc : s.pc = wordPC 236)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 node)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sibSrc)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 x29)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 32) :
    ∃ t : MachineState,
      t.pc = (if x29 = 1 then wordPC 240 else wordPC 63) ∧
      t.getReg .x6 = BitVec.ofNat 64 (node / 2) ∧
      t.getReg .x21 = BitVec.ofNat 64 (sibSrc + 32) ∧
      t.getReg .x29 = BitVec.ofNat 64 (x29 - 1) ∧
      (∀ r, r ≠ .x6 → r ≠ .x21 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧
      (∀ f : Nat, execute cimg (4 + f) s false =
        (do let z ← execute cimg f t false; pure (z.charge 4 0))) := by
  let a1 := execInstrBr s (.ADD .x21 .x21 .x30)
  let a2 := execInstrBr a1 (.SRLI .x6 .x6 (BitVec.ofNat 6 1))
  let a3 := execInstrBr a2 (.ADDI .x29 .x29 (BitVec.ofNat 12 4095))
  let t := execInstrBr a3 (.BNE .x29 .x0 (BitVec.ofNat 13 7488))
  have pa1 : a1.pc = wordPC 237 := pc_add_reg s _ _ _ 236 hpc
  have pa2 : a2.pc = wordPC 238 := pc_srli a1 _ _ _ 237 pa1
  have pa3 : a3.pc = wordPC 239 := pc_addi a2 _ _ _ 238 pa2
  have h21_1 : a1.getReg .x21 = BitVec.ofNat 64 (sibSrc + 32) := by
    rw [reg_add_eq s .x21 .x21 .x30 (by decide), hx21, hx30]; exact bv_add_ofNat sibSrc 32 hfit
  have h6_2 : a2.getReg .x6 = BitVec.ofNat 64 (node / 2) := by
    rw [reg_srli_eq a1 .x6 .x6 _ (by decide), reg_add_ne s .x21 .x21 .x30 .x6 (by decide), hx6,
        show (BitVec.ofNat 6 1).toNat = 1 from rfl, bv_shr_ofNat node 1 hnode]; rfl
  have h29_3 : a3.getReg .x29 = BitVec.ofNat 64 (x29 - 1) := by
    rw [reg_addi_eq a2 .x29 .x29 _ (by decide), reg_srli_ne a1 .x6 .x6 _ .x29 (by decide),
        reg_add_ne s .x21 .x21 .x30 .x29 (by decide), hx29]
    exact bv_sub_ofNat x29 1 hlo (by omega) (by decide) (by decide)
  have h21_3 : a3.getReg .x21 = BitVec.ofNat 64 (sibSrc + 32) :=
    (reg_addi_ne a2 .x29 .x29 _ .x21 (by decide)).trans ((reg_srli_ne a1 .x6 .x6 _ .x21 (by decide)).trans h21_1)
  have h6_3 : a3.getReg .x6 = BitVec.ofNat 64 (node / 2) :=
    (reg_addi_ne a2 .x29 .x29 _ .x6 (by decide)).trans h6_2
  have ha3_reg : ∀ r, r ≠ .x6 → r ≠ .x21 → r ≠ .x29 → a3.getReg r = s.getReg r := fun r h6 h21 h29 =>
    (reg_addi_ne a2 .x29 .x29 _ r h29).trans
      ((reg_srli_ne a1 .x6 .x6 _ r h6).trans (reg_add_ne s .x21 .x21 .x30 r h21))
  have ha3_mem : a3.mem = s.mem := (mem_addi a2 _ _ _).trans ((mem_srli a1 _ _ _).trans (mem_add s _ _ _))
  have ht_pc : t.pc = (if x29 = 1 then wordPC 240 else wordPC 63) := by
    by_cases h1 : x29 = 1
    · have heq : a3.getReg .x29 = a3.getReg .x0 := by
        rw [h29_3, h1, getReg_x0]; rfl
      have ht_eq : t = a3.setPC (a3.pc + 4) :=
        bne_not_eq a3 .x29 .x0 (BitVec.ofNat 13 7488) heq
      rw [if_pos h1, ht_eq, pc_setPC, pa3, wordPC_add4]
    · have hlt64 : x29 - 1 < 2 ^ 64 := by omega
      have hne : a3.getReg .x29 ≠ a3.getReg .x0 := by
        rw [h29_3, getReg_x0]; intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht
        change x29 - 1 = 0 at ht; omega
      have ht_eq : t = a3.setPC (a3.pc + signExtend13 (BitVec.ofNat 13 7488)) :=
        bne_taken_eq a3 .x29 .x0 (BitVec.ofNat 13 7488) hne
      rw [if_neg h1, ht_eq, pc_setPC, pa3]
      exact se13_neg_at 239 704 (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht_eq_cases : t = a3.setPC (a3.pc + signExtend13 (BitVec.ofNat 13 7488)) ∨ t = a3.setPC (a3.pc + 4) := by
    by_cases hb : a3.getReg .x29 = a3.getReg .x0
    · exact Or.inr (bne_not_eq a3 .x29 .x0 _ hb)
    · exact Or.inl (bne_taken_eq a3 .x29 .x0 _ hb)
  have ht_reg : ∀ r, t.getReg r = a3.getReg r := fun r => by
    rcases ht_eq_cases with h | h <;> rw [h, getReg_pc4]
  have ht_mem : t.mem = a3.mem := by
    rcases ht_eq_cases with h | h <;> rw [h, mem_setPC]
  refine ⟨t, ht_pc, (ht_reg .x6).trans h6_3, (ht_reg .x21).trans h21_3, (ht_reg .x29).trans h29_3,
    fun r h6 h21 h29 => (ht_reg r).trans (ha3_reg r h6 h21 h29), ht_mem.trans ha3_mem, fun f => ?_⟩
  have h1 := exec_step_one s a1 _ (3 + f) (fetch_levelTailInstrs 0 (by decide) s (by rw [hpc])) (ord_add s _ _ _)
  have h2 := exec_step_one a1 a2 _ (2 + f) (fetch_levelTailInstrs 1 (by decide) a1 (by rw [pa1])) (ord_srli a1 _ _ _)
  have h3 := exec_step_one a2 a3 _ (1 + f) (fetch_levelTailInstrs 2 (by decide) a2 (by rw [pa2])) (ord_addi a2 _ _ _)
  have h4 := exec_step_one a3 t _ f (fetch_levelTailInstrs 3 (by decide) a3 (by rw [pa3])) (ord_bne a3 _ _ _)
  have hc0 : instructionCycles (.base (levelTailInstrs.getD 0 .EBREAK)) = 1 := by decide +kernel
  have hc1 : instructionCycles (.base (levelTailInstrs.getD 1 .EBREAK)) = 1 := by decide +kernel
  have hc2 : instructionCycles (.base (levelTailInstrs.getD 2 .EBREAK)) = 1 := by decide +kernel
  have hc3 : instructionCycles (.base (levelTailInstrs.getD 3 .EBREAK)) = 1 := by decide +kernel
  rw [show 4 + f = 1 + (3 + f) by omega, h1, show 3 + f = 1 + (2 + f) by omega, h2,
      show 2 + f = 1 + (1 + f) by omega, h3, h4]
  simp only [bind_assoc, pure_bind, charge_eq, hc0, hc1, hc2, hc3]

/-- Complete `level_step_run` (`ch[63..239]`, `x29 ∈ 1..14`, composing `hard_dispatch_d15_framed`,
`hard_dispatch_run`, and `narrow_tail_run`, exact `COMPRESSION_CYCLES = 8`). -/
theorem level_step_run (oracle : Oracle) (s : MachineState) (x29 node : Nat)
    (hlo : 1 ≤ x29) (hhi : x29 ≤ 14)
    (hcan : x29 ≤ 8 → Canonical (readBuf32 s OUT_BUF))
    (h9_hi16 : x29 = 9 → (readBuf32 s OUT_BUF).extractLsb' 240 16 = 0)
    (hpc : s.pc = wordPC 63)
    (hx5 : s.getReg .x5 = 0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 node)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112 + 32 * (14 - x29)))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 x29)
    (hnode : node < 2 ^ 23) :
    ∃ (t : MachineState) (rows_l : List PublicRow) (steps cyc : Nat),
      t.pc = (if x29 = 1 then wordPC 240 else wordPC 63) ∧
      t.getReg .x6 = BitVec.ofNat 64 (node / 2) ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112 + 32 * (14 - x29 + 1)) ∧
      t.getReg .x29 = BitVec.ofNat 64 (x29 - 1) ∧
      C7Step rows_l node (14 - x29) (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) ∧
      (x29 = 10 → (readBuf32 t OUT_BUF).extractLsb' 240 16 = 0) ∧
      (x29 ≤ 9 → Canonical (readBuf32 t OUT_BUF)) ∧
      steps ≤ 520 ∧ cyc ≤ 600 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x21 → r ≠ .x28 → r ≠ .x29 →
            r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < OUT_BUF ∨ PAIR_BUF + 64 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat,
        let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
        checkEvaluation oracle (recordRows (execute cimg (steps + f) s false)) =
          ((rest.1.1.charge cyc (levelCalls x29), rows_l ++ rest.1.2),
           levelCalls x29 + rest.2)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  let sibSrc := REC_BUF + 112 + 32 * (14 - x29)
  let h1 := execInstrBr s (.ADDI .x30 .x0 (BitVec.ofNat 12 13))
  let h2 := execInstrBr h1 (.BGEU .x29 .x30 (BitVec.ofNat 13 336))
  have ph1 : h1.pc = wordPC 64 := pc_addi s _ _ _ 63 hpc
  have hh1_29 : h1.getReg .x29 = BitVec.ofNat 64 x29 := (reg_addi_ne s .x30 .x0 _ .x29 (by decide)).trans hx29
  have hh1_30 : h1.getReg .x30 = BitVec.ofNat 64 13 := by
    rw [reg_addi_eq s .x30 .x0 _ (by decide), getReg_x0, se12_ofNat_lt 13 (by omega)]; rfl
  have hh1_reg : ∀ r, r ≠ .x30 → h1.getReg r = s.getReg r := fun r hr => reg_addi_ne s .x30 .x0 _ r hr
  have hh1_mem : h1.mem = s.mem := mem_addi s _ _ _
  have hf63 := fetch_levelHeadInstrs 3 (by decide) s (by rw [hpc])
  have hf64 := fetch_levelHeadInstrs 4 (by decide) h1 (by rw [ph1])
  have hhead_run : ∀ f : Nat, execute cimg (2 + f) s false =
      (do let z ← execute cimg f h2 false; pure (z.charge 2 0)) := fun f => by
    rw [show 2 + f = 1 + (1 + f) by omega,
        exec_step_one s h1 _ _ hf63 (ord_addi s _ _ _),
        exec_step_one h1 h2 _ _ hf64 (ord_bgeu h1 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  by_cases h13 : 13 ≤ x29
  · -- High arm: `x29 = 14` (`.full`) or `x29 = 13` (`.wide`).
    have hge : BitVec.ult (h1.getReg .x29) (h1.getReg .x30) ≠ true := by
      rw [hh1_29, hh1_30, ne_eq, bv_ult_iff_nat x29 13 (by omega) (by decide)]; omega
    have hh2_eq : h2 = h1.setPC (h1.pc + signExtend13 (BitVec.ofNat 13 336)) := bgeu_taken_eq h1 .x29 .x30 _ hge
    have ph2 : h2.pc = wordPC 148 := by rw [hh2_eq, pc_setPC, ph1, se13_ofNat_lt 336 (by omega)]; rfl
    have hh2_reg : ∀ r, r ≠ .x30 → h2.getReg r = s.getReg r := fun r hr => by rw [hh2_eq, getReg_pc4]; exact hh1_reg r hr
    have hh2_mem : h2.mem = s.mem := by rw [hh2_eq, mem_setPC, hh1_mem]
    obtain ⟨cp, st_cp, cp_pc, cp_30, cp_key, hst_cp, cp_reg, cp_fr, cp_run⟩ :=
      pair_copy_high_run h2 node sibSrc ph2
        ((hh2_reg .x6 (by decide)).trans hx6) ((hh2_reg .x21 (by decide)).trans hx21)
        ((hh2_reg .x23 (by decide)).trans hx23) ((hh2_reg .x24 (by decide)).trans hx24)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF PAIR_BUF CheckHard.PAIR_BUF; omega)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF MEM_CAP; omega) (by omega)
    have hkey_s : readBuf64 cp PAIR_BUF = pathPair node (readBuf32 s OUT_BUF) (readBuf32 s sibSrc) := by
      rw [cp_key]; unfold readBuf32
      rw [readBuffer_congr h2 s OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hh2_mem]),
          readBuffer_congr h2 s sibSrc 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hh2_mem])]
    obtain ⟨ec, st_ec, cy_ec, ec_pc, ec_out, hst_ec, hcy_ec, ec_reg, ec_fr, ec_run⟩ :=
      high_compress_run oracle cp x29 (by omega) hhi cp_pc
        ((cp_reg .x5 (by decide) (by decide) (by decide)).trans ((hh2_reg .x5 (by decide)).trans hx5))
        ((cp_reg .x11 (by decide) (by decide) (by decide)).trans ((hh2_reg .x11 (by decide)).trans hx11))
        ((cp_reg .x13 (by decide) (by decide) (by decide)).trans ((hh2_reg .x13 (by decide)).trans hx13))
        ((cp_reg .x23 (by decide) (by decide) (by decide)).trans ((hh2_reg .x23 (by decide)).trans hx23))
        ((cp_reg .x24 (by decide) (by decide) (by decide)).trans ((hh2_reg .x24 (by decide)).trans hx24))
        ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))
    obtain ⟨t, t_pc, t_6, t_21, t_29, t_reg, t_mem, t_run⟩ :=
      level_tail_step ec x29 node sibSrc hlo hhi (by omega)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega) ec_pc
        ((ec_reg .x6 (by decide) (by decide) (by decide)).trans ((cp_reg .x6 (by decide) (by decide) (by decide)).trans ((hh2_reg .x6 (by decide)).trans hx6)))
        ((ec_reg .x21 (by decide) (by decide) (by decide)).trans ((cp_reg .x21 (by decide) (by decide) (by decide)).trans ((hh2_reg .x21 (by decide)).trans hx21)))
        ((ec_reg .x29 (by decide) (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29)))
        ((ec_reg .x30 (by decide) (by decide) (by decide)).trans cp_30)
    let ans := oracle.compression (readBuf64 cp PAIR_BUF)
    have htout : readBuf32 t OUT_BUF = (if x29 = 14 then ans else wideStore ans) :=
      (readBuffer_congr t ec OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, t_mem])).trans ec_out
    have hstep : C7Step [PublicRow.compression (readBuf64 cp PAIR_BUF) ans] node (14 - x29)
        (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) := by
      unfold C7Step
      have hcases : x29 = 14 ∨ x29 = 13 := by omega
      rcases hcases with rfl | rfl
      · change StepAt _ .full node _ _
        refine ⟨readBuf32 s sibSrc, ans, by rw [hkey_s]; exact List.Mem.head _, ?_⟩
        exact htout.trans (if_pos rfl)
      · change StepAt _ .wide node _ _
        refine ⟨readBuf32 s sibSrc, ans, by rw [hkey_s]; exact List.Mem.head _, ?_⟩
        exact htout.trans (if_neg (by decide))
    have hlc : levelCalls x29 = 1 := by unfold levelCalls; rw [dif_neg (by omega)]
    refine ⟨t, [PublicRow.compression (readBuf64 cp PAIR_BUF) ans], 2 + st_cp + st_ec + 4, 2 + st_cp + cy_ec + 4,
      t_pc, t_6, by rw [t_21]; congr 1, t_29, hstep,
      fun h => by omega, fun h => by omega, by omega, by omega,
      fun r h6 h7 h10 h12 h21 h28 h29 h30 h31 =>
        (t_reg r h6 h21 h29).trans ((ec_reg r h7 h10 h12).trans ((cp_reg r h7 h30 h31).trans (hh2_reg r h30))),
      fun b hb hbd =>
        (by simp [MachineState.getByte, MachineState.getMem, t_mem] : t.getByte _ = ec.getByte _).trans
          ((ec_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)).trans
            ((cp_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)).trans
              (by simp [MachineState.getByte, MachineState.getMem, hh2_mem]))),
      fun f => ?_⟩
    rw [hlc, show 2 + st_cp + st_ec + 4 + f = 2 + (st_cp + (st_ec + (4 + f))) by omega,
        eval_record_exec_bind oracle s h2 2 0 2 hhead_run,
        eval_record_exec_bind oracle h2 cp st_cp 0 st_cp cp_run,
        ec_run (4 + f),
        eval_record_exec_bind oracle ec t 4 0 4 t_run]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge, List.singleton_append]
      exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) (by omega)
  · -- Low arm: `1 ≤ x29 ≤ 12`.
    have hlt13 : BitVec.ult (h1.getReg .x29) (h1.getReg .x30) = true := by
      rw [hh1_29, hh1_30, bv_ult_iff_nat x29 13 (by omega) (by decide)]; omega
    have hh2_eq : h2 = h1.setPC (h1.pc + 4) := bgeu_not_eq h1 .x29 .x30 _ hlt13
    have ph2 : h2.pc = wordPC 65 := by rw [hh2_eq, pc_setPC, ph1, wordPC_add4]
    have hh2_reg : ∀ r, r ≠ .x30 → h2.getReg r = s.getReg r := fun r hr => by rw [hh2_eq, getReg_pc4]; exact hh1_reg r hr
    have hh2_mem : h2.mem = s.mem := by rw [hh2_eq, mem_setPC, hh1_mem]
    obtain ⟨cp, cp_pc, cp_30, cp_ch, cp_sb, cp_key, cp_reg, cp_fr, cp_run⟩ :=
      pair_copy_low_run h2 node sibSrc ph2
        ((hh2_reg .x6 (by decide)).trans hx6) ((hh2_reg .x21 (by decide)).trans hx21)
        ((hh2_reg .x23 (by decide)).trans hx23) ((hh2_reg .x24 (by decide)).trans hx24)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF PAIR_BUF CheckHard.PAIR_BUF; omega)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF MEM_CAP; omega) (by omega)
    have hch_s : readBuf32 cp (PAIR_BUF + (if node % 2 = 1 then 32 else 0)) = readBuf32 s OUT_BUF :=
      cp_ch.trans (readBuffer_congr h2 s OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hh2_mem]))
    have hsb_s : readBuf32 cp (PAIR_BUF + (if node % 2 = 1 then 0 else 32)) = wideStore (readBuf32 s sibSrc) :=
      cp_sb.trans (congrArg wideStore (readBuffer_congr h2 s sibSrc 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hh2_mem])))
    have hkey_s : readBuf64 cp PAIR_BUF = pathPair node (readBuf32 s OUT_BUF) (wideStore (readBuf32 s sibSrc)) := by
      rw [cp_key]; unfold readBuf32
      rw [readBuffer_congr h2 s OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hh2_mem]),
          readBuffer_congr h2 s sibSrc 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hh2_mem])]
    by_cases h10 : 10 ≤ x29
    · -- `x29 ∈ {10, 11, 12}`: `.wide` via `high_compress_run`.
      obtain ⟨ec, st_ec, cy_ec, ec_pc, ec_out, hst_ec, hcy_ec, ec_reg, ec_fr, ec_run⟩ :=
        high_compress_run oracle cp x29 h10 hhi cp_pc
          ((cp_reg .x5 (by decide) (by decide) (by decide)).trans ((hh2_reg .x5 (by decide)).trans hx5))
          ((cp_reg .x11 (by decide) (by decide) (by decide)).trans ((hh2_reg .x11 (by decide)).trans hx11))
          ((cp_reg .x13 (by decide) (by decide) (by decide)).trans ((hh2_reg .x13 (by decide)).trans hx13))
          ((cp_reg .x23 (by decide) (by decide) (by decide)).trans ((hh2_reg .x23 (by decide)).trans hx23))
          ((cp_reg .x24 (by decide) (by decide) (by decide)).trans ((hh2_reg .x24 (by decide)).trans hx24))
          ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))
      obtain ⟨t, t_pc, t_6, t_21, t_29, t_reg, t_mem, t_run⟩ :=
        level_tail_step ec x29 node sibSrc hlo hhi (by omega)
          (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega) ec_pc
          ((ec_reg .x6 (by decide) (by decide) (by decide)).trans ((cp_reg .x6 (by decide) (by decide) (by decide)).trans ((hh2_reg .x6 (by decide)).trans hx6)))
          ((ec_reg .x21 (by decide) (by decide) (by decide)).trans ((cp_reg .x21 (by decide) (by decide) (by decide)).trans ((hh2_reg .x21 (by decide)).trans hx21)))
          ((ec_reg .x29 (by decide) (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29)))
          ((ec_reg .x30 (by decide) (by decide) (by decide)).trans cp_30)
      let ans := oracle.compression (readBuf64 cp PAIR_BUF)
      have htout : readBuf32 t OUT_BUF = wideStore ans := by
        have h := (readBuffer_congr t ec OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, t_mem])).trans ec_out
        simpa [readBuf32, ans, show x29 ≠ 14 by omega] using h
      have hstep : C7Step [PublicRow.compression (readBuf64 cp PAIR_BUF) ans] node (14 - x29)
          (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) := by
        unfold C7Step
        have hcases : x29 = 10 ∨ x29 = 11 ∨ x29 = 12 := by omega
        rcases hcases with rfl | rfl | rfl
        · change StepAt _ .wide node _ _; exact ⟨wideStore (readBuf32 s sibSrc), ans, by rw [hkey_s]; exact List.Mem.head _, htout⟩
        · change StepAt _ .wide node _ _; exact ⟨wideStore (readBuf32 s sibSrc), ans, by rw [hkey_s]; exact List.Mem.head _, htout⟩
        · change StepAt _ .wide node _ _; exact ⟨wideStore (readBuf32 s sibSrc), ans, by rw [hkey_s]; exact List.Mem.head _, htout⟩
      have hlc : levelCalls x29 = 1 := by unfold levelCalls; rw [dif_neg (by omega)]
      refine ⟨t, [PublicRow.compression (readBuf64 cp PAIR_BUF) ans], 2 + 43 + st_ec + 4, 2 + 43 + cy_ec + 4,
        t_pc, t_6, by rw [t_21]; congr 1, t_29, hstep,
        fun _ => by rw [htout]; exact wideStore_hi16_zero ans, fun h => by omega, by omega, by omega,
        fun r h6 h7 h10r h12 h21 h28 h29 h30 h31 =>
          (t_reg r h6 h21 h29).trans ((ec_reg r h7 h10r h12).trans ((cp_reg r h7 h30 h31).trans (hh2_reg r h30))),
        fun b hb hbd =>
          (by simp [MachineState.getByte, MachineState.getMem, t_mem] : t.getByte _ = ec.getByte _).trans
            ((ec_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)).trans
              ((cp_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)).trans
                (by simp [MachineState.getByte, MachineState.getMem, hh2_mem]))),
        fun f => ?_⟩
      rw [hlc, show 2 + 43 + st_ec + 4 + f = 2 + (43 + (st_ec + (4 + f))) by omega,
          eval_record_exec_bind oracle s h2 2 0 2 hhead_run,
          eval_record_exec_bind oracle h2 cp 43 0 43 cp_run,
          ec_run (4 + f),
          eval_record_exec_bind oracle ec t 4 0 4 t_run]
      cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
      | mk pq m =>
        rcases pq with ⟨ex, rs⟩; cases ex
        simp only [Execution.charge, List.singleton_append]
        exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) (by omega)
    · by_cases h9 : x29 = 9
      · -- `x29 = 9`: `.narrow` via `low_to_narrow9_run` + `narrow_tail_run`.
        subst h9
        obtain ⟨dn, dn_pc, dn_10, dn_reg, dn_mem, dn_run⟩ :=
          low_to_narrow9_run cp cp_pc
            ((cp_reg .x24 (by decide) (by decide) (by decide)).trans ((hh2_reg .x24 (by decide)).trans hx24))
            ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))
        obtain ⟨nr, nr_pc, nr_out, nr_reg, nr_fr, nr_run⟩ :=
          narrow_tail_run oracle dn 0 dn_pc
            ((dn_reg .x5 (by decide) (by decide)).trans ((cp_reg .x5 (by decide) (by decide) (by decide)).trans ((hh2_reg .x5 (by decide)).trans hx5)))
            dn_10
            ((dn_reg .x11 (by decide) (by decide)).trans ((cp_reg .x11 (by decide) (by decide) (by decide)).trans ((hh2_reg .x11 (by decide)).trans hx11)))
            ((dn_reg .x13 (by decide) (by decide)).trans ((cp_reg .x13 (by decide) (by decide) (by decide)).trans ((hh2_reg .x13 (by decide)).trans hx13)))
            ((dn_reg .x23 (by decide) (by decide)).trans ((cp_reg .x23 (by decide) (by decide) (by decide)).trans ((hh2_reg .x23 (by decide)).trans hx23)))
        obtain ⟨t, t_pc, t_6, t_21, t_29, t_reg, t_mem, t_run⟩ :=
          level_tail_step nr 9 node sibSrc (by decide) (by decide) (by omega)
            (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega) nr_pc
            ((nr_reg .x6 (by decide) (by decide) (by decide)).trans ((dn_reg .x6 (by decide) (by decide)).trans ((cp_reg .x6 (by decide) (by decide) (by decide)).trans ((hh2_reg .x6 (by decide)).trans hx6))))
            ((nr_reg .x21 (by decide) (by decide) (by decide)).trans ((dn_reg .x21 (by decide) (by decide)).trans ((cp_reg .x21 (by decide) (by decide) (by decide)).trans ((hh2_reg .x21 (by decide)).trans hx21))))
            ((nr_reg .x29 (by decide) (by decide) (by decide)).trans ((dn_reg .x29 (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))))
            ((nr_reg .x30 (by decide) (by decide) (by decide)).trans ((dn_reg .x30 (by decide) (by decide)).trans cp_30))
        let key := readBuf64 dn PAIR_BUF
        let ans := oracle.compression key
        have hkey_dn : key = pathPair node (readBuf32 s OUT_BUF) (wideStore (readBuf32 s sibSrc)) :=
          (readBuffer_congr dn cp PAIR_BUF 64 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, dn_mem])).trans hkey_s
        have htout : readBuf32 t OUT_BUF = narrowStore ans :=
          (readBuffer_congr t nr OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, t_mem])).trans nr_out
        have hu : U (pathPair node (readBuf32 s OUT_BUF) (wideStore (readBuf32 s sibSrc))) :=
          u_of_zero_hi16 node _ _ (fun _ => h9_hi16 rfl) (fun _ => wideStore_hi16_zero _)
        have hstep : C7Step [PublicRow.compression key ans] node (14 - 9)
            (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) := by
          unfold C7Step; change StepAt _ .narrow node _ _
          exact ⟨wideStore (readBuf32 s sibSrc), ans, by rw [← hkey_dn]; exact List.Mem.head _, hu, htout⟩
        have hlc : levelCalls 9 = 1 := by unfold levelCalls; rw [dif_neg (by decide)]
        refine ⟨t, [PublicRow.compression key ans], 62, 69, t_pc, t_6,
          by rw [t_21], t_29, hstep,
          fun h => by omega, fun _ => by rw [htout]; exact narrowStore_canonical ans,
          by decide, by decide,
          fun r h6 h7 h10r h12 h21 h28 h29 h30 h31 =>
            (t_reg r h6 h21 h29).trans ((nr_reg r h12 h28 h31).trans ((dn_reg r h7 h10r).trans ((cp_reg r h7 h30 h31).trans (hh2_reg r h30)))),
          fun b hb hbd =>
            (by simp [MachineState.getByte, MachineState.getMem, t_mem] : t.getByte _ = nr.getByte _).trans
              ((nr_fr _ (out_pair_dword_disj b OUT_BUF hb hbd (Or.inl rfl))
                  (out_pair_dword_disj b (OUT_BUF + 8) hb hbd (Or.inr (Or.inl rfl)))
                  (out_pair_dword_disj b (OUT_BUF + 16) hb hbd (Or.inr (Or.inr (Or.inl rfl))))
                  (out_pair_dword_disj b (OUT_BUF + 24) hb hbd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans
                ((by simp [MachineState.getByte, MachineState.getMem, dn_mem] : dn.getByte _ = cp.getByte _).trans
                  ((cp_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)).trans
                    (by simp [MachineState.getByte, MachineState.getMem, hh2_mem])))),
          fun f => ?_⟩
        rw [hlc, show 62 + f = 2 + (43 + (6 + (7 + (4 + f)))) by omega,
            eval_record_exec_bind oracle s h2 2 0 2 hhead_run,
            eval_record_exec_bind oracle h2 cp 43 0 43 cp_run,
            eval_record_exec_bind oracle cp dn 6 0 6 dn_run,
            nr_run (4 + f),
            eval_record_exec_bind oracle nr t 4 0 4 t_run]
        cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
        | mk pq m =>
          rcases pq with ⟨ex, rs⟩; cases ex
          simp only [Execution.charge, List.singleton_append]
          exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) (by omega)
      · -- `1 ≤ x29 ≤ 8`: enter `hard_dispatch` at `wordPC 1585`.
        obtain ⟨hd, st_hd, hd_pc, hd_10, hd_28, hst_hd, hd_reg, hd_mem, hd_run⟩ :=
          low_to_hard_run cp x29 node hlo (by omega) (by omega) cp_pc
            ((cp_reg .x6 (by decide) (by decide) (by decide)).trans ((hh2_reg .x6 (by decide)).trans hx6))
            ((cp_reg .x24 (by decide) (by decide) (by decide)).trans ((hh2_reg .x24 (by decide)).trans hx24))
            ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))
        have hch_hd : readBuf32 hd (PAIR_BUF + (if node % 2 = 1 then 32 else 0)) = readBuf32 s OUT_BUF :=
          (readBuffer_congr hd cp _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hd_mem])).trans hch_s
        have hsb_hd : readBuf32 hd (PAIR_BUF + (if node % 2 = 1 then 0 else 32)) = wideStore (readBuf32 s sibSrc) :=
          (readBuffer_congr hd cp _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hd_mem])).trans hsb_s
        by_cases h8 : x29 = 8
        · -- `x29 = 8` (`d = 15`): `.narrow` via `hard_dispatch_d15_framed` + `narrow_tail_run`.
          subst h8
          obtain ⟨d15, d15_pc, d15_sb, d15_ch, d15_out, d15_reg, d15_mem, d15_run⟩ :=
            hard_dispatch_d15_framed oracle hd node hd_pc
              ((hd_reg .x29 (by decide) (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29)))
              hd_28
          obtain ⟨nr, nr_pc, nr_out, nr_reg, nr_fr, nr_run⟩ :=
            narrow_tail_run oracle d15 0 d15_pc
              ((d15_reg .x5 (by decide) (by decide)).trans ((hd_reg .x5 (by decide) (by decide) (by decide)).trans ((cp_reg .x5 (by decide) (by decide) (by decide)).trans ((hh2_reg .x5 (by decide)).trans hx5))))
              ((d15_reg .x10 (by decide) (by decide)).trans hd_10)
              ((d15_reg .x11 (by decide) (by decide)).trans ((hd_reg .x11 (by decide) (by decide) (by decide)).trans ((cp_reg .x11 (by decide) (by decide) (by decide)).trans ((hh2_reg .x11 (by decide)).trans hx11))))
              ((d15_reg .x13 (by decide) (by decide)).trans ((hd_reg .x13 (by decide) (by decide) (by decide)).trans ((cp_reg .x13 (by decide) (by decide) (by decide)).trans ((hh2_reg .x13 (by decide)).trans hx13))))
              ((d15_reg .x23 (by decide) (by decide)).trans ((hd_reg .x23 (by decide) (by decide) (by decide)).trans ((cp_reg .x23 (by decide) (by decide) (by decide)).trans ((hh2_reg .x23 (by decide)).trans hx23))))
          obtain ⟨t, t_pc, t_6, t_21, t_29, t_reg, t_mem, t_run⟩ :=
            level_tail_step nr 8 node sibSrc (by decide) (by decide) (by omega)
              (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega) nr_pc
              ((nr_reg .x6 (by decide) (by decide) (by decide)).trans ((d15_reg .x6 (by decide) (by decide)).trans ((hd_reg .x6 (by decide) (by decide) (by decide)).trans ((cp_reg .x6 (by decide) (by decide) (by decide)).trans ((hh2_reg .x6 (by decide)).trans hx6)))))
              ((nr_reg .x21 (by decide) (by decide) (by decide)).trans ((d15_reg .x21 (by decide) (by decide)).trans ((hd_reg .x21 (by decide) (by decide) (by decide)).trans ((cp_reg .x21 (by decide) (by decide) (by decide)).trans ((hh2_reg .x21 (by decide)).trans hx21)))))
              ((nr_reg .x29 (by decide) (by decide) (by decide)).trans ((d15_reg .x29 (by decide) (by decide)).trans ((hd_reg .x29 (by decide) (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29)))))
              ((nr_reg .x30 (by decide) (by decide) (by decide)).trans ((d15_reg .x30 (by decide) (by decide)).trans ((hd_reg .x30 (by decide) (by decide) (by decide)).trans cp_30)))
          let sib238 := BitVec.ofNat 256 (low 238 (wideStore (readBuf32 s sibSrc)))
          let key := readBuf64 d15 PAIR_BUF
          let ans := oracle.compression key
          have hkey_d15 : key = pathPair node (readBuf32 s OUT_BUF) sib238 :=
            readBuf64_eq_pathPair d15 node _ _ (d15_ch.trans hch_hd) (by rw [d15_sb, hsb_hd])
          have htout : readBuf32 t OUT_BUF = narrowStore ans :=
            (readBuffer_congr t nr OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, t_mem])).trans nr_out
          have hu : U (pathPair node (readBuf32 s OUT_BUF) sib238) :=
            u_of_zero_hi16 node _ _ (fun _ => hi16_zero_of_canonical (hcan (le_refl 8))) (fun _ => low238_hi16_zero _)
          have hstep : C7Step [PublicRow.compression key ans] node (14 - 8)
              (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) := by
            unfold C7Step; change StepAt _ .narrow node _ _
            exact ⟨sib238, ans, by rw [← hkey_d15]; exact List.Mem.head _, hu, htout⟩
          have hlc : levelCalls 8 = 1 := by unfold levelCalls; rw [dif_neg (by decide)]
          refine ⟨t, [PublicRow.compression key ans], 2 + 43 + st_hd + 19 + 7 + 4, 2 + 43 + st_hd + 19 + 14 + 4,
            t_pc, t_6, by rw [t_21], t_29, hstep,
            fun h => by omega, fun _ => by rw [htout]; exact narrowStore_canonical ans,
            by omega, by omega,
            fun r h6 h7 h10r h12 h21 h28 h29 h30 h31 =>
              (t_reg r h6 h21 h29).trans ((nr_reg r h12 h28 h31).trans ((d15_reg r h7 h31).trans ((hd_reg r h7 h10r h28).trans ((cp_reg r h7 h30 h31).trans (hh2_reg r h30))))),
            fun b hb hbd => by
              have hd15_b : d15.getByte (BitVec.ofNat 64 b) = hd.getByte (BitVec.ofNat 64 b) := by
                unfold MachineState.getByte; apply congrArg (fun w => extractByte w _)
                apply d15_mem
                by_cases h1 : node % 2 = 1
                · rw [if_pos h1]; exact out_pair_dword_disj b (PAIR_BUF + 24) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
                · rw [if_neg h1]; exact out_pair_dword_disj b (PAIR_BUF + 56) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))
              exact (by simp [MachineState.getByte, MachineState.getMem, t_mem] : t.getByte _ = nr.getByte _).trans
                ((nr_fr _ (out_pair_dword_disj b OUT_BUF hb hbd (Or.inl rfl))
                    (out_pair_dword_disj b (OUT_BUF + 8) hb hbd (Or.inr (Or.inl rfl)))
                    (out_pair_dword_disj b (OUT_BUF + 16) hb hbd (Or.inr (Or.inr (Or.inl rfl))))
                    (out_pair_dword_disj b (OUT_BUF + 24) hb hbd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans
                  (hd15_b.trans ((by simp [MachineState.getByte, MachineState.getMem, hd_mem] : hd.getByte _ = cp.getByte _).trans
                    ((cp_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)).trans
                      (by simp [MachineState.getByte, MachineState.getMem, hh2_mem]))))),
            fun f => ?_⟩
          rw [hlc, show 2 + 43 + st_hd + 19 + 7 + 4 + f = 2 + (43 + (st_hd + (19 + (7 + (4 + f))))) by omega,
              eval_record_exec_bind oracle s h2 2 0 2 hhead_run,
              eval_record_exec_bind oracle h2 cp 43 0 43 cp_run,
              eval_record_exec_bind oracle cp hd st_hd 0 st_hd hd_run,
              d15_run (7 + (4 + f)),
              nr_run (4 + f),
              eval_record_exec_bind oracle nr t 4 0 4 t_run]
          cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
          | mk pq m =>
            rcases pq with ⟨ex, rs⟩; cases ex
            simp only [Execution.charge, List.singleton_append]
            exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) (by omega)
        · -- `1 ≤ x29 ≤ 7`: `.hard hh` via remote `CheckHard.hard_dispatch_run` (upgraded to `∀ f` via `eval_record_add`).
          let hh : H := ⟨x29 - 1, by omega⟩
          have hx29_hh : hd.getReg .x29 = BitVec.ofNat 64 (hh.val + 1) := by
            rw [(hd_reg .x29 (by decide) (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))]
            congr 1; dsimp only [hh]; omega
          have hcanon : Canonical (readBuf32 s OUT_BUF) := hcan (by omega)
          let st_arm := 2 * armOf hh + 11 * k hh + 12
          let cy_arm := 2 * armOf hh + 10 * k hh + 12 + k hh * COMPRESSION_CYCLES
          obtain ⟨ha, rows_h, final, ha_pc, ha_out, ha_step, ha_reg, ha_fr, ha_run0⟩ :=
            hard_dispatch_run oracle hh node (readBuf32 s OUT_BUF) hd 0 hd_pc
              ((hd_reg .x5 (by decide) (by decide) (by decide)).trans ((cp_reg .x5 (by decide) (by decide) (by decide)).trans ((hh2_reg .x5 (by decide)).trans hx5)))
              ((hd_reg .x11 (by decide) (by decide) (by decide)).trans ((cp_reg .x11 (by decide) (by decide) (by decide)).trans ((hh2_reg .x11 (by decide)).trans hx11)))
              ((hd_reg .x13 (by decide) (by decide) (by decide)).trans ((cp_reg .x13 (by decide) (by decide) (by decide)).trans ((hh2_reg .x13 (by decide)).trans hx13)))
              ((hd_reg .x23 (by decide) (by decide) (by decide)).trans ((cp_reg .x23 (by decide) (by decide) (by decide)).trans ((hh2_reg .x23 (by decide)).trans hx23)))
              ((hd_reg .x24 (by decide) (by decide) (by decide)).trans ((cp_reg .x24 (by decide) (by decide) (by decide)).trans ((hh2_reg .x24 (by decide)).trans hx24)))
              hd_28 hx29_hh hcanon hch_hd
          have ha_eval0 : checkEvaluation oracle (recordRows (execute cimg st_arm hd false)) =
              ((⟨.unfinished, ha, cy_arm, k hh⟩, rows_h), k hh) := by
            have h := ha_run0
            rw [show st_arm + 0 = st_arm by omega] at h
            rw [h]; unfold execute
            simp only [record_rows_pure, check_evaluation_pure, Execution.charge, List.append_nil, Nat.add_zero, Nat.zero_add]; rfl
          have ha_run_all : ∀ f : Nat,
              let rest := checkEvaluation oracle (recordRows (execute cimg f ha false))
              checkEvaluation oracle (recordRows (execute cimg (st_arm + f) hd false)) =
                ((rest.1.1.charge cy_arm (k hh), rows_h ++ rest.1.2), k hh + rest.2) :=
            fun f => eval_record_add oracle hd ha st_arm f cy_arm (k hh) rows_h ha_eval0
          obtain ⟨t, t_pc, t_6, t_21, t_29, t_reg, t_mem, t_run⟩ :=
            level_tail_step ha x29 node sibSrc hlo hhi (by omega)
              (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega) ha_pc
              ((ha_reg .x6 (by decide) (by decide) (by decide) (by decide)).trans ((hd_reg .x6 (by decide) (by decide) (by decide)).trans ((cp_reg .x6 (by decide) (by decide) (by decide)).trans ((hh2_reg .x6 (by decide)).trans hx6))))
              ((ha_reg .x21 (by decide) (by decide) (by decide) (by decide)).trans ((hd_reg .x21 (by decide) (by decide) (by decide)).trans ((cp_reg .x21 (by decide) (by decide) (by decide)).trans ((hh2_reg .x21 (by decide)).trans hx21))))
              ((ha_reg .x29 (by decide) (by decide) (by decide) (by decide)).trans ((hd_reg .x29 (by decide) (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))))
              ((ha_reg .x30 (by decide) (by decide) (by decide) (by decide)).trans ((hd_reg .x30 (by decide) (by decide) (by decide)).trans cp_30))
          have htout : readBuf32 t OUT_BUF = hardStore hh final :=
            (readBuffer_congr t ha OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, t_mem])).trans ha_out
          have hgrade : c7Grade (14 - x29 + 1) = .hard hh := by
            rw [show 14 - x29 + 1 = 14 - hh.val by dsimp only [hh]; omega]
            exact c7Grade_hard hh
          have hstep : C7Step rows_h node (14 - x29) (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) := by
            unfold C7Step; rw [hgrade, htout]; exact ha_step
          have hlc : levelCalls x29 = k hh := by unfold levelCalls; rw [dif_pos ⟨hlo, by omega⟩]
          have hbounds : st_arm ≤ 288 ∧ cy_arm ≤ 456 := by
            have aux : ∀ h : H,
                2 * armOf h + 11 * k h + 12 ≤ 288 ∧
                2 * armOf h + 10 * k h + 12 + k h * 8 ≤ 456 := by decide +kernel
            dsimp only [st_arm, cy_arm]; have hcc : COMPRESSION_CYCLES = 8 := rfl
            rw [hcc]; exact aux hh
          refine ⟨t, rows_h, 2 + 43 + st_hd + st_arm + 4, 2 + 43 + st_hd + cy_arm + 4,
            t_pc, t_6, by rw [t_21]; congr 1, t_29, hstep,
            fun h => by omega, fun _ => by rw [htout]; exact hardStore_canonical hh final,
            by omega, by omega,
            fun r h6 h7 h10r h12 h21 h28 h29 h30 h31 =>
              (t_reg r h6 h21 h29).trans ((ha_reg r h7 h10r h12 h31).trans ((hd_reg r h7 h10r h28).trans ((cp_reg r h7 h30 h31).trans (hh2_reg r h30)))),
            fun b hb hbd =>
              have htb : t.getByte (BitVec.ofNat 64 b) = ha.getByte (BitVec.ofNat 64 b) := by
                simp [MachineState.getByte, MachineState.getMem, t_mem]
              have hhb : ha.getByte (BitVec.ofNat 64 b) = hd.getByte (BitVec.ofNat 64 b) :=
                ha_fr _
                  (out_pair_dword_disj b OUT_BUF hb hbd (Or.inl rfl))
                  (out_pair_dword_disj b (OUT_BUF + 8) hb hbd (Or.inr (Or.inl rfl)))
                  (out_pair_dword_disj b (OUT_BUF + 16) hb hbd (Or.inr (Or.inr (Or.inl rfl))))
                  (out_pair_dword_disj b (OUT_BUF + 24) hb hbd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                  (out_pair_dword_disj b PAIR_BUF hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                  (out_pair_dword_disj b (PAIR_BUF + 8) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
                  (out_pair_dword_disj b (PAIR_BUF + 16) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
                  (out_pair_dword_disj b (PAIR_BUF + 24) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
                  (out_pair_dword_disj b (PAIR_BUF + 32) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
                  (out_pair_dword_disj b (PAIR_BUF + 40) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
                  (out_pair_dword_disj b (PAIR_BUF + 48) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
                  (out_pair_dword_disj b (PAIR_BUF + 56) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))
              have hdb : hd.getByte (BitVec.ofNat 64 b) = cp.getByte (BitVec.ofNat 64 b) := by
                simp [MachineState.getByte, MachineState.getMem, hd_mem]
              have hcb : cp.getByte (BitVec.ofNat 64 b) = h2.getByte (BitVec.ofNat 64 b) :=
                cp_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)
              have hh2b : h2.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b) := by
                simp [MachineState.getByte, MachineState.getMem, hh2_mem]
              htb.trans (hhb.trans (hdb.trans (hcb.trans hh2b))),
            fun f => ?_⟩
          rw [hlc, show 2 + 43 + st_hd + st_arm + 4 + f = 2 + (43 + (st_hd + (st_arm + (4 + f)))) by omega,
              eval_record_exec_bind oracle s h2 2 0 2 hhead_run,
              eval_record_exec_bind oracle h2 cp 43 0 43 cp_run,
              eval_record_exec_bind oracle cp hd st_hd 0 st_hd hd_run,
              ha_run_all (4 + f),
              eval_record_exec_bind oracle ha t 4 0 4 t_run]
          cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
          | mk pq m =>
            rcases pq with ⟨ex, rs⟩; cases ex
            simp only [Execution.charge]
            exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) (by omega)

/-! ### Section 5: `group_check_run_exact` (`ch[240..273]`, `0` calls, `≤ 21` fail / `≤ 24` accept) -/

theorem group_check_run_exact (oracle : Oracle) (s : MachineState) (g idx rem : Nat) (fuel : Nat)
    (hg1 : 256 ≤ g) (hg2 : g < 512) (hrem : 1 ≤ rem) (hidx : idx < LENGTH) (hrem_lt : rem < 2 ^ 64)
    (hmark_bin : s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0 ∨
                 s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1)
    (hpc : s.pc = wordPC 240)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 g)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (INDICES_BASE + 8 * idx))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 rem)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 40))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF) :
    let marked := s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0
    let matches_node := readBuf32 s (NODE_BUF + 32 * g) = readBuf32 s OUT_BUF
    (marked ∧ ¬ matches_node →
      ∃ ex : Execution,
        checkEvaluation oracle (recordRows (execute cimg (21 + fuel) s false)) = ((ex, []), 0) ∧
        ex.exit = .failure ∧ ex.cycles ≤ 21 ∧ ex.oracleCalls = 0) ∧
    (¬ marked ∨ matches_node →
      ∃ (t : MachineState) (steps cyc : Nat),
        t.pc = (if rem = 1 then wordPC 1828 else wordPC 22) ∧
        t.getReg .x8 = BitVec.ofNat 64 (INDICES_BASE + 8 * (idx + 1)) ∧
        t.getReg .x18 = BitVec.ofNat 64 (rem - 1) ∧
        t.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * (idx + 1) - 40) ∧
        t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1 ∧
        readBuf32 t (NODE_BUF + 32 * g) = readBuf32 s OUT_BUF ∧
        (∀ n, 256 ≤ n → n < 512 → n ≠ g →
          t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) ∧
          readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
        (∀ b < 2 ^ 64, (b < MARK_BUF + 8 * g ∨ MARK_BUF + 8 * g + 8 ≤ b) →
          (b < NODE_BUF + 32 * g ∨ NODE_BUF + 32 * g + 32 ≤ b) →
          t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
        steps ≤ 24 ∧ cyc ≤ 24 ∧
        (∀ r, r ≠ .x7 → r ≠ .x8 → r ≠ .x18 → r ≠ .x19 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
          t.getReg r = s.getReg r) ∧
        (∀ f : Nat,
          let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
          checkEvaluation oracle (recordRows (execute cimg (steps + f) s false)) =
            ((rest.1.1.charge cyc 0, rest.1.2), rest.2))) := by
  intro marked matches_node
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hlen : LENGTH = 2 ^ 24 := rfl
  -- 240..244: x7 = MARK_BUF + 8*g; x28 = NODE_BUF + 32*g; x29 = *(MARK_BUF + 8*g)
  let a1 := execInstrBr s (.SLLI .x7 .x6 (BitVec.ofNat 6 3))
  let a2 := execInstrBr a1 (.ADD .x7 .x26 .x7)
  let a3 := execInstrBr a2 (.SLLI .x28 .x6 (BitVec.ofNat 6 5))
  let a4 := execInstrBr a3 (.ADD .x28 .x25 .x28)
  let a5 := execInstrBr a4 (.LD .x29 .x7 (BitVec.ofNat 12 0))
  have pa1 : a1.pc = wordPC 241 := pc_slli s _ _ _ 240 hpc
  have pa2 : a2.pc = wordPC 242 := pc_add_reg a1 _ _ _ 241 pa1
  have pa3 : a3.pc = wordPC 243 := pc_slli a2 _ _ _ 242 pa2
  have pa4 : a4.pc = wordPC 244 := pc_add_reg a3 _ _ _ 243 pa3
  have pa5 : a5.pc = wordPC 245 := pc_ld a4 _ _ _ 244 pa4
  have h7_2 : a2.getReg .x7 = BitVec.ofNat 64 (MARK_BUF + 8 * g) := by
    have h7_1 : a1.getReg .x7 = BitVec.ofNat 64 (8 * g) := by
      rw [reg_slli_eq s .x7 .x6 _ (by decide), hx6, show (BitVec.ofNat 6 3).toNat = 3 from rfl,
          bv_shl_ofNat g 3 (by omega)]; congr 1; ring
    have h26_1 : a1.getReg .x26 = BitVec.ofNat 64 MARK_BUF := (reg_slli_ne s .x7 .x6 _ .x26 (by decide)).trans hx26
    rw [reg_add_eq a1 .x7 .x26 .x7 (by decide), h26_1, h7_1]
    exact bv_add_ofNat MARK_BUF (8 * g) (by unfold MARK_BUF; omega)
  have h28_4 : a4.getReg .x28 = BitVec.ofNat 64 (NODE_BUF + 32 * g) := by
    have h6_2 : a2.getReg .x6 = BitVec.ofNat 64 g :=
      (reg_add_ne a1 .x7 .x26 .x7 .x6 (by decide)).trans ((reg_slli_ne s .x7 .x6 _ .x6 (by decide)).trans hx6)
    have h28_3 : a3.getReg .x28 = BitVec.ofNat 64 (32 * g) := by
      rw [reg_slli_eq a2 .x28 .x6 _ (by decide), h6_2, show (BitVec.ofNat 6 5).toNat = 5 from rfl,
          bv_shl_ofNat g 5 (by omega)]; congr 1; ring
    have h25_3 : a3.getReg .x25 = BitVec.ofNat 64 NODE_BUF :=
      (reg_slli_ne a2 .x28 .x6 _ .x25 (by decide)).trans
        ((reg_add_ne a1 .x7 .x26 .x7 .x25 (by decide)).trans ((reg_slli_ne s .x7 .x6 _ .x25 (by decide)).trans hx25))
    rw [reg_add_eq a3 .x28 .x25 .x28 (by decide), h25_3, h28_3]
    exact bv_add_ofNat NODE_BUF (32 * g) (by unfold NODE_BUF; omega)
  have h7_4 : a4.getReg .x7 = BitVec.ofNat 64 (MARK_BUF + 8 * g) :=
    (reg_add_ne a3 .x28 .x25 .x28 .x7 (by decide)).trans ((reg_slli_ne a2 .x28 .x6 _ .x7 (by decide)).trans h7_2)
  have ha4_mem : a4.mem = s.mem :=
    (mem_add a3 _ _ _).trans ((mem_slli a2 _ _ _).trans ((mem_add a1 _ _ _).trans (mem_slli s _ _ _)))
  have h29_5 : a5.getReg .x29 = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) := by
    rw [reg_ld_eq a4 .x29 .x7 _ (by decide), h7_4, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
    simp only [MachineState.getMem, ha4_mem]
  have ha5_reg : ∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → a5.getReg r = s.getReg r := fun r h7 h28 h29 =>
    (reg_ld_ne a4 .x29 .x7 _ r h29).trans
      ((reg_add_ne a3 .x28 .x25 .x28 r h28).trans
        ((reg_slli_ne a2 .x28 .x6 _ r h28).trans
          ((reg_add_ne a1 .x7 .x26 .x7 r h7).trans (reg_slli_ne s .x7 .x6 _ r h7))))
  have ha5_mem : a5.mem = s.mem := (mem_ld a4 _ _ _).trans ha4_mem
  have hrun5 : ∀ f, execute cimg (5 + f) s false =
      (do let z ← execute cimg f a5 false; pure (z.charge 5 0)) := fun f => by
    rw [show 5 + f = 1 + (1 + (1 + (1 + (1 + f)))) by omega,
        exec_step_one s a1 _ _ (fetch_levelTailInstrs 4 (by decide) s (by rw [hpc])) (ord_slli s _ _ _),
        exec_step_one a1 a2 _ _ (fetch_levelTailInstrs 5 (by decide) a1 (by rw [pa1])) (ord_add a1 _ _ _),
        exec_step_one a2 a3 _ _ (fetch_levelTailInstrs 6 (by decide) a2 (by rw [pa2])) (ord_slli a2 _ _ _),
        exec_step_one a3 a4 _ _ (fetch_levelTailInstrs 7 (by decide) a3 (by rw [pa3])) (ord_add a3 _ _ _),
        exec_step_one a4 a5 _ _ (fetch_levelTailInstrs 8 (by decide) a4 (by rw [pa4]))
          (ord_ld a4 _ _ _ (by rw [h7_4, se12_ofNat_lt 0 (by omega), BitVec.add_zero, BitVec.toNat_ofNat]; unfold MARK_BUF; omega)
            (by rw [h7_4, se12_ofNat_lt 0 (by omega), BitVec.add_zero, BitVec.toNat_ofNat]; unfold MARK_BUF MEM_CAP; omega))]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  -- Epilogue `ch[269..273]`: x8 += 8; x19 += 256; x18 -= 1; BNE -> 22; JAL -> 1828 (`4` or `5` steps).
  have hepi : ∀ (u : MachineState),
      u.pc = wordPC 269 →
      u.getReg .x8 = BitVec.ofNat 64 (INDICES_BASE + 8 * idx) →
      u.getReg .x18 = BitVec.ofNat 64 rem →
      u.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 40) →
      ∃ (t : MachineState) (st : Nat),
        t.pc = (if rem = 1 then wordPC 1828 else wordPC 22) ∧
        t.getReg .x8 = BitVec.ofNat 64 (INDICES_BASE + 8 * (idx + 1)) ∧
        t.getReg .x18 = BitVec.ofNat 64 (rem - 1) ∧
        t.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * (idx + 1) - 40) ∧
        t.mem = u.mem ∧ st ≤ 5 ∧
        (∀ r, r ≠ .x8 → r ≠ .x18 → r ≠ .x19 → t.getReg r = u.getReg r) ∧
        (∀ f, execute cimg (st + f) u false = (do let z ← execute cimg f t false; pure (z.charge st 0))) := by
    intro u upc hu8 hu18 hu19
    let e1 := execInstrBr u (.ADDI .x8 .x8 (BitVec.ofNat 12 8))
    let e2 := execInstrBr e1 (.ADDI .x19 .x19 (BitVec.ofNat 12 256))
    let e3 := execInstrBr e2 (.ADDI .x18 .x18 (BitVec.ofNat 12 4095))
    let e4 := execInstrBr e3 (.BNE .x18 .x0 (BitVec.ofNat 13 7192))
    have pe1 : e1.pc = wordPC 270 := pc_addi u _ _ _ 269 upc
    have pe2 : e2.pc = wordPC 271 := pc_addi e1 _ _ _ 270 pe1
    have pe3 : e3.pc = wordPC 272 := pc_addi e2 _ _ _ 271 pe2
    have he3_8 : e3.getReg .x8 = BitVec.ofNat 64 (INDICES_BASE + 8 * (idx + 1)) := by
      rw [reg_addi_ne e2 .x18 .x18 _ .x8 (by decide), reg_addi_ne e1 .x19 .x19 _ .x8 (by decide),
          reg_addi_eq u .x8 .x8 _ (by decide), hu8, se12_ofNat_lt 8 (by omega),
          bv_add_ofNat (INDICES_BASE + 8 * idx) 8 (by unfold INDICES_BASE; omega)]
      congr 1
    have he3_19 : e3.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * (idx + 1) - 40) := by
      rw [reg_addi_ne e2 .x18 .x18 _ .x19 (by decide), reg_addi_eq e1 .x19 .x19 _ (by decide),
          reg_addi_ne u .x8 .x8 _ .x19 (by decide), hu19, se12_ofNat_lt 256 (by omega),
          bv_add_ofNat (VALUES_BASE + 256 * idx - 40) 256 (by unfold VALUES_BASE; omega)]
      congr 1; unfold VALUES_BASE; omega
    have he3_18 : e3.getReg .x18 = BitVec.ofNat 64 (rem - 1) := by
      rw [reg_addi_eq e2 .x18 .x18 _ (by decide), reg_addi_ne e1 .x19 .x19 _ .x18 (by decide),
          reg_addi_ne u .x8 .x8 _ .x18 (by decide), hu18]
      exact bv_sub_ofNat rem 1 hrem hrem_lt (by decide) (by decide)
    have he3_reg : ∀ r, r ≠ .x8 → r ≠ .x18 → r ≠ .x19 → e3.getReg r = u.getReg r := fun r h8 h18 h19 =>
      (reg_addi_ne e2 .x18 .x18 _ r h18).trans ((reg_addi_ne e1 .x19 .x19 _ r h19).trans (reg_addi_ne u .x8 .x8 _ r h8))
    have he3_mem : e3.mem = u.mem := (mem_addi e2 _ _ _).trans ((mem_addi e1 _ _ _).trans (mem_addi u _ _ _))
    have hrun3 : ∀ f, execute cimg (3 + f) u false =
        (do let z ← execute cimg f e3 false; pure (z.charge 3 0)) := fun f => by
      rw [show 3 + f = 1 + (1 + (1 + f)) by omega,
          exec_step_one u e1 _ _ (fetch_levelTailInstrs 33 (by decide) u (by rw [upc])) (ord_addi u _ _ _),
          exec_step_one e1 e2 _ _ (fetch_levelTailInstrs 34 (by decide) e1 (by rw [pe1])) (ord_addi e1 _ _ _),
          exec_step_one e2 e3 _ _ (fetch_levelTailInstrs 35 (by decide) e2 (by rw [pe2])) (ord_addi e2 _ _ _)]
      simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
    by_cases hr1 : rem = 1
    · have heq : e3.getReg .x18 = e3.getReg .x0 := by rw [he3_18, hr1, getReg_x0]; rfl
      have he4_eq : e4 = e3.setPC (e3.pc + 4) := bne_not_eq e3 .x18 .x0 _ heq
      have pe4 : e4.pc = wordPC 273 := by rw [he4_eq, pc_setPC, pe3, wordPC_add4]
      let t := execInstrBr e4 (.JAL .x0 (BitVec.ofNat 21 6220))
      have pt : t.pc = wordPC 1828 := by
        rw [pc_jal_x0 e4, pe4]; exact se21_pos_at 273 6220 1828 (by decide) (by decide) (by decide) (by decide)
      refine ⟨t, 5, by rw [if_pos hr1, pt],
        (getReg_jal_x0 e4 _ .x8).trans (by rw [he4_eq, getReg_pc4, he3_8]),
        (getReg_jal_x0 e4 _ .x18).trans (by rw [he4_eq, getReg_pc4, he3_18]),
        (getReg_jal_x0 e4 _ .x19).trans (by rw [he4_eq, getReg_pc4, he3_19]),
        (mem_jal_x0 e4 _).trans (by rw [he4_eq, mem_setPC, he3_mem]), by decide,
        fun r h8 h18 h19 => (getReg_jal_x0 e4 _ r).trans (by rw [he4_eq, getReg_pc4]; exact he3_reg r h8 h18 h19),
        fun f => ?_⟩
      rw [show 5 + f = 3 + (1 + (1 + f)) by omega, hrun3,
          exec_step_one e3 e4 _ _ (fetch_levelTailInstrs 36 (by decide) e3 (by rw [pe3])) (ord_bne e3 _ _ _),
          exec_step_one e4 t _ _ (fetch_base_273 e4 pe4) (ord_jal e4 _ _)]
      simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
    · have hne : e3.getReg .x18 ≠ e3.getReg .x0 := by
        rw [he3_18, getReg_x0]; intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 64)] at ht
        change rem - 1 = 0 at ht; omega
      have he4_eq : e4 = e3.setPC (e3.pc + signExtend13 (BitVec.ofNat 13 7192)) := bne_taken_eq e3 .x18 .x0 _ hne
      have pe4 : e4.pc = wordPC 22 := by
        rw [he4_eq, pc_setPC, pe3]
        exact se13_neg_at 272 1000 (by decide) (by decide) (by decide) (by decide) (by norm_num)
      refine ⟨e4, 4, by rw [if_neg hr1, pe4],
        by rw [he4_eq, getReg_pc4, he3_8],
        by rw [he4_eq, getReg_pc4, he3_18],
        by rw [he4_eq, getReg_pc4, he3_19],
        by rw [he4_eq, mem_setPC, he3_mem], by decide,
        fun r h8 h18 h19 => by rw [he4_eq, getReg_pc4]; exact he3_reg r h8 h18 h19,
        fun f => ?_⟩
      rw [show 4 + f = 3 + (1 + f) by omega, hrun3,
          exec_step_one e3 e4 _ _ (fetch_levelTailInstrs 36 (by decide) e3 (by rw [pe3])) (ord_bne e3 _ _ _)]
      simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  -- Compare 1 dword at `ch[246 + 3*kw .. 248 + 3*kw]` (`kw ∈ 0..3`).
  have hcmp_dw : ∀ (u : MachineState) (kw : Nat), kw < 4 →
      u.pc = wordPC (246 + 3 * kw) →
      u.getReg .x23 = BitVec.ofNat 64 OUT_BUF →
      u.getReg .x28 = BitVec.ofNat 64 (NODE_BUF + 32 * g) →
      (u.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * g + 8 * kw)) ≠
        u.getMem (BitVec.ofNat 64 (OUT_BUF + 8 * kw)) →
        ∃ tr : MachineState,
          checkEvaluation oracle (recordRows (execute cimg 6 u false)) = ((⟨.failure, tr, 6, 0⟩, []), 0)) ∧
      (u.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * g + 8 * kw)) =
        u.getMem (BitVec.ofNat 64 (OUT_BUF + 8 * kw)) →
        ∃ v : MachineState,
          v.pc = wordPC (246 + 3 * (kw + 1)) ∧ v.mem = u.mem ∧
          (∀ r, r ≠ .x29 → r ≠ .x30 → v.getReg r = u.getReg r) ∧
          (∀ f, execute cimg (3 + f) u false = (do let z ← execute cimg f v false; pure (z.charge 3 0)))) := by
    intro u kw hkw upc hu23 hu28
    have hna : u.getReg .x28 + signExtend12 (BitVec.ofNat 12 (8 * kw)) = BitVec.ofNat 64 (NODE_BUF + 32 * g + 8 * kw) := by
      rw [hu28, se12_ofNat_lt (8 * kw) (by omega)]
      exact bv_add_ofNat (NODE_BUF + 32 * g) (8 * kw) (by unfold NODE_BUF; omega)
    let v1 := execInstrBr u (.LD .x29 .x28 (BitVec.ofNat 12 (8 * kw)))
    have pv1 : v1.pc = wordPC (246 + 3 * kw + 1) := pc_ld u _ _ _ (246 + 3 * kw) upc
    have hv1_23 : v1.getReg .x23 = BitVec.ofNat 64 OUT_BUF := (reg_ld_ne u .x29 .x28 _ .x23 (by decide)).trans hu23
    have hoa : v1.getReg .x23 + signExtend12 (BitVec.ofNat 12 (8 * kw)) = BitVec.ofNat 64 (OUT_BUF + 8 * kw) := by
      rw [hv1_23, se12_ofNat_lt (8 * kw) (by omega)]
      exact bv_add_ofNat OUT_BUF (8 * kw) (by unfold OUT_BUF CheckHard.OUT_BUF; omega)
    let v2 := execInstrBr v1 (.LD .x30 .x23 (BitVec.ofNat 12 (8 * kw)))
    have pv2 : v2.pc = wordPC (246 + 3 * kw + 2) := pc_ld v1 _ _ _ (246 + 3 * kw + 1) pv1
    have h29_2 : v2.getReg .x29 = u.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * g + 8 * kw)) := by
      rw [reg_ld_ne v1 .x30 .x23 _ .x29 (by decide), reg_ld_eq u .x29 .x28 _ (by decide), hna]
    have h30_2 : v2.getReg .x30 = u.getMem (BitVec.ofNat 64 (OUT_BUF + 8 * kw)) := by
      rw [reg_ld_eq v1 .x30 .x23 _ (by decide), hoa]
      simp only [MachineState.getMem]; rfl
    have hf0 : fetch cimg u = some (.base (.LD .x29 .x28 (BitVec.ofNat 12 (8 * kw)))) := by
      have hf := fetch_levelTailInstrs (10 + 3 * kw) (by omega) u (by rw [upc]; congr 1; omega)
      have aux : ∀ j : Fin 4, levelTailInstrs.getD (10 + 3 * j.val) .EBREAK =
          .LD .x29 .x28 (BitVec.ofNat 12 (8 * j.val)) := by decide +kernel
      rwa [aux ⟨kw, hkw⟩] at hf
    have hf1 : fetch cimg v1 = some (.base (.LD .x30 .x23 (BitVec.ofNat 12 (8 * kw)))) := by
      have hf := fetch_levelTailInstrs (11 + 3 * kw) (by omega) v1 (by rw [pv1]; congr 1; omega)
      have aux : ∀ j : Fin 4, levelTailInstrs.getD (11 + 3 * j.val) .EBREAK =
          .LD .x30 .x23 (BitVec.ofNat 12 (8 * j.val)) := by decide +kernel
      rwa [aux ⟨kw, hkw⟩] at hf
    have hf2 : fetch cimg v2 = some (.base (.BNE .x29 .x30 (BitVec.ofNat 13 (464 - 12 * kw)))) := by
      have hf := fetch_levelTailInstrs (12 + 3 * kw) (by omega) v2 (by rw [pv2]; congr 1; omega)
      have aux : ∀ j : Fin 4, levelTailInstrs.getD (12 + 3 * j.val) .EBREAK =
          .BNE .x29 .x30 (BitVec.ofNat 13 (464 - 12 * j.val)) := by decide +kernel
      rwa [aux ⟨kw, hkw⟩] at hf
    let v3 := execInstrBr v2 (.BNE .x29 .x30 (BitVec.ofNat 13 (464 - 12 * kw)))
    have hrun2 : ∀ f, execute cimg (2 + f) u false =
        (do let z ← execute cimg f v2 false; pure (z.charge 2 0)) := fun f => by
      rw [show 2 + f = 1 + (1 + f) by omega,
          exec_step_one u v1 _ _ hf0 (ord_ld u _ _ _
            (by rw [hna, BitVec.toNat_ofNat]; unfold NODE_BUF; omega)
            (by rw [hna, BitVec.toNat_ofNat]; unfold NODE_BUF MEM_CAP; omega)),
          exec_step_one v1 v2 _ _ hf1 (ord_ld v1 _ _ _
            (by rw [hoa, BitVec.toNat_ofNat]; unfold OUT_BUF CheckHard.OUT_BUF; omega)
            (by rw [hoa, BitVec.toNat_ofNat]; unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; omega))]
      simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]
    constructor
    · intro hne
      have hv3_eq : v3 = v2.setPC (v2.pc + signExtend13 (BitVec.ofNat 13 (464 - 12 * kw))) :=
        bne_taken_eq v2 .x29 .x30 _ (by rw [h29_2, h30_2]; exact hne)
      have pv3 : v3.pc = wordPC 364 := by
        rw [hv3_eq, pc_setPC, pv2, se13_ofNat_lt (464 - 12 * kw) (by omega)]
        unfold wordPC; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      obtain ⟨tr, htr⟩ := reject_364_run oracle v3 0 pv3
      refine ⟨tr, ?_⟩
      rw [show (6 : Nat) = 2 + (1 + (3 + 0)) by decide,
          eval_record_exec_bind oracle u v2 2 0 2 hrun2,
          eval_record_step_one oracle v2 v3 _ _ hf2 (ord_bne v2 _ _ _), htr]
      simp [Execution.charge, instructionCycles]
    · intro heq
      have hv3_eq : v3 = v2.setPC (v2.pc + 4) :=
        bne_not_eq v2 .x29 .x30 _ (by rw [h29_2, h30_2]; exact heq)
      have pv3 : v3.pc = wordPC (246 + 3 * (kw + 1)) := by
        rw [hv3_eq, pc_setPC, pv2, wordPC_add4]; congr 1
      refine ⟨v3, pv3, by rw [hv3_eq, mem_setPC, mem_ld v1, mem_ld u],
        fun r h29 h30 => by
          rw [hv3_eq, getReg_pc4]; exact (reg_ld_ne v1 .x30 .x23 _ r h30).trans (reg_ld_ne u .x29 .x28 _ r h29),
        fun f => ?_⟩
      rw [show 3 + f = 2 + (1 + f) by omega, hrun2, exec_step_one v2 v3 _ _ hf2 (ord_bne v2 _ _ _)]
      simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]
  let b5 := execInstrBr a5 (.BEQ .x29 .x0 (BitVec.ofNat 13 56))
  have hf245 := fetch_levelTailInstrs 9 (by decide) a5 (by rw [pa5])
  have hrun6 : ∀ f, execute cimg (6 + f) s false =
      (do let z ← execute cimg f b5 false; pure (z.charge 6 0)) := fun f => by
    rw [show 6 + f = 5 + (1 + f) by omega, hrun5, exec_step_one a5 b5 _ _ hf245 (ord_beq a5 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  have hfail_lift : ∀ (k : Nat) (tr : MachineState), k ≤ 15 →
      checkEvaluation oracle (recordRows (execute cimg k b5 false)) = ((⟨.failure, tr, k, 0⟩, []), 0) →
      ∃ ex : Execution,
        checkEvaluation oracle (recordRows (execute cimg (21 + fuel) s false)) = ((ex, []), 0) ∧
        ex.exit = .failure ∧ ex.cycles ≤ 21 ∧ ex.oracleCalls = 0 := fun k tr hk h => by
    have hfull : checkEvaluation oracle (recordRows (execute cimg (6 + k) s false)) =
        ((⟨.failure, tr, 6 + k, 0⟩, []), 0) := by
      rw [eval_record_exec_bind oracle s b5 6 0 6 hrun6 k, h]
      simp [Execution.charge]
    have hdone := eval_record_add_done oracle s (6 + k) (15 - k + fuel) ⟨.failure, tr, 6 + k, 0⟩ [] 0
      (by simp) hfull
    rw [show 6 + k + (15 - k + fuel) = 21 + fuel by omega] at hdone
    exact ⟨⟨.failure, tr, 6 + k, 0⟩, hdone, rfl, show 6 + k ≤ 21 by omega, rfl⟩
  constructor
  · rintro ⟨hmk, hnm⟩
    have hb5_eq : b5 = a5.setPC (a5.pc + 4) := beq_not_eq a5 .x29 .x0 _ (by rw [h29_5, getReg_x0]; exact hmk)
    have pb5 : b5.pc = wordPC 246 := by rw [hb5_eq, pc_setPC, pa5, wordPC_add4]
    have hb5_23 : b5.getReg .x23 = BitVec.ofNat 64 OUT_BUF := by
      rw [hb5_eq, getReg_pc4, ha5_reg .x23 (by decide) (by decide) (by decide), hx23]
    have hb5_28 : b5.getReg .x28 = BitVec.ofNat 64 (NODE_BUF + 32 * g) := by
      rw [hb5_eq, getReg_pc4, reg_ld_ne a4 .x29 .x7 _ .x28 (by decide), h28_4]
    have hb5_mem : b5.mem = s.mem := by rw [hb5_eq, mem_setPC, ha5_mem]
    have hne_kw : ∃ kw < 4, s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * g + 8 * kw)) ≠
        s.getMem (BitVec.ofNat 64 (OUT_BUF + 8 * kw)) := by
      by_contra hall; push_neg at hall
      exact hnm (readBuf32_eq_of_dwords s s (NODE_BUF + 32 * g) OUT_BUF
        (by unfold NODE_BUF; omega) (by unfold OUT_BUF CheckHard.OUT_BUF; decide)
        (by unfold NODE_BUF MEM_CAP; omega) (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num) hall)
    by_cases h0 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * g + 0)) ≠ s.getMem (BitVec.ofNat 64 (OUT_BUF + 0))
    · obtain ⟨tr, htr⟩ := (hcmp_dw b5 0 (by decide) pb5 hb5_23 hb5_28).1 (by simpa [MachineState.getMem, hb5_mem] using h0)
      exact hfail_lift 6 tr (by decide) htr
    · push_neg at h0
      obtain ⟨w1, pw1, mw1, rw1, run1⟩ := (hcmp_dw b5 0 (by decide) pb5 hb5_23 hb5_28).2 (by simpa [MachineState.getMem, hb5_mem] using h0)
      have mw1s : w1.mem = s.mem := mw1.trans hb5_mem
      have w1_23 : w1.getReg .x23 = BitVec.ofNat 64 OUT_BUF := (rw1 .x23 (by decide) (by decide)).trans hb5_23
      have w1_28 : w1.getReg .x28 = BitVec.ofNat 64 (NODE_BUF + 32 * g) := (rw1 .x28 (by decide) (by decide)).trans hb5_28
      by_cases h1 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * g + 8)) ≠ s.getMem (BitVec.ofNat 64 (OUT_BUF + 8))
      · obtain ⟨tr, htr⟩ := (hcmp_dw w1 1 (by decide) pw1 w1_23 w1_28).1 (by simpa [MachineState.getMem, mw1s] using h1)
        exact hfail_lift 9 tr (by decide) (by
          rw [show (9 : Nat) = 3 + 6 by decide, eval_record_exec_bind oracle b5 w1 3 0 3 run1 6, htr]
          simp [Execution.charge])
      · push_neg at h1
        obtain ⟨w2, pw2, mw2, rw2, run2⟩ := (hcmp_dw w1 1 (by decide) pw1 w1_23 w1_28).2 (by simpa [MachineState.getMem, mw1s] using h1)
        have mw2s : w2.mem = s.mem := mw2.trans mw1s
        have w2_23 : w2.getReg .x23 = BitVec.ofNat 64 OUT_BUF := (rw2 .x23 (by decide) (by decide)).trans w1_23
        have w2_28 : w2.getReg .x28 = BitVec.ofNat 64 (NODE_BUF + 32 * g) := (rw2 .x28 (by decide) (by decide)).trans w1_28
        by_cases h2 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * g + 16)) ≠ s.getMem (BitVec.ofNat 64 (OUT_BUF + 16))
        · obtain ⟨tr, htr⟩ := (hcmp_dw w2 2 (by decide) pw2 w2_23 w2_28).1 (by simpa [MachineState.getMem, mw2s] using h2)
          exact hfail_lift 12 tr (by decide) (by
            rw [show (12 : Nat) = 3 + (3 + 6) by decide,
                eval_record_exec_bind oracle b5 w1 3 0 3 run1 9,
                eval_record_exec_bind oracle w1 w2 3 0 3 run2 6, htr]
            simp [Execution.charge])
        · push_neg at h2
          obtain ⟨w3, pw3, mw3, rw3, run3⟩ := (hcmp_dw w2 2 (by decide) pw2 w2_23 w2_28).2 (by simpa [MachineState.getMem, mw2s] using h2)
          have mw3s : w3.mem = s.mem := mw3.trans mw2s
          have h3 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * g + 24)) ≠ s.getMem (BitVec.ofNat 64 (OUT_BUF + 24)) := by
            obtain ⟨kw, hkw, hne⟩ := hne_kw
            interval_cases kw
            · exact (hne h0).elim
            · exact (hne h1).elim
            · exact (hne h2).elim
            · exact hne
          obtain ⟨tr, htr⟩ := (hcmp_dw w3 3 (by decide) pw3
            ((rw3 .x23 (by decide) (by decide)).trans w2_23)
            ((rw3 .x28 (by decide) (by decide)).trans w2_28)).1 (by simpa [MachineState.getMem, mw3s] using h3)
          exact hfail_lift 15 tr (le_refl 15) (by
            rw [show (15 : Nat) = 3 + (3 + (3 + 6)) by decide,
                eval_record_exec_bind oracle b5 w1 3 0 3 run1 12,
                eval_record_exec_bind oracle w1 w2 3 0 3 run2 9,
                eval_record_exec_bind oracle w2 w3 3 0 3 run3 6, htr]
            simp [Execution.charge])
  · intro hor
    by_cases hmk : s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0
    · -- Unmarked branch: `ch[245] -> 259`, copy 4 dwords `OUT_BUF -> NODE_BUF+32*g`, set `MARK[g] = 1`, epilogue (`20`/`21` steps).
      have hb5_eq : b5 = a5.setPC (a5.pc + signExtend13 (BitVec.ofNat 13 56)) :=
        beq_taken_eq a5 .x29 .x0 _ (by rw [h29_5, hmk, getReg_x0])
      have pb5 : b5.pc = wordPC 259 := by rw [hb5_eq, pc_setPC, pa5, se13_ofNat_lt 56 (by omega)]; rfl
      have hb5_23 : b5.getReg .x23 = BitVec.ofNat 64 OUT_BUF := by
        rw [hb5_eq, getReg_pc4, ha5_reg .x23 (by decide) (by decide) (by decide), hx23]
      have hb5_28 : b5.getReg .x28 = BitVec.ofNat 64 (NODE_BUF + 32 * g) := by
        rw [hb5_eq, getReg_pc4, reg_ld_ne a4 .x29 .x7 _ .x28 (by decide), h28_4]
      have hb5_mem : b5.mem = s.mem := by rw [hb5_eq, mem_setPC, ha5_mem]
      have hf_cp : ∀ j < 8, ∀ u : MachineState, u.pc = wordPC (259 + j) →
          fetch cimg u = some (.base ((dwordCopySeq .x23 .x28 0 0 4).getD j .EBREAK)) := fun j hj u hu => by
        have hf := fetch_levelTailInstrs (23 + j) (by omega) u (by rw [hu]; congr 1; omega)
        have aux : ∀ k : Fin 8, levelTailInstrs.getD (23 + k.val) .EBREAK = (dwordCopySeq .x23 .x28 0 0 4).getD k.val .EBREAK := by
          decide +kernel
        rwa [aux ⟨j, hj⟩] at hf
      obtain ⟨c, hc_pc, hc_reg, hc_in, hc_out, hc_run⟩ :=
        copy_dwords_run_all b5 .x23 .x28 OUT_BUF (NODE_BUF + 32 * g) 0 0 4 259
          (by decide) (by decide) hb5_23 hb5_28 pb5
          (by unfold OUT_BUF CheckHard.OUT_BUF; decide) (by unfold NODE_BUF; omega) (by decide) (by decide)
          (by decide) (by decide) (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num) (by unfold NODE_BUF MEM_CAP; omega)
          (Or.inl (by unfold OUT_BUF CheckHard.OUT_BUF NODE_BUF; omega)) hf_cp
      let m1 := execInstrBr c (.ADDI .x29 .x0 (BitVec.ofNat 12 1))
      let m2 := execInstrBr m1 (.SD .x7 .x29 (BitVec.ofNat 12 0))
      have pm1 : m1.pc = wordPC 268 := pc_addi c _ _ _ 267 (by rw [hc_pc])
      have pm2 : m2.pc = wordPC 269 := pc_sd m1 _ _ _ 268 pm1
      have hm1_7 : m1.getReg .x7 = BitVec.ofNat 64 (MARK_BUF + 8 * g) := by
        rw [reg_addi_ne c .x29 .x0 _ .x7 (by decide), hc_reg .x7 (by decide),
            hb5_eq, getReg_pc4, reg_ld_ne a4 .x29 .x7 _ .x7 (by decide), h7_4]
      have hm1_29 : m1.getReg .x29 = 1 := by
        rw [reg_addi_eq c .x29 .x0 _ (by decide), getReg_x0, se12_ofNat_lt 1 (by omega)]; rfl
      have hm2_mem_eq : m2.mem = (c.setMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) 1).mem := by
        rw [mem_sd m1, hm1_7, se12_ofNat_lt 0 (by omega), BitVec.add_zero, hm1_29]
        dsimp only [MachineState.setMem]; rw [mem_addi c]
      have hm2_ne : ∀ a, a ≠ BitVec.ofNat 64 (MARK_BUF + 8 * g) → m2.getMem a = c.getMem a := fun a hne => by
        simp only [MachineState.getMem, hm2_mem_eq]
        exact MachineState.getMem_setMem_ne hne
      have hm2_mk : m2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1 := by
        simp only [MachineState.getMem, hm2_mem_eq]; exact getMem_setMem_self c _ 1
      obtain ⟨t, st, tpc, t8, t18, t19, tmem, hst, treg, trun⟩ := hepi m2 pm2
        ((reg_sd m1 _ _ _ .x8).trans ((reg_addi_ne c .x29 .x0 _ .x8 (by decide)).trans ((hc_reg .x8 (by decide)).trans (by rw [hb5_eq, getReg_pc4, ha5_reg .x8 (by decide) (by decide) (by decide), hx8]))))
        ((reg_sd m1 _ _ _ .x18).trans ((reg_addi_ne c .x29 .x0 _ .x18 (by decide)).trans ((hc_reg .x18 (by decide)).trans (by rw [hb5_eq, getReg_pc4, ha5_reg .x18 (by decide) (by decide) (by decide), hx18]))))
        ((reg_sd m1 _ _ _ .x19).trans ((reg_addi_ne c .x29 .x0 _ .x19 (by decide)).trans ((hc_reg .x19 (by decide)).trans (by rw [hb5_eq, getReg_pc4, ha5_reg .x19 (by decide) (by decide) (by decide), hx19]))))
      refine ⟨t, 16 + st, 16 + st, tpc, t8, t18, t19,
        by simp only [MachineState.getMem, tmem]; exact hm2_mk,
        readBuffer_eq_of_bytes t s _ _ 32 (fun j hj => by
          have htm : t.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * g + j)) = c.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * g + j)) := by
            unfold MachineState.getByte; apply congrArg (fun w => extractByte w _)
            rw [show t.getMem (alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * g + j))) = m2.getMem (alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * g + j))) from by
              simp only [MachineState.getMem, tmem]]
            exact hm2_ne _ (by
              intro heq; have ht := congrArg BitVec.toNat heq
              rw [alignToDword_ofNat_lt (NODE_BUF + 32 * g + j) (by unfold NODE_BUF; omega),
                  BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (show NODE_BUF + 32 * g + j - (NODE_BUF + 32 * g + j) % 8 < 2 ^ 64 by unfold NODE_BUF; omega),
                  Nat.mod_eq_of_lt (show MARK_BUF + 8 * g < 2 ^ 64 by unfold MARK_BUF; omega)] at ht
              unfold NODE_BUF MARK_BUF at ht; omega)
          have hci : c.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * g + j)) = b5.getByte (BitVec.ofNat 64 (OUT_BUF + j)) := by
            simpa using hc_in j hj
          exact htm.trans (hci.trans (by simp [MachineState.getByte, MachineState.getMem, hb5_mem]))),
        fun n hn1 hn2 hng =>
          ⟨by rw [show t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = m2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) from by
                    simp only [MachineState.getMem, tmem],
                  hm2_ne _ (by
                    intro heq; have ht := congrArg BitVec.toNat heq
                    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by unfold MARK_BUF; omega), Nat.mod_eq_of_lt (by unfold MARK_BUF; omega)] at ht
                    unfold MARK_BUF at ht; omega)]
              exact getMem_eq_of_bytes8 c s (MARK_BUF + 8 * n) (MARK_BUF + 8 * n)
                (by unfold MARK_BUF; omega) (by unfold MARK_BUF; omega)
                (by unfold MARK_BUF MEM_CAP; omega) (by unfold MARK_BUF MEM_CAP; omega)
                (fun j hj => (hc_out _ (by unfold MARK_BUF; omega) (Or.inl (by unfold MARK_BUF NODE_BUF; omega))).trans
                  (by simp [MachineState.getByte, MachineState.getMem, hb5_mem])),
           readBuffer_eq_of_bytes t s _ _ 32 (fun j hj => by
            have htm : t.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * n + j)) = c.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * n + j)) := by
              unfold MachineState.getByte; apply congrArg (fun w => extractByte w _)
              rw [show t.getMem (alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + j))) = m2.getMem (alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + j))) from by
                simp only [MachineState.getMem, tmem]]
              exact hm2_ne _ (by
                intro heq; have ht := congrArg BitVec.toNat heq
                rw [alignToDword_ofNat_lt (NODE_BUF + 32 * n + j) (by unfold NODE_BUF; omega),
                    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (show NODE_BUF + 32 * n + j - (NODE_BUF + 32 * n + j) % 8 < 2 ^ 64 by unfold NODE_BUF; omega),
                    Nat.mod_eq_of_lt (show MARK_BUF + 8 * g < 2 ^ 64 by unfold MARK_BUF; omega)] at ht
                unfold NODE_BUF MARK_BUF at ht; omega)
            exact htm.trans ((hc_out _ (by unfold NODE_BUF; omega) (by omega)).trans
              (by simp [MachineState.getByte, MachineState.getMem, hb5_mem])))⟩,
        fun b hb hmk_out hnd_out => by
          have htm : t.getByte (BitVec.ofNat 64 b) = c.getByte (BitVec.ofNat 64 b) := by
            unfold MachineState.getByte; apply congrArg (fun w => extractByte w _)
            rw [show t.getMem (alignToDword (BitVec.ofNat 64 b)) = m2.getMem (alignToDword (BitVec.ofNat 64 b)) from by
              simp only [MachineState.getMem, tmem]]
            exact hm2_ne _ (by
              intro heq; have ht := congrArg BitVec.toNat heq
              rw [alignToDword_ofNat_lt b hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : b - b % 8 < 2 ^ 64),
                  Nat.mod_eq_of_lt (show MARK_BUF + 8 * g < 2 ^ 64 by unfold MARK_BUF; omega)] at ht
              rcases hmk_out with h | h <;> omega)
          exact htm.trans ((hc_out b hb hnd_out).trans (by simp [MachineState.getByte, MachineState.getMem, hb5_mem])),
        by omega, by omega,
        fun r h7 h8 h18 h19 h28 h29 h30 h31 =>
          (treg r h8 h18 h19).trans ((reg_sd m1 _ _ _ r).trans ((reg_addi_ne c .x29 .x0 _ r h29).trans
            ((hc_reg r h31).trans (by rw [hb5_eq, getReg_pc4]; exact ha5_reg r h7 h28 h29)))),
        fun f => ?_⟩
      rw [show 16 + st + f = 6 + (8 + (1 + (1 + (st + f)))) by omega,
          eval_record_exec_bind oracle s b5 6 0 6 hrun6,
          eval_record_exec_bind oracle b5 c 8 0 8 hc_run,
          eval_record_step_one oracle c m1 _ _ (fetch_levelTailInstrs 31 (by decide) c (by rw [hc_pc])) (ord_addi c _ _ _),
          eval_record_step_one oracle m1 m2 _ _ (fetch_levelTailInstrs 32 (by decide) m1 (by rw [pm1]))
            (ord_sd m1 _ _ _
              (by rw [hm1_7, se12_ofNat_lt 0 (by omega), BitVec.add_zero, BitVec.toNat_ofNat]; unfold MARK_BUF; omega)
              (by rw [hm1_7, se12_ofNat_lt 0 (by omega), BitVec.add_zero, BitVec.toNat_ofNat]; unfold MARK_BUF MEM_CAP; omega)),
          eval_record_exec_bind oracle m2 t st 0 st trun]
      have hc31 : instructionCycles (.base (levelTailInstrs.getD 31 .EBREAK)) = 1 := by decide +kernel
      have hc32 : instructionCycles (.base (levelTailInstrs.getD 32 .EBREAK)) = 1 := by decide +kernel
      cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
      | mk pq m =>
        rcases pq with ⟨ex, rs⟩; cases ex
        simp only [Execution.charge, hc31, hc32]
        exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) rfl
    · -- Marked & matching branch: `ch[245..258] -> 269..273` (`23` or `24` steps/cycles).
      have hmk1 : s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1 :=
        hmark_bin.resolve_left hmk
      have hm_eq : matches_node := hor.resolve_left (not_not.mpr hmk)
      have hb5_eq : b5 = a5.setPC (a5.pc + 4) := beq_not_eq a5 .x29 .x0 _ (by rw [h29_5, getReg_x0]; exact hmk)
      have pb5 : b5.pc = wordPC 246 := by rw [hb5_eq, pc_setPC, pa5, wordPC_add4]
      have hb5_23 : b5.getReg .x23 = BitVec.ofNat 64 OUT_BUF := by
        rw [hb5_eq, getReg_pc4, ha5_reg .x23 (by decide) (by decide) (by decide), hx23]
      have hb5_28 : b5.getReg .x28 = BitVec.ofNat 64 (NODE_BUF + 32 * g) := by
        rw [hb5_eq, getReg_pc4, reg_ld_ne a4 .x29 .x7 _ .x28 (by decide), h28_4]
      have hb5_mem : b5.mem = s.mem := by rw [hb5_eq, mem_setPC, ha5_mem]
      have hdw : ∀ kw < 4, s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 * g + 8 * kw)) =
          s.getMem (BitVec.ofNat 64 (OUT_BUF + 8 * kw)) :=
        dwords_eq_of_readBuf32 s s (NODE_BUF + 32 * g) OUT_BUF
          (by unfold NODE_BUF; omega) (by unfold OUT_BUF CheckHard.OUT_BUF; decide)
          (by unfold NODE_BUF MEM_CAP; omega) (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num) hm_eq
      obtain ⟨w1, pw1, mw1, rw1, run1⟩ := (hcmp_dw b5 0 (by decide) pb5 hb5_23 hb5_28).2 (by simpa [MachineState.getMem, hb5_mem] using hdw 0 (by decide))
      obtain ⟨w2, pw2, mw2, rw2, run2⟩ := (hcmp_dw w1 1 (by decide) pw1
        ((rw1 .x23 (by decide) (by decide)).trans hb5_23)
        ((rw1 .x28 (by decide) (by decide)).trans hb5_28)).2 (by simpa [MachineState.getMem, mw1, hb5_mem] using hdw 1 (by decide))
      obtain ⟨w3, pw3, mw3, rw3, run3⟩ := (hcmp_dw w2 2 (by decide) pw2
        ((rw2 .x23 (by decide) (by decide)).trans ((rw1 .x23 (by decide) (by decide)).trans hb5_23))
        ((rw2 .x28 (by decide) (by decide)).trans ((rw1 .x28 (by decide) (by decide)).trans hb5_28))).2 (by simpa [MachineState.getMem, mw2, mw1, hb5_mem] using hdw 2 (by decide))
      obtain ⟨w4, pw4, mw4, rw4, run4⟩ := (hcmp_dw w3 3 (by decide) pw3
        ((rw3 .x23 (by decide) (by decide)).trans ((rw2 .x23 (by decide) (by decide)).trans ((rw1 .x23 (by decide) (by decide)).trans hb5_23)))
        ((rw3 .x28 (by decide) (by decide)).trans ((rw2 .x28 (by decide) (by decide)).trans ((rw1 .x28 (by decide) (by decide)).trans hb5_28)))).2 (by simpa [MachineState.getMem, mw3, mw2, mw1, hb5_mem] using hdw 3 (by decide))
      let j258 := execInstrBr w4 (.JAL .x0 (BitVec.ofNat 21 44))
      have pj258 : j258.pc = wordPC 269 := by
        rw [pc_jal_x0 w4, pw4]; exact se21_pos_at 258 44 269 (by decide) (by decide) (by decide) (by decide)
      have hw4_reg : ∀ r, r ≠ .x29 → r ≠ .x30 → w4.getReg r = b5.getReg r := fun r h29 h30 =>
        (rw4 r h29 h30).trans ((rw3 r h29 h30).trans ((rw2 r h29 h30).trans (rw1 r h29 h30)))
      have hw4_mem : w4.mem = s.mem := mw4.trans (mw3.trans (mw2.trans (mw1.trans hb5_mem)))
      obtain ⟨t, st, tpc, t8, t18, t19, tmem, hst, treg, trun⟩ := hepi j258 pj258
        ((getReg_jal_x0 w4 _ .x8).trans ((hw4_reg .x8 (by decide) (by decide)).trans (by rw [hb5_eq, getReg_pc4, ha5_reg .x8 (by decide) (by decide) (by decide), hx8])))
        ((getReg_jal_x0 w4 _ .x18).trans ((hw4_reg .x18 (by decide) (by decide)).trans (by rw [hb5_eq, getReg_pc4, ha5_reg .x18 (by decide) (by decide) (by decide), hx18])))
        ((getReg_jal_x0 w4 _ .x19).trans ((hw4_reg .x19 (by decide) (by decide)).trans (by rw [hb5_eq, getReg_pc4, ha5_reg .x19 (by decide) (by decide) (by decide), hx19])))
      have ht_mem_s : t.mem = s.mem := tmem.trans ((mem_jal_x0 w4 _).trans hw4_mem)
      refine ⟨t, 19 + st, 19 + st, tpc, t8, t18, t19,
        by rw [show t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) from by simp [MachineState.getMem, ht_mem_s]]; exact hmk1,
        (readBuffer_congr t s (NODE_BUF + 32 * g) 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht_mem_s])).trans hm_eq,
        fun n _ _ _ =>
          ⟨by simp [MachineState.getMem, ht_mem_s],
           readBuffer_congr t s (NODE_BUF + 32 * n) 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht_mem_s])⟩,
        fun _ _ _ _ => by simp [MachineState.getByte, MachineState.getMem, ht_mem_s],
        by omega, by omega,
        fun r h7 h8 h18 h19 h28 h29 h30 h31 =>
          (treg r h8 h18 h19).trans ((getReg_jal_x0 w4 _ r).trans ((hw4_reg r h29 h30).trans (by rw [hb5_eq, getReg_pc4]; exact ha5_reg r h7 h28 h29))),
        fun f => ?_⟩
      rw [show 19 + st + f = 6 + (3 + (3 + (3 + (3 + (1 + (st + f)))))) by omega,
          eval_record_exec_bind oracle s b5 6 0 6 hrun6,
          eval_record_exec_bind oracle b5 w1 3 0 3 run1,
          eval_record_exec_bind oracle w1 w2 3 0 3 run2,
          eval_record_exec_bind oracle w2 w3 3 0 3 run3,
          eval_record_exec_bind oracle w3 w4 3 0 3 run4,
          eval_record_step_one oracle w4 j258 _ _ (fetch_levelTailInstrs 22 (by decide) w4 (by rw [pw4])) (ord_jal w4 _ _),
          eval_record_exec_bind oracle j258 t st 0 st trun]
      have hc22 : instructionCycles (.base (levelTailInstrs.getD 22 .EBREAK)) = 1 := by decide +kernel
      cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
      | mk pq m =>
        rcases pq with ⟨ex, rs⟩; cases ex
        simp only [Execution.charge, hc22]
        exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) rfl

end CommitGolfCandidate.W64C7.CheckRec2
