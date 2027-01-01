import CommitGolfCandidate.W64C7CheckRec2

/-! Helpers for retaining all record data through execution. -/
namespace CommitGolfCandidate.W64C7.HonestSteps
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

theorem bv_add_ofNat (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt h]

theorem bv_sub_ofNat (a b : Nat) (hba : b ≤ a) (ha : a < 2 ^ 64) (hb : b ≤ 2048) (hb0 : 0 < b) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 (4096 - b)) = BitVec.ofNat 64 (a - b) := by
  rw [se12_neg b hb0 hb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

theorem bv_shl_ofNat (a k : Nat) (h : a * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right a (by positivity)) h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt h]

theorem bv_shr_ofNat (a k : Nat) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self a _) ha)]

theorem bv_and_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 b = BitVec.ofNat 64 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  have hle : a &&& b ≤ a := Nat.and_le_left
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : a &&& b < 2 ^ 64)]

theorem bv_xor_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hx : a ^^^ b < 2 ^ 64) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b = BitVec.ofNat 64 (a ^^^ b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hx]

theorem bv_ult_iff_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true ↔ a < b := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem getReg_wr_eq (s : MachineState) (rd : Reg) (v : Word) (h : rd ≠ .x0) :
    ((s.setReg rd v).setPC (s.pc + 4)).getReg rd = v := by
  rw [getReg_setPC, getReg_setReg_eq _ _ _ h]

theorem getReg_wr_ne (s : MachineState) (rd r : Reg) (v : Word) (h : r ≠ rd) :
    ((s.setReg rd v).setPC (s.pc + 4)).getReg r = s.getReg r := by
  rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h]

theorem getReg_pc4 (s : MachineState) (npc : Word) (r : Reg) :
    (s.setPC npc).getReg r = s.getReg r :=
  getReg_setPC s npc r

theorem getReg_jal_x0 (s : MachineState) (imm : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := by
  unfold execInstrBr; rw [getReg_setPC, getReg_setReg_x0]

theorem pc_jal_x0 (s : MachineState) (imm : BitVec 21) :
    (execInstrBr s (.JAL .x0 imm)).pc = s.pc + signExtend21 imm := by
  unfold execInstrBr; exact pc_setPC _ _

theorem mem_jal_x0 (s : MachineState) (imm : BitVec 21) :
    (execInstrBr s (.JAL .x0 imm)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

theorem pc_add_reg (s : MachineState) (rd rs1 rs2 : Reg) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.ADD rd rs1 rs2)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

theorem pc_addi (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.ADDI rd rs1 imm)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

theorem pc_andi (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.ANDI rd rs1 imm)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

theorem pc_xori (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.XORI rd rs1 imm)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

theorem pc_slli (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.SLLI rd rs1 sh)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

theorem pc_srli (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.SRLI rd rs1 sh)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

theorem pc_lui (s : MachineState) (rd : Reg) (imm : BitVec 20) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.LUI rd imm)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

theorem pc_sh (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.SH rs1 rs2 imm)).pc = wordPC (i + 1) := by
  unfold execInstrBr; rw [pc_setPC, h, wordPC_add4]

theorem reg_add_eq (s : MachineState) (rd rs1 rs2 : Reg) (h : rd ≠ .x0) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg rd = s.getReg rs1 + s.getReg rs2 := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

theorem reg_add_ne (s : MachineState) (rd rs1 rs2 r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

theorem reg_addi_eq (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg rd = s.getReg rs1 + signExtend12 imm := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

theorem reg_addi_ne (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

theorem reg_andi_eq (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr s (.ANDI rd rs1 imm)).getReg rd = s.getReg rs1 &&& signExtend12 imm := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

theorem reg_andi_ne (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.ANDI rd rs1 imm)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

theorem reg_xori_eq (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr s (.XORI rd rs1 imm)).getReg rd = s.getReg rs1 ^^^ signExtend12 imm := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

theorem reg_xori_ne (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.XORI rd rs1 imm)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

theorem reg_slli_eq (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) (h : rd ≠ .x0) :
    (execInstrBr s (.SLLI rd rs1 sh)).getReg rd = s.getReg rs1 <<< sh.toNat := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

theorem reg_slli_ne (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.SLLI rd rs1 sh)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

theorem reg_srli_eq (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) (h : rd ≠ .x0) :
    (execInstrBr s (.SRLI rd rs1 sh)).getReg rd = s.getReg rs1 >>> sh.toNat := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

theorem reg_srli_ne (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.SRLI rd rs1 sh)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

theorem reg_lui_eq (s : MachineState) (rd : Reg) (imm : BitVec 20) (h : rd ≠ .x0) :
    (execInstrBr s (.LUI rd imm)).getReg rd = BitVec.signExtend 64 (imm.zeroExtend 32 <<< 12) := by
  unfold execInstrBr; exact getReg_wr_eq s rd _ h

theorem reg_lui_ne (s : MachineState) (rd : Reg) (imm : BitVec 20) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.LUI rd imm)).getReg r = s.getReg r := by
  unfold execInstrBr; exact getReg_wr_ne s rd r _ h

theorem reg_sh (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) (r : Reg) :
    (execInstrBr s (.SH rs1 rs2 imm)).getReg r = s.getReg r := by
  unfold execInstrBr; rw [getReg_setPC]; rfl

theorem mem_add (s : MachineState) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.ADD rd rs1 rs2)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

theorem mem_addi (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

theorem mem_andi (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ANDI rd rs1 imm)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

theorem mem_xori (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.XORI rd rs1 imm)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

theorem mem_slli (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SLLI rd rs1 sh)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

theorem mem_srli (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SRLI rd rs1 sh)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

theorem mem_lui (s : MachineState) (rd : Reg) (imm : BitVec 20) :
    (execInstrBr s (.LUI rd imm)).mem = s.mem := by
  unfold execInstrBr; rw [mem_setPC, mem_setReg]

theorem mem_sh (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.SH rs1 rs2 imm)).mem =
      (s.setHalfword (s.getReg rs1 + signExtend12 imm) ((s.getReg rs2).truncate 16)).mem := by
  unfold execInstrBr; exact mem_setPC _ _

theorem beq_taken_eq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.getReg rs1 = s.getReg rs2) :
    execInstrBr s (.BEQ rs1 rs2 imm) = s.setPC (s.pc + signExtend13 imm) := by
  simp [execInstrBr, h]

theorem beq_not_eq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.getReg rs1 ≠ s.getReg rs2) :
    execInstrBr s (.BEQ rs1 rs2 imm) = s.setPC (s.pc + 4) := by
  simp [execInstrBr, h]

theorem bne_taken_eq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.getReg rs1 ≠ s.getReg rs2) :
    execInstrBr s (.BNE rs1 rs2 imm) = s.setPC (s.pc + signExtend13 imm) := by
  simp [execInstrBr, h]

theorem bne_not_eq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.getReg rs1 = s.getReg rs2) :
    execInstrBr s (.BNE rs1 rs2 imm) = s.setPC (s.pc + 4) := by
  simp [execInstrBr, h]

theorem bgeu_taken_eq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : BitVec.ult (s.getReg rs1) (s.getReg rs2) ≠ true) :
    execInstrBr s (.BGEU rs1 rs2 imm) = s.setPC (s.pc + signExtend13 imm) := by
  simp [execInstrBr, h]

theorem bgeu_not_eq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true) :
    execInstrBr s (.BGEU rs1 rs2 imm) = s.setPC (s.pc + 4) := by
  simp [execInstrBr, h]

/-- Semigroup law for coin-free `execute`: splits `a + b` steps at step `a`. -/
theorem execute_add (img : Image) (a b : Nat) (s : MachineState) :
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
theorem eval_record_add (oracle : Oracle) (s t : MachineState) (a b cyc calls : Nat)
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
theorem execute_add_pure (s t : MachineState) (a cyc : Nat)
    (h : execute cimg a s false = pure ⟨.unfinished, t, cyc, 0⟩) (f : Nat) :
    execute cimg (a + f) s false =
      (do let z ← execute cimg f t false; pure (z.charge cyc 0)) := by
  rw [execute_add cimg a f s, h]
  simp only [pure_bind, ↓reduceIte]

/-- Upgrades `copy_hwords_run` to quantify `∀ f : Nat` over the same output state `t`. -/
theorem copy_hwords_run_all (s : MachineState) (rs1 rs2 : Reg)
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
theorem copy_dwords_run_all (s : MachineState) (rs1 rs2 : Reg)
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

theorem readBuffer_eq_of_bytes (u w : MachineState) (a1 a2 len : Nat)
    (hbs : ∀ j < len, u.getByte (BitVec.ofNat 64 (a1 + j)) = w.getByte (BitVec.ofNat 64 (a2 + j))) :
    readBuffer u a1 len = readBuffer w a2 len := by
  apply BitVec.eq_of_toNat_eq
  rw [readBuffer_toNat, readBuffer_toNat]
  exact Finset.sum_congr rfl fun j hj => by rw [hbs j (Finset.mem_range.mp hj)]

theorem sum_range_bytes_lt (f : Nat → Byte) (n : Nat) :
    (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (8 * i)) < 2 ^ (8 * n) := by
  have aux : ∀ m, (∑ i ∈ Finset.range m, 255 * 2 ^ (8 * i)) < 2 ^ (8 * m) := by
    intro m; induction m with
    | zero => decide
    | succ m ihm =>
      rw [Finset.sum_range_succ, show 8 * (m + 1) = 8 * m + 8 by omega, Nat.pow_add]; omega
  calc _ ≤ ∑ i ∈ Finset.range n, 255 * 2 ^ (8 * i) :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by have := (f i).isLt; omega)
    _ < 2 ^ (8 * n) := aux n

theorem sh_zero_hi16_effect (s : MachineState) (base : Nat)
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
theorem u_of_zero_hi16 (node : Nat) (l r : State)
    (hodd : node % 2 = 1 → (l.extractLsb' 240 16 : BitVec 16) = 0)
    (heven : node % 2 = 0 → (r.extractLsb' 240 16 : BitVec 16) = 0) :
    U (pathPair node l r) := by
  unfold U tag swapW23 rightHalf pathPair
  by_cases he : node % 2 = 0
  · rw [if_pos he, BitVec.extractLsb'_append_eq_left]; exact heven he
  · rw [if_neg he, BitVec.extractLsb'_append_eq_left]; exact hodd (by omega)

theorem wideStore_hi16_zero (v : State) :
    (wideStore v).extractLsb' 240 16 = 0 := by
  unfold wideStore swapW23; exact BitVec.extractLsb'_append_eq_left

theorem hi16_zero_of_canonical {v : State} (hc : Canonical v) :
    v.extractLsb' 240 16 = 0 := by
  rw [← hc]; unfold swapW23
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, BitVec.getLsbD_append]
  have hge : ¬ 240 + i < 238 := by omega
  simp [hge]

theorem low238_hi16_zero (v : State) :
    (BitVec.ofNat 256 (low 238 v)).extractLsb' 240 16 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  unfold low swapW23
  have hlt : v.toNat % 2 ^ 238 < 2 ^ 240 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by decide))
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by decide))),
      Nat.div_eq_of_lt hlt]
  rfl

theorem readBuf64_eq_pathPair (s : MachineState) (node : Nat) (child sib : State)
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

theorem out_pair_dword_disj (b off : Nat) (hb : b < 2 ^ 64)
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


end CommitGolfCandidate.W64C7.HonestSteps
