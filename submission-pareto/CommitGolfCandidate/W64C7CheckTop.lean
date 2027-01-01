import CommitGolfCandidate.W64C7CheckLoop3

/-! # Top-level `W64-C7+d14+d8` checker contract (`c7_check_contracts`)

Composes:
1. `Check.entry_head_run` (`0 -> 1`)
2. `CheckCompose.entry_{reject,empty,ok}_run` (`1 -> fail | 360 | 1306`)
3. `CheckLoop3.record_loop_run` (`1306 -> fail | 1828`, `92 * K` calls)
4. `CheckCap.unpack_cap_run` (`1828 -> fail | 285`, `0` calls)
5. `CheckFrontier.frontier_walk_sound` (`285 -> accept | fail`) / `grind_1167_sound` (`1163`)

to discharge `Check.CheckContracts` unconditionally for `Artifact.submission`. -/
namespace CommitGolfCandidate.W64C7.CheckTop
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open TwoPermutationPrototype.Grouped (wordPC)
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckRec
open CommitGolfCandidate.W64C7.CheckCompose CommitGolfCandidate.W64C7.CheckRecord
open CommitGolfCandidate.W64C7.CheckLoop CommitGolfCandidate.W64C7.CheckLoop2
open CommitGolfCandidate.W64C7.CheckLoop3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode
  Artifact.commitCode Artifact.openingCode Artifact.checkCode
  Artifact.commitData Artifact.openingData Artifact.checkData

/-! ### Exact `Artifact.submission` check layout constants -/

abbrev ROOT_B : Nat := 4294971392
abbrev CHECK_STEPS : Nat := 2199023255552
abbrev PROOF_CAP : Nat := 8959041024

theorem sub_image_check : Artifact.submission.image .check = cimg := rfl
theorem sub_steps_check : Artifact.submission.steps .check = CHECK_STEPS := rfl
theorem sub_proof_cap : Artifact.submission.sizes.proof = PROOF_CAP := rfl

/-! ### Section 1: Initial state and `skipL2Post` properties -/

theorem init_pc (input : CheckInput) :
    (Artifact.submission.initialState .check input).pc = wordPC 0 := by
  rfl

theorem init_reg_x11 (input : CheckInput) :
    (Artifact.submission.initialState .check input).getReg .x11 = BitVec.ofNat 64 ROOT_B := by
  rfl

theorem init_reg_x13 (input : CheckInput) :
    (Artifact.submission.initialState .check input).getReg .x13 = BitVec.ofNat 64 IND_B := by
  rfl

theorem init_reg_x14 (input : CheckInput) :
    (Artifact.submission.initialState .check input).getReg .x14 = BitVec.ofNat 64 VAL_B := by
  rfl

theorem init_reg_x15 (input : CheckInput) :
    (Artifact.submission.initialState .check input).getReg .x15 = BitVec.ofNat 64 PRF_B := by
  rfl

theorem init_reg_x16 (input : CheckInput) :
    (Artifact.submission.initialState .check input).getReg .x16 = BitVec.ofNat 64 input.positions.card := by
  rfl

theorem init_reg_x17 (input : CheckInput) :
    (Artifact.submission.initialState .check input).getReg .x17 = BitVec.ofNat 64 input.proof.length := by
  rfl

private theorem initialState_mem_below_root (s : Submission) (input : Input s.sizes .check)
    (hdata : (s.image .check).data = [])
    (hcommit : ROOT_B ≤ s.layout.commitment) (hind : ROOT_B ≤ s.layout.indices)
    (hval : ROOT_B ≤ s.layout.values) (hprf : ROOT_B ≤ s.layout.proof)
    (a : Nat) (ha : a + 8 ≤ ROOT_B) :
    (s.initialState .check input).getMem (BitVec.ofNat 64 a) = 0 := by
  have hfind : ∀ (addr : Nat), addr < ROOT_B →
      (s.inputBuffers .check input).find?
        (fun b => decide (b.address ≤ addr ∧ addr < b.address + b.length)) = none := fun addr haddr => by
    rw [List.find?_eq_none]
    intro b hb
    simp only [Submission.inputBuffers, fixedBuffer, positionsBuffer, valuesBuffer,
      List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [decide_eq_true_eq, not_and_or, not_le]
    rcases hb with rfl | rfl | rfl | rfl
    · exact Or.inl (Nat.lt_of_lt_of_le haddr hcommit)
    · exact Or.inl (Nat.lt_of_lt_of_le haddr hind)
    · exact Or.inl (Nat.lt_of_lt_of_le haddr hval)
    · exact Or.inl (Nat.lt_of_lt_of_le haddr hprf)
  have hat : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ROOT_B at ha; omega)]
  unfold Submission.initialState MachineState.getMem
  simp only [mem_setReg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, show BitVec.toNat (0 : BitVec 64) = 0 from rfl]
  have hsum : ∑ j ∈ Finset.range 8,
      ((match (s.inputBuffers .check input).find?
          (fun (b : InputBuffer) => decide (b.address ≤ (BitVec.ofNat 64 a).toNat + j ∧
            (BitVec.ofNat 64 a).toNat + j < b.address + b.length)) with
        | some b => b.byteAt ((BitVec.ofNat 64 a).toNat + j - b.address)
        | none => if dataBase (s.image .check) ≤ (BitVec.ofNat 64 a).toNat + j then
            (s.image .check).data[(BitVec.ofNat 64 a).toNat + j - dataBase (s.image .check)]?.getD 0
          else 0).toNat * 2 ^ (8 * j)) = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    have hj8 : j < 8 := Finset.mem_range.mp hj
    rw [hat, hfind (a + j) (by omega), hdata]
    simp only [List.getElem?_nil, Option.getD_none, ite_self]
    change 0 * 2 ^ (8 * j) = 0
    exact Nat.zero_mul _
  exact (congrArg (· % 2 ^ 64) hsum).trans (Nat.zero_mod _)

theorem init_mem_below_root (input : CheckInput) (a : Nat) (ha : a + 8 ≤ ROOT_B) :
    (Artifact.submission.initialState .check input).getMem (BitVec.ofNat 64 a) = 0 :=
  initialState_mem_below_root Artifact.submission input
    (List.eq_nil_of_length_eq_zero (ArtifactEncoding.length_decode 8 Artifact.checkData))
    (Nat.le_refl _) (by change ROOT_B ≤ IND_B; unfold ROOT_B IND_B; omega)
    (by change ROOT_B ≤ VAL_B; unfold ROOT_B VAL_B; omega)
    (by change ROOT_B ≤ PRF_B; unfold ROOT_B PRF_B; omega) a ha

theorem init_mark_zero (input : CheckInput) (g : Nat) (hg : g < 512) :
    (Artifact.submission.initialState .check input).getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0 :=
  init_mem_below_root input (MARK_BUF + 8 * g) (by unfold MARK_BUF ROOT_B; omega)

theorem init_quart_zero (input : CheckInput) (j : Nat) (hj : j < 72) :
    (Artifact.submission.initialState .check input).getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0 := by
  unfold MachineState.getByte
  have hal : (alignToDword (BitVec.ofNat 64 (QUART_BUF + j))).toNat = QUART_BUF + j - (QUART_BUF + j) % 8 := by
    rw [CheckHard.alignToDword_ofNat_lt (QUART_BUF + j) (by unfold QUART_BUF; omega)]
    exact Nat.mod_eq_of_lt (by unfold QUART_BUF; omega)
  have hmem : (Artifact.submission.initialState .check input).getMem (alignToDword (BitVec.ofNat 64 (QUART_BUF + j))) = 0 := by
    have heq : alignToDword (BitVec.ofNat 64 (QUART_BUF + j)) =
        BitVec.ofNat 64 (QUART_BUF + j - (QUART_BUF + j) % 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [hal, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by unfold QUART_BUF; omega)).symm
    rw [heq]
    exact init_mem_below_root input _ (by unfold QUART_BUF ROOT_B; omega)
  rw [hmem]
  have h0 : ∀ n : Nat, BitVec.setWidth 8 ((0 : BitVec 64) >>> n) = 0 := fun n => by
    rw [show (0 : BitVec 64) >>> n = (0 : BitVec 64) by apply BitVec.eq_of_toNat_eq; simp]; rfl
  exact h0 _

/-! ### Section 2: `skipL2Post` preserves input regs and initializes `STATE_BUF` -/

private theorem exec_lui_pc (s : MachineState) (rd : Reg) (imm : BitVec 20) (n : Nat)
    (hpc : s.pc = wordPC n) : (execInstrBr s (.LUI rd imm)).pc = wordPC (n + 1) := by
  dsimp only [execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]

private theorem exec_sd_pc (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) (n : Nat)
    (hpc : s.pc = wordPC n) : (execInstrBr s (.SD rs1 rs2 imm)).pc = wordPC (n + 1) := by
  dsimp only [execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]

private theorem exec_addi_pc (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (n : Nat)
    (hpc : s.pc = wordPC n) : (execInstrBr s (.ADDI rd rs1 imm)).pc = wordPC (n + 1) := by
  dsimp only [execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]

private theorem exec_mul_pc (s : MachineState) (rd rs1 rs2 : Reg) (n : Nat)
    (hpc : s.pc = wordPC n) : (execInstrBr s (.MUL rd rs1 rs2)).pc = wordPC (n + 1) := by
  dsimp only [execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]

private theorem exec_add_pc (s : MachineState) (rd rs1 rs2 : Reg) (n : Nat)
    (hpc : s.pc = wordPC n) : (execInstrBr s (.ADD rd rs1 rs2)).pc = wordPC (n + 1) := by
  dsimp only [execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]

private theorem exec_lui_mem (s : MachineState) (rd : Reg) (imm : BitVec 20) :
    (execInstrBr s (.LUI rd imm)).mem = s.mem := by
  dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]

private theorem exec_addi_mem (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).mem = s.mem := by
  dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]

private theorem exec_mul_mem (s : MachineState) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.MUL rd rs1 rs2)).mem = s.mem := by
  dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]

private theorem exec_add_mem (s : MachineState) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.ADD rd rs1 rs2)).mem = s.mem := by
  dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]

private theorem exec_jal_x0_mem (s : MachineState) (imm : BitVec 21) :
    (execInstrBr s (.JAL .x0 imm)).mem = s.mem := by
  dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]

private theorem exec_lui_reg_ne (s : MachineState) (rd r : Reg) (imm : BitVec 20) (h : r ≠ rd) :
    (execInstrBr s (.LUI rd imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h]

private theorem exec_addi_reg_ne (s : MachineState) (rd rs1 r : Reg) (imm : BitVec 12) (h : r ≠ rd) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h]

private theorem exec_mul_reg_ne (s : MachineState) (rd rs1 rs2 r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.MUL rd rs1 rs2)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h]

private theorem exec_add_reg_ne (s : MachineState) (rd rs1 rs2 r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h]

private theorem exec_sd_reg (s : MachineState) (rs1 rs2 r : Reg) (imm : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setMem]

private theorem exec_jal_x0_reg (s : MachineState) (imm : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [getReg_setPC]; simp [MachineState.getReg, MachineState.setReg]

private theorem exec_sd_getMem_self (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) (a : BitVec 64)
    (ha : s.getReg rs1 + signExtend12 imm = a) :
    (execInstrBr s (.SD rs1 rs2 imm)).getMem a = s.getReg rs2 := by
  dsimp only [execInstrBr]; rw [getMem_setPC_eq, ha, getMem_setMem_self]

private theorem exec_sd_getMem_ne (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) (a b : BitVec 64)
    (ha : s.getReg rs1 + signExtend12 imm = b) (hne : a ≠ b) :
    (execInstrBr s (.SD rs1 rs2 imm)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]; rw [getMem_setPC_eq, ha, MachineState.getMem_setMem_ne hne]

theorem skipL2Post_props (s : MachineState) (count proofLen : Nat)
    (hpc : s.pc = wordPC 1297)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 ROOT_B)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 IND_B)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 VAL_B)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 PRF_B)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 count)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (_hcnt_le : count ≤ LENGTH) :
    let t := skipL2Post s
    t.pc = wordPC 1 ∧
    t.getReg .x6 = BitVec.ofNat 64 488 ∧
    t.getReg .x11 = BitVec.ofNat 64 ROOT_B ∧
    t.getReg .x13 = BitVec.ofNat 64 IND_B ∧
    t.getReg .x14 = BitVec.ofNat 64 VAL_B ∧
    t.getReg .x15 = BitVec.ofNat 64 PRF_B ∧
    t.getReg .x16 = BitVec.ofNat 64 count ∧
    t.getReg .x17 = BitVec.ofNat 64 proofLen ∧
    t.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 PRF_B ∧
    t.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 (PRF_B + 488 * count) ∧
    t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = 0 ∧
    (∀ a : BitVec 64,
      a ≠ BitVec.ofNat 64 (STATE_BUF + 0) →
      a ≠ BitVec.ofNat 64 (STATE_BUF + 8) →
      a ≠ BitVec.ofNat 64 (STATE_BUF + 16) →
      t.getMem a = s.getMem a) := by
  have hb0 := (state_buf_off_valid 0 (Or.inl rfl)).1
  have hb8 := (state_buf_off_valid 8 (Or.inr (Or.inl rfl))).1
  have hb16 := (state_buf_off_valid 16 (Or.inr (Or.inr (Or.inl rfl)))).1
  unfold skipL2Post
  dsimp only
  have hu0_30 : (execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))).getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x30 ≠ .x0)]
    exact CheckUnpack.lui_86_val_rec
  have hu0_15 : (execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))).getReg .x15 = BitVec.ofNat 64 PRF_B :=
    (exec_lui_reg_ne s .x30 .x15 _ (by decide)).trans hx15
  have hne08 : BitVec.ofNat 64 (STATE_BUF + 0) ≠ BitVec.ofNat 64 (STATE_BUF + 8) := by
    intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have hne016 : BitVec.ofNat 64 (STATE_BUF + 0) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by
    intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have hne816 : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by
    intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have hreg_keep : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x30 →
      (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr s
        (.LUI .x30 (BitVec.ofNat 20 86)))
        (.SD .x30 .x15 (BitVec.ofNat 12 0)))
        (.ADDI .x7 .x0 (BitVec.ofNat 12 488)))
        (.MUL .x7 .x7 .x16))
        (.ADD .x7 .x15 .x7))
        (.SD .x30 .x7 (BitVec.ofNat 12 8)))
        (.SD .x30 .x0 (BitVec.ofNat 12 16)))
        (.ADDI .x6 .x0 (BitVec.ofNat 12 488)))
        (.JAL .x0 (BitVec.ofNat 21 2091936))).getReg r = s.getReg r := fun r h6 h7 h30 => by
    rw [exec_jal_x0_reg, exec_addi_reg_ne _ _ _ _ _ h6, exec_sd_reg, exec_sd_reg,
        exec_add_reg_ne _ _ _ _ _ h7, exec_mul_reg_ne _ _ _ _ _ h7, exec_addi_reg_ne _ _ _ _ _ h7,
        exec_sd_reg, exec_lui_reg_ne _ _ _ _ h30]
  have h30_4 : (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr s
      (.LUI .x30 (BitVec.ofNat 20 86)))
      (.SD .x30 .x15 (BitVec.ofNat 12 0)))
      (.ADDI .x7 .x0 (BitVec.ofNat 12 488)))
      (.MUL .x7 .x7 .x16))
      (.ADD .x7 .x15 .x7)).getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    rw [exec_add_reg_ne _ _ _ _ _ (by decide), exec_mul_reg_ne _ _ _ _ _ (by decide),
        exec_addi_reg_ne _ _ _ _ _ (by decide), exec_sd_reg, hu0_30]
  have h30_5 : (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr s
      (.LUI .x30 (BitVec.ofNat 20 86)))
      (.SD .x30 .x15 (BitVec.ofNat 12 0)))
      (.ADDI .x7 .x0 (BitVec.ofNat 12 488)))
      (.MUL .x7 .x7 .x16))
      (.ADD .x7 .x15 .x7))
      (.SD .x30 .x7 (BitVec.ofNat 12 8))).getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    rw [exec_sd_reg, h30_4]
  refine ⟨?_, ?_,
    (hreg_keep .x11 (by decide) (by decide) (by decide)).trans hx11,
    (hreg_keep .x13 (by decide) (by decide) (by decide)).trans hx13,
    (hreg_keep .x14 (by decide) (by decide) (by decide)).trans hx14,
    (hreg_keep .x15 (by decide) (by decide) (by decide)).trans hx15,
    (hreg_keep .x16 (by decide) (by decide) (by decide)).trans hx16,
    (hreg_keep .x17 (by decide) (by decide) (by decide)).trans hx17,
    ?_, ?_, ?_, ?_⟩
  · have p0 := exec_lui_pc s .x30 (BitVec.ofNat 20 86) 1297 hpc
    have p1 := exec_sd_pc _ .x30 .x15 (BitVec.ofNat 12 0) 1298 p0
    have p2 := exec_addi_pc _ .x7 .x0 (BitVec.ofNat 12 488) 1299 p1
    have p3 := exec_mul_pc _ .x7 .x7 .x16 1300 p2
    have p4 := exec_add_pc _ .x7 .x15 .x7 1301 p3
    have p5 := exec_sd_pc _ .x30 .x7 (BitVec.ofNat 12 8) 1302 p4
    have p6 := exec_sd_pc _ .x30 .x0 (BitVec.ofNat 12 16) 1303 p5
    have p7 := exec_addi_pc _ .x6 .x0 (BitVec.ofNat 12 488) 1304 p6
    have hj : ∀ (st : MachineState), st.pc = wordPC 1305 →
        (execInstrBr st (.JAL .x0 (BitVec.ofNat 21 2091936))).pc = wordPC 1 := fun st hst => by
      dsimp only [execInstrBr]; rw [pc_setPC, hst]
      apply BitVec.eq_of_toNat_eq
      have hse : (signExtend21 (BitVec.ofNat 21 2091936)).toNat = 2 ^ 64 - 5216 := by
        unfold signExtend21
        rw [BitVec.toNat_signExtend]
        decide
      rw [BitVec.toNat_add, hse, show (wordPC 1305).toNat = 4096 + 4 * 1305 by decide,
          show (wordPC 1).toNat = 4096 + 4 * 1 by decide]
      omega
    exact hj _ p7
  · rw [exec_jal_x0_reg]
    dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), se12_ofNat_lt 488 (by omega)]; rfl
  · rw [show ∀ (st : MachineState) (imm : BitVec 21) (a : BitVec 64), (execInstrBr st (.JAL .x0 imm)).getMem a = st.getMem a from
          fun st imm a => by simp only [MachineState.getMem, exec_jal_x0_mem],
        show ∀ (st : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (a : BitVec 64), (execInstrBr st (.ADDI rd rs1 imm)).getMem a = st.getMem a from
          fun st rd rs1 imm a => by simp only [MachineState.getMem, exec_addi_mem],
        exec_sd_getMem_ne _ _ _ _ _ _ (by rw [h30_5, hb16]) hne016,
        exec_sd_getMem_ne _ _ _ _ _ _ (by rw [h30_4, hb8]) hne08,
        show ∀ (st : MachineState) (rd rs1 rs2 : Reg) (a : BitVec 64), (execInstrBr st (.ADD rd rs1 rs2)).getMem a = st.getMem a from
          fun st rd rs1 rs2 a => by simp only [MachineState.getMem, exec_add_mem],
        show ∀ (st : MachineState) (rd rs1 rs2 : Reg) (a : BitVec 64), (execInstrBr st (.MUL rd rs1 rs2)).getMem a = st.getMem a from
          fun st rd rs1 rs2 a => by simp only [MachineState.getMem, exec_mul_mem],
        show ∀ (st : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (a : BitVec 64), (execInstrBr st (.ADDI rd rs1 imm)).getMem a = st.getMem a from
          fun st rd rs1 imm a => by simp only [MachineState.getMem, exec_addi_mem],
        exec_sd_getMem_self _ _ _ _ _ (by rw [hu0_30, hb0]), hu0_15]
  · rw [show ∀ (st : MachineState) (imm : BitVec 21) (a : BitVec 64), (execInstrBr st (.JAL .x0 imm)).getMem a = st.getMem a from
          fun st imm a => by simp only [MachineState.getMem, exec_jal_x0_mem],
        show ∀ (st : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (a : BitVec 64), (execInstrBr st (.ADDI rd rs1 imm)).getMem a = st.getMem a from
          fun st rd rs1 imm a => by simp only [MachineState.getMem, exec_addi_mem],
        exec_sd_getMem_ne _ _ _ _ _ _ (by rw [h30_5, hb16]) hne816,
        exec_sd_getMem_self _ _ _ _ _ (by rw [h30_4, hb8])]
    have hmul_eq : ∀ (st : MachineState) (rd rs1 rs2 : Reg), rd ≠ .x0 →
        (execInstrBr st (.MUL rd rs1 rs2)).getReg rd = st.getReg rs1 * st.getReg rs2 := fun st rd rs1 rs2 h => by
      dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ h]
    have hadd_eq : ∀ (st : MachineState) (rd rs1 rs2 : Reg), rd ≠ .x0 →
        (execInstrBr st (.ADD rd rs1 rs2)).getReg rd = st.getReg rs1 + st.getReg rs2 := fun st rd rs1 rs2 h => by
      dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ h]
    have h15 : (execInstrBr (execInstrBr (execInstrBr (execInstrBr s
        (.LUI .x30 (BitVec.ofNat 20 86))) (.SD .x30 .x15 (BitVec.ofNat 12 0)))
        (.ADDI .x7 .x0 (BitVec.ofNat 12 488))) (.MUL .x7 .x7 .x16)).getReg .x15 = BitVec.ofNat 64 PRF_B := by
      rw [exec_mul_reg_ne _ _ _ _ _ (by decide), exec_addi_reg_ne _ _ _ _ _ (by decide), exec_sd_reg, hu0_15]
    have h16 : (execInstrBr (execInstrBr (execInstrBr s
        (.LUI .x30 (BitVec.ofNat 20 86))) (.SD .x30 .x15 (BitVec.ofNat 12 0)))
        (.ADDI .x7 .x0 (BitVec.ofNat 12 488))).getReg .x16 = BitVec.ofNat 64 count := by
      rw [exec_addi_reg_ne _ _ _ _ _ (by decide), exec_sd_reg, exec_lui_reg_ne _ _ _ _ (by decide), hx16]
    have h7_2 : (execInstrBr (execInstrBr (execInstrBr s
        (.LUI .x30 (BitVec.ofNat 20 86))) (.SD .x30 .x15 (BitVec.ofNat 12 0)))
        (.ADDI .x7 .x0 (BitVec.ofNat 12 488))).getReg .x7 = BitVec.ofNat 64 488 := by
      dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), se12_ofNat_lt 488 (by omega)]; rfl
    rw [hadd_eq _ .x7 .x15 .x7 (by decide), h15, hmul_eq _ .x7 .x7 .x16 (by decide), h7_2, h16,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  · rw [show ∀ (st : MachineState) (imm : BitVec 21) (a : BitVec 64), (execInstrBr st (.JAL .x0 imm)).getMem a = st.getMem a from
          fun st imm a => by simp only [MachineState.getMem, exec_jal_x0_mem],
        show ∀ (st : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (a : BitVec 64), (execInstrBr st (.ADDI rd rs1 imm)).getMem a = st.getMem a from
          fun st rd rs1 imm a => by simp only [MachineState.getMem, exec_addi_mem],
        exec_sd_getMem_self _ _ _ _ _ (by rw [h30_5, hb16])]; rfl
  · intro a h0 h8 h16
    rw [show ∀ (st : MachineState) (imm : BitVec 21) (a : BitVec 64), (execInstrBr st (.JAL .x0 imm)).getMem a = st.getMem a from
          fun st imm a => by simp only [MachineState.getMem, exec_jal_x0_mem],
        show ∀ (st : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (a : BitVec 64), (execInstrBr st (.ADDI rd rs1 imm)).getMem a = st.getMem a from
          fun st rd rs1 imm a => by simp only [MachineState.getMem, exec_addi_mem],
        exec_sd_getMem_ne _ _ _ _ _ _ (by rw [h30_5, hb16]) h16,
        exec_sd_getMem_ne _ _ _ _ _ _ (by rw [h30_4, hb8]) h8,
        show ∀ (st : MachineState) (rd rs1 rs2 : Reg) (a : BitVec 64), (execInstrBr st (.ADD rd rs1 rs2)).getMem a = st.getMem a from
          fun st rd rs1 rs2 a => by simp only [MachineState.getMem, exec_add_mem],
        show ∀ (st : MachineState) (rd rs1 rs2 : Reg) (a : BitVec 64), (execInstrBr st (.MUL rd rs1 rs2)).getMem a = st.getMem a from
          fun st rd rs1 rs2 a => by simp only [MachineState.getMem, exec_mul_mem],
        show ∀ (st : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (a : BitVec 64), (execInstrBr st (.ADDI rd rs1 imm)).getMem a = st.getMem a from
          fun st rd rs1 imm a => by simp only [MachineState.getMem, exec_addi_mem],
        exec_sd_getMem_ne _ _ _ _ _ _ (by rw [hu0_30, hb0]) h0,
        show ∀ (st : MachineState) (rd : Reg) (imm : BitVec 20) (a : BitVec 64), (execInstrBr st (.LUI rd imm)).getMem a = st.getMem a from
          fun st rd imm a => by simp only [MachineState.getMem, exec_lui_mem]]

end CommitGolfCandidate.W64C7.CheckTop
