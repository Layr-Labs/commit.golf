import CommitGolfCandidate.H21Rows
import CommitGolfCandidate.H21Mem

/-! # H21: one-instruction atoms for any image and coin mode

Each atom runs the instruction at word `w` and describes the next state by its pc, its registers and its bytes. -/
namespace CommitGolfCandidate.H21
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.Layout2 (pc byte addr pc_next)
open CommitGolfCandidate.Layout2Helpers (access_ok)

set_option maxHeartbeats 800000

theorem getReg_setReg' (s : MachineState) (rd r : Reg) (v : Word) :
    (s.setReg rd v).getReg r = if r = rd ∧ rd ≠ .x0 then v else s.getReg r := by
  by_cases h : r = rd
  · subst h
    by_cases z : r = .x0
    · subst z; simp [MachineState.setReg, MachineState.getReg]
    · rw [MachineState.getReg_setReg_eq z]; simp [z]
  · rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]; simp [h]

theorem byte_setPC (s : MachineState) (p : Word) (q : Nat) : byte (s.setPC p) q = byte s q := rfl
theorem byte_setReg (s : MachineState) (rd : Reg) (v : Word) (q : Nat) : byte (s.setReg rd v) q = byte s q := by
  unfold byte MachineState.getByte MachineState.getMem
  cases rd <;> rfl

theorem run_one (I : Image) (s : MachineState) (w : Nat) (op : Instr) (bound : w < 2^40) (here : s.pc = pc w)
    (code : (I.code[w]?).bind decodeInstruction = some (.base op)) (valid : memoryArgumentsValid s op = true)
    (normal : ordinaryStep s (.base op) = if memoryArgumentsValid s op then some (execInstrBr s op) else none) :
    ∀ b, RunsB I b s (execInstrBr s op) 1 (instructionCycles (.base op)) := by
  intro b fuel
  have f := wide_image_fetch I s w op bound here code
  rw [valid, if_pos rfl] at normal
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ f normal]

/-- A register write `rd := v` (no memory access). -/
theorem atom_reg (I : Image) (s : MachineState) (w : Nat) (op : Instr) (rd : Reg) (v : Word)
    (bound : w < 2^40) (here : s.pc = pc w) (code : (I.code[w]?).bind decodeInstruction = some (.base op))
    (valid : memoryArgumentsValid s op = true)
    (normal : ordinaryStep s (.base op) = if memoryArgumentsValid s op then some (execInstrBr s op) else none)
    (exec : execInstrBr s op = (s.setReg rd v).setPC (s.pc+4)) :
    ∃ t, (∀ b, RunsB I b s t 1 (instructionCycles (.base op))) ∧ t.pc = pc (w+1) ∧ t.mem = s.mem ∧
      ∀ r, t.getReg r = if r = rd ∧ rd ≠ .x0 then v else s.getReg r := by
  refine ⟨_, run_one I s w op bound here code valid normal, ?_, ?_, ?_⟩
  · rw [exec]; show s.pc+4 = _; rw [here, pc_next]
  · rw [exec]; cases rd <;> rfl
  · intro r; rw [exec, MachineState.getReg_setPC, getReg_setReg']

/-- A byte store of the low byte of `rs2` at natural address `A`. -/
theorem atom_sb (I : Image) (s : MachineState) (w : Nat) (rs1 rs2 : Reg) (imm : BitVec 12) (A : Nat)
    (bound : w < 2^40) (here : s.pc = pc w)
    (code : (I.code[w]?).bind decodeInstruction = some (.base (.SB rs1 rs2 imm)))
    (at_ : s.getReg rs1 + signExtend12 imm = addr A) (fit : A+1 ≤ MEMORY_BYTES) :
    ∃ t, (∀ b, RunsB I b s t 1 1) ∧ t.pc = pc (w+1) ∧
      (∀ q, q < 2^64 → byte t q = if q = A then (s.getReg rs2).truncate 8 else byte s q) ∧
      ∀ r, t.getReg r = s.getReg r := by
  have valid : memoryArgumentsValid s (.SB rs1 rs2 imm) = true := by
    simp only [memoryArgumentsValid, memAccess, at_]; exact access_ok A 1 (by omega) fit
  refine ⟨_, run_one I s w _ bound here code valid rfl, ?_, ?_, ?_⟩
  · show s.pc+4 = _; rw [here, pc_next]
  · intro q hq
    show byte ((s.setByte (s.getReg rs1 + signExtend12 imm) ((s.getReg rs2).truncate 8)).setPC (s.pc+4)) q = _
    rw [byte_setPC, at_, byte_setByte _ _ _ _ (by unfold MEMORY_BYTES at fit; omega) hq]
  · intro r; rfl

/-- A zero halfword store at natural address `A` (even). -/
theorem atom_sh0 (I : Image) (s : MachineState) (w : Nat) (rs1 : Reg) (imm : BitVec 12) (A : Nat)
    (bound : w < 2^40) (here : s.pc = pc w)
    (code : (I.code[w]?).bind decodeInstruction = some (.base (.SH rs1 .x0 imm)))
    (at_ : s.getReg rs1 + signExtend12 imm = addr A) (even : A % 2 = 0) (fit : A+2 ≤ MEMORY_BYTES) :
    ∃ t, (∀ b, RunsB I b s t 1 1) ∧ t.pc = pc (w+1) ∧
      (∀ q, q < 2^64 → byte t q = if q = A ∨ q = A+1 then 0 else byte s q) ∧
      ∀ r, t.getReg r = s.getReg r := by
  have valid : memoryArgumentsValid s (.SH rs1 .x0 imm) = true := by
    simp only [memoryArgumentsValid, memAccess, at_]; exact access_ok A 2 even fit
  refine ⟨_, run_one I s w _ bound here code valid rfl, ?_, ?_, ?_⟩
  · show s.pc+4 = _; rw [here, pc_next]
  · intro q hq
    show byte ((s.setHalfword (s.getReg rs1 + signExtend12 imm) ((s.getReg .x0).truncate 16)).setPC (s.pc+4)) q = _
    rw [byte_setPC, at_, show (s.getReg .x0).truncate 16 = 0 from rfl,
      byte_setHalfword_zero _ _ _ even (by unfold MEMORY_BYTES at fit; omega) hq]
  · intro r; rfl

/-- A byte load from natural address `A`. -/
theorem atom_lbu (I : Image) (s : MachineState) (w : Nat) (rd rs1 : Reg) (imm : BitVec 12) (A : Nat)
    (bound : w < 2^40) (here : s.pc = pc w)
    (code : (I.code[w]?).bind decodeInstruction = some (.base (.LBU rd rs1 imm)))
    (at_ : s.getReg rs1 + signExtend12 imm = addr A) (fit : A+1 ≤ MEMORY_BYTES) :
    ∃ t, (∀ b, RunsB I b s t 1 1) ∧ t.pc = pc (w+1) ∧ t.mem = s.mem ∧
      ∀ r, t.getReg r = if r = rd ∧ rd ≠ .x0 then (byte s A).zeroExtend 64 else s.getReg r := by
  have valid : memoryArgumentsValid s (.LBU rd rs1 imm) = true := by
    simp only [memoryArgumentsValid, memAccess, at_]; exact access_ok A 1 (by omega) fit
  exact atom_reg I s w _ rd _ bound here code valid rfl (by simp only [execInstrBr, at_]; rfl)

/-- A conditional branch: to word `d` when `c`, else to `w+1`. -/
theorem atom_branch (I : Image) (s : MachineState) (w d : Nat) (op : Instr) (c : Bool)
    (bound : w < 2^40) (here : s.pc = pc w) (code : (I.code[w]?).bind decodeInstruction = some (.base op))
    (valid : memoryArgumentsValid s op = true)
    (normal : ordinaryStep s (.base op) = if memoryArgumentsValid s op then some (execInstrBr s op) else none)
    (exec : execInstrBr s op = s.setPC (if c then pc d else pc (w+1))) (price : instructionCycles (.base op) = 1) :
    ∃ t, (∀ b, RunsB I b s t 1 1) ∧ t.pc = (if c then pc d else pc (w+1)) ∧ t.mem = s.mem ∧
      ∀ r, t.getReg r = s.getReg r := by
  refine ⟨_, price ▸ run_one I s w op bound here code valid normal, ?_, ?_, ?_⟩
  · rw [exec]; rfl
  · rw [exec]; rfl
  · intro r; rw [exec]; rfl

theorem pc_off13 (w d : Nat) (off : BitVec 13) (delta : pc w + signExtend13 off = pc d) (s : MachineState)
    (here : s.pc = pc w) : s.pc + signExtend13 off = pc d := by rw [here, delta]

/-- `BEQ rs1 rs2 off` to word `d`. -/
theorem atom_beq (I : Image) (s : MachineState) (w d : Nat) (rs1 rs2 : Reg) (off : BitVec 13)
    (bound : w < 2^40) (here : s.pc = pc w)
    (code : (I.code[w]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 off)))
    (delta : pc w + signExtend13 off = pc d) :
    ∃ t, (∀ b, RunsB I b s t 1 1) ∧ t.pc = (if s.getReg rs1 = s.getReg rs2 then pc d else pc (w+1)) ∧
      t.mem = s.mem ∧ ∀ r, t.getReg r = s.getReg r := by
  have := atom_branch I s w d _ (decide (s.getReg rs1 = s.getReg rs2)) bound here code rfl rfl (by
    simp only [execInstrBr, here, pc_next, delta]
    by_cases e : s.getReg rs1 = s.getReg rs2 <;> simp [e]) rfl
  simpa using this

/-- `BNE rs1 rs2 off` to word `d`. -/
theorem atom_bne (I : Image) (s : MachineState) (w d : Nat) (rs1 rs2 : Reg) (off : BitVec 13)
    (bound : w < 2^40) (here : s.pc = pc w)
    (code : (I.code[w]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 off)))
    (delta : pc w + signExtend13 off = pc d) :
    ∃ t, (∀ b, RunsB I b s t 1 1) ∧ t.pc = (if s.getReg rs1 = s.getReg rs2 then pc (w+1) else pc d) ∧
      t.mem = s.mem ∧ ∀ r, t.getReg r = s.getReg r := by
  have := atom_branch I s w d _ (decide (s.getReg rs1 ≠ s.getReg rs2)) bound here code rfl rfl (by
    simp only [execInstrBr, here, pc_next, delta]
    by_cases e : s.getReg rs1 = s.getReg rs2 <;> simp [e]) rfl
  by_cases e : s.getReg rs1 = s.getReg rs2 <;> simpa [e] using this

/-- `BLTU rs1 rs2 off` to word `d`. -/
theorem atom_bltu (I : Image) (s : MachineState) (w d : Nat) (rs1 rs2 : Reg) (off : BitVec 13)
    (bound : w < 2^40) (here : s.pc = pc w)
    (code : (I.code[w]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 off)))
    (delta : pc w + signExtend13 off = pc d) :
    ∃ t, (∀ b, RunsB I b s t 1 1) ∧ t.pc = (if (s.getReg rs1).toNat < (s.getReg rs2).toNat then pc d else pc (w+1)) ∧
      t.mem = s.mem ∧ ∀ r, t.getReg r = s.getReg r := by
  have := atom_branch I s w d _ (decide ((s.getReg rs1).toNat < (s.getReg rs2).toNat)) bound here code rfl rfl (by
    simp only [execInstrBr, here, pc_next, delta, BitVec.ult]
    by_cases e : (s.getReg rs1).toNat < (s.getReg rs2).toNat <;> simp [e]) rfl
  simpa using this

/-- `BGEU rs1 rs2 off` to word `d`. -/
theorem atom_bgeu (I : Image) (s : MachineState) (w d : Nat) (rs1 rs2 : Reg) (off : BitVec 13)
    (bound : w < 2^40) (here : s.pc = pc w)
    (code : (I.code[w]?).bind decodeInstruction = some (.base (.BGEU rs1 rs2 off)))
    (delta : pc w + signExtend13 off = pc d) :
    ∃ t, (∀ b, RunsB I b s t 1 1) ∧ t.pc = (if (s.getReg rs1).toNat < (s.getReg rs2).toNat then pc (w+1) else pc d) ∧
      t.mem = s.mem ∧ ∀ r, t.getReg r = s.getReg r := by
  have := atom_branch I s w d _ (decide ¬((s.getReg rs1).toNat < (s.getReg rs2).toNat)) bound here code rfl rfl (by
    simp only [execInstrBr, here, pc_next, delta, BitVec.ult]
    by_cases e : (s.getReg rs1).toNat < (s.getReg rs2).toNat <;> simp [e]) rfl
  by_cases e : (s.getReg rs1).toNat < (s.getReg rs2).toNat <;> simpa [e] using this

/-- `JAL x0 off` to word `d`. -/
theorem atom_jump (I : Image) (s : MachineState) (w d : Nat) (off : BitVec 21)
    (bound : w < 2^40) (here : s.pc = pc w)
    (code : (I.code[w]?).bind decodeInstruction = some (.base (.JAL .x0 off)))
    (delta : pc w + signExtend21 off = pc d) :
    ∃ t, (∀ b, RunsB I b s t 1 1) ∧ t.pc = pc d ∧ t.mem = s.mem ∧ ∀ r, t.getReg r = s.getReg r := by
  refine ⟨_, run_one I s w _ bound here code rfl rfl, ?_, rfl, ?_⟩
  · show s.pc + signExtend21 off = _; rw [here, delta]
  · intro r; rfl

end CommitGolfCandidate.H21
