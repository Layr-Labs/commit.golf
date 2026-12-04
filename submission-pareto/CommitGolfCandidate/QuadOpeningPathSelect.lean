import CommitGolfCandidate.QuadOpeningRecordData

/-! # Per-record stub path selection

Before each record (words 939..948) the opener loads `x14` with the 32-byte stub path for the
record's destination alignment, so the record's ten 32-byte fields `jalr x10,0(x14)` straight into
their copy path instead of dispatching on `x21 & 7` every time. `x17` holds the split path's
address (`4096+4*830`), set once in the setup. -/

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64

/-- Word 939: the record loop's head. -/
def selectPC : Word := BitVec.ofNat 64 (4096+4*939)

def splitPath : Nat := 4096+4*830

def selectAnd (s : MachineState) : MachineState := execInstrBr s (.ANDI .x14 .x21 7)
def selectFirst (s : MachineState) : MachineState := execInstrBr (selectAnd s) (.BEQ .x14 .x0 20)
def selectLess (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (selectFirst s) (.ADDI .x14 .x14 4092)) (.BEQ .x14 .x0 20)

/-- The state at the record body (word 19) for each of the three paths. -/
def selectDword (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (selectFirst s) (.ADDI .x14 .x17 100)) (.JAL .x0 2093444)
def selectWord (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (selectLess s) (.ADDI .x14 .x17 136)) (.JAL .x0 2093436)
def selectSplit (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (selectLess s) (.ADDI .x14 .x17 0)) (.JAL .x0 2093452)

def selectState (s : MachineState) : MachineState :=
  let t := (s.getReg .x21).toNat % 8
  if t = 0 then selectDword s else if t = 4 then selectWord s else selectSplit s

def selectCost (target : Nat) : Nat := if target % 8 = 0 then 4 else 6

@[local simp] private theorem sel_pc_setPC (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

@[local simp] private theorem sel_zero (state : MachineState) : state.getReg .x0 = 0#64 := rfl

structure SelectCode : Prop where
  d939 : Decodes 939 (.ANDI .x14 .x21 7)
  d940 : Decodes 940 (.BEQ .x14 .x0 20)
  d941 : Decodes 941 (.ADDI .x14 .x14 4092)
  d942 : Decodes 942 (.BEQ .x14 .x0 20)
  d943 : Decodes 943 (.ADDI .x14 .x17 0)
  d944 : Decodes 944 (.JAL .x0 2093452)
  d945 : Decodes 945 (.ADDI .x14 .x17 100)
  d946 : Decodes 946 (.JAL .x0 2093444)
  d947 : Decodes 947 (.ADDI .x14 .x17 136)
  d948 : Decodes 948 (.JAL .x0 2093436)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem select_code : SelectCode := by
  constructor <;> decide

structure Selected (s t : MachineState) (target : Nat) : Prop where
  run : RunsOpeningBlock s t (selectCost target)
  pc : t.pc = 0x104c
  path : t.getReg .x14 = BitVec.ofNat 64 (pathAddress target)
  regs : ∀ r, r ≠ .x14 → t.getReg r = s.getReg r
  mem : t.mem = s.mem

private theorem keep14 (s : MachineState) (i : Instr) (r : Reg) (h : r ≠ .x14)
    (shape : ∃ a b, i = .ANDI .x14 a b ∨ i = .ADDI .x14 a b) :
    (execInstrBr s i).getReg r = s.getReg r := by
  obtain ⟨a, b, rfl | rfl⟩ := shape <;>
    simp only [execInstrBr, MachineState.getReg_setPC] <;>
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)

private theorem branch_keep (s : MachineState) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ .x14 .x0 off)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split <;> rfl

private theorem jal_keep (s : MachineState) (off : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 off)).getReg r = s.getReg r := by
  by_cases z : r = .x0
  · subst z; rfl
  · simp only [execInstrBr, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm z)

private theorem mem_step (s : MachineState) (i : Instr)
    (shape : (∃ a b, i = .ANDI .x14 a b ∨ i = .ADDI .x14 a b) ∨ (∃ off, i = .BEQ .x14 .x0 off) ∨
      ∃ off, i = .JAL .x0 off) :
    (execInstrBr s i).mem = s.mem := by
  rcases shape with ⟨a, b, rfl | rfl⟩ | ⟨off, rfl⟩ | ⟨off, rfl⟩
  · simp [execInstrBr, MachineState.setPC, MachineState.setReg]
  · simp [execInstrBr, MachineState.setPC, MachineState.setReg]
  · simp only [execInstrBr]; split <;> rfl
  · simp [execInstrBr, MachineState.setPC, MachineState.setReg]

private theorem beq_pc (s : MachineState) (off : BitVec 13) :
    (execInstrBr s (.BEQ .x14 .x0 off)).pc =
      if s.getReg .x14 = 0#64 then s.pc + signExtend13 off else s.pc + 4 := by
  unfold execInstrBr
  by_cases h : s.getReg .x14 = 0#64 <;> simp [h, sel_zero]

private theorem jal_pc (s : MachineState) (off : BitVec 21) :
    (execInstrBr s (.JAL .x0 off)).pc = s.pc + signExtend21 off := rfl

private theorem addi_pc (s : MachineState) (a b : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI a b imm)).pc = s.pc + 4 := rfl

private theorem addi_reg (s : MachineState) (b : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI .x14 b imm)).getReg .x14 = s.getReg b + signExtend12 imm := by
  simp only [execInstrBr, MachineState.getReg_setPC]
  exact MachineState.getReg_setReg_eq (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem execute_select (s : MachineState) (target : Nat) (pc : s.pc = selectPC)
    (dest : s.getReg .x21 = BitVec.ofNat 64 target) (fit : target < 2^64)
    (base : s.getReg .x17 = BitVec.ofNat 64 splitPath) (even : target % 2 = 0) :
    Selected s (selectState s) target := by
  have code := select_code
  have low : (s.getReg .x21).toNat % 8 = target % 8 := by
    rw [dest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have bits := low_bits (s.getReg .x21) target fit dest
  have r1 := run_step s 939 _ (by norm_num) pc code.d939 rfl rfl
  have a14 : (selectAnd s).getReg .x14 = BitVec.ofNat 64 (target % 8) := by
    simp only [selectAnd, execInstrBr, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide)]
    exact bits
  have aPC : (selectAnd s).pc = BitVec.ofNat 64 (4096+4*940) := by
    show s.pc + 4 = _
    rw [pc, selectPC]; decide
  have r2 := run_step (selectAnd s) 940 _ (by norm_num) aPC code.d940 rfl rfl
  have keepA (r : Reg) (h : r ≠ .x14) : (selectAnd s).getReg r = s.getReg r :=
    keep14 s _ r h ⟨_, _, Or.inl rfl⟩
  have memA : (selectAnd s).mem = s.mem := mem_step s _ (Or.inl ⟨_, _, Or.inl rfl⟩)
  have firstPC : (selectFirst s).pc =
      if target % 8 = 0 then BitVec.ofNat 64 (4096+4*945) else BitVec.ofNat 64 (4096+4*941) := by
    have cls : target % 8 = 0 ∨ target % 8 = 2 ∨ target % 8 = 4 ∨ target % 8 = 6 := by omega
    rw [selectFirst, beq_pc, a14, aPC]
    rcases cls with h | h | h | h <;> rw [h] <;> decide
  have keepF (r : Reg) (h : r ≠ .x14) : (selectFirst s).getReg r = s.getReg r := by
    rw [selectFirst, branch_keep, keepA r h]
  have memF : (selectFirst s).mem = s.mem := by
    rw [selectFirst, mem_step _ _ (Or.inr (Or.inl ⟨_, rfl⟩)), memA]
  have f14 : (selectFirst s).getReg .x14 = BitVec.ofNat 64 (target % 8) := by
    rw [selectFirst, branch_keep, a14]
  unfold selectState
  simp only [low]
  by_cases h0 : target % 8 = 0
  · rw [if_pos h0]
    have fPC : (selectFirst s).pc = BitVec.ofNat 64 (4096+4*945) := by rw [firstPC, if_pos h0]
    have r3 := run_step (selectFirst s) 945 _ (by norm_num) fPC code.d945 rfl rfl
    have pPC : (execInstrBr (selectFirst s) (.ADDI .x14 .x17 100)).pc = BitVec.ofNat 64 (4096+4*946) := by
      rw [addi_pc, fPC]; decide
    have r4 := run_step _ 946 _ (by norm_num) pPC code.d946 rfl rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have total := ((r1.next r2).next r3).next r4
      simpa [selectCost, h0, selectDword, selectFirst] using total
    · rw [selectDword, jal_pc, pPC]; decide
    · simp only [selectDword, jal_keep]
      rw [addi_reg, keepF _ (by decide), base]
      simp only [pathAddress, h0, ite_true, splitPath]; decide
    · intro r h
      simp only [selectDword, jal_keep]
      rw [keep14 _ _ r h ⟨_, _, Or.inr rfl⟩, keepF r h]
    · simp only [selectDword]
      rw [mem_step _ _ (Or.inr (Or.inr ⟨_, rfl⟩)), mem_step _ _ (Or.inl ⟨_, _, Or.inr rfl⟩), memF]
  · rw [if_neg h0]
    have fPC : (selectFirst s).pc = BitVec.ofNat 64 (4096+4*941) := by rw [firstPC, if_neg h0]
    have r3 := run_step (selectFirst s) 941 _ (by norm_num) fPC code.d941 rfl rfl
    have mPC : (execInstrBr (selectFirst s) (.ADDI .x14 .x14 4092)).pc = BitVec.ofNat 64 (4096+4*942) := by
      rw [addi_pc, fPC]; decide
    have r4 := run_step _ 942 _ (by norm_num) mPC code.d942 rfl rfl
    have lessPC : (selectLess s).pc =
        if target % 8 = 4 then BitVec.ofNat 64 (4096+4*947) else BitVec.ofNat 64 (4096+4*943) := by
      have cls : target % 8 = 2 ∨ target % 8 = 4 ∨ target % 8 = 6 := by omega
      rw [selectLess, beq_pc, addi_reg, mPC, f14]
      rcases cls with h | h | h <;> rw [h] <;> decide
    have keepL (r : Reg) (h : r ≠ .x14) : (selectLess s).getReg r = s.getReg r := by
      simp only [selectLess, branch_keep]
      rw [keep14 _ _ r h ⟨_, _, Or.inr rfl⟩, keepF r h]
    have memL : (selectLess s).mem = s.mem := by
      simp only [selectLess]
      rw [mem_step _ _ (Or.inr (Or.inl ⟨_, rfl⟩)), mem_step _ _ (Or.inl ⟨_, _, Or.inr rfl⟩), memF]
    by_cases h4 : target % 8 = 4
    · rw [if_pos h4]
      have lPC : (selectLess s).pc = BitVec.ofNat 64 (4096+4*947) := by rw [lessPC, if_pos h4]
      have r5 := run_step _ 947 _ (by norm_num) lPC code.d947 rfl rfl
      have pPC : (execInstrBr (selectLess s) (.ADDI .x14 .x17 136)).pc = BitVec.ofNat 64 (4096+4*948) := by
        rw [addi_pc, lPC]; decide
      have r6 := run_step _ 948 _ (by norm_num) pPC code.d948 rfl rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have total := ((((r1.next r2).next r3).next r4).next r5).next r6
        simpa [selectCost, h0, selectWord, selectLess, selectFirst] using total
      · rw [selectWord, jal_pc, pPC]; decide
      · simp only [selectWord, jal_keep]
        rw [addi_reg, keepL _ (by decide), base]
        simp only [pathAddress, h0, h4, ite_true, ite_false, splitPath]; decide
      · intro r h
        simp only [selectWord, jal_keep]
        rw [keep14 _ _ r h ⟨_, _, Or.inr rfl⟩, keepL r h]
      · simp only [selectWord]
        rw [mem_step _ _ (Or.inr (Or.inr ⟨_, rfl⟩)), mem_step _ _ (Or.inl ⟨_, _, Or.inr rfl⟩), memL]
    · rw [if_neg h4]
      have lPC : (selectLess s).pc = BitVec.ofNat 64 (4096+4*943) := by rw [lessPC, if_neg h4]
      have r5 := run_step _ 943 _ (by norm_num) lPC code.d943 rfl rfl
      have pPC : (execInstrBr (selectLess s) (.ADDI .x14 .x17 0)).pc = BitVec.ofNat 64 (4096+4*944) := by
        rw [addi_pc, lPC]; decide
      have r6 := run_step _ 944 _ (by norm_num) pPC code.d944 rfl rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have total := ((((r1.next r2).next r3).next r4).next r5).next r6
        simpa [selectCost, h0, selectSplit, selectLess, selectFirst] using total
      · rw [selectSplit, jal_pc, pPC]; decide
      · simp only [selectSplit, jal_keep]
        rw [addi_reg, keepL _ (by decide), base]
        simp only [pathAddress, h0, h4, ite_false, splitPath]; decide
      · intro r h
        simp only [selectSplit, jal_keep]
        rw [keep14 _ _ r h ⟨_, _, Or.inr rfl⟩, keepL r h]
      · simp only [selectSplit]
        rw [mem_step _ _ (Or.inr (Or.inr ⟨_, rfl⟩)), mem_step _ _ (Or.inl ⟨_, _, Or.inr rfl⟩), memL]

end TwoPermutationPrototype.QuadOpening
