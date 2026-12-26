import CommitGolfCandidate.ReconstructedCommitExact

namespace CommitGolfCandidate.Reconstruction.CommitTile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 CommitControl CommitBlocks CommitSetup CommitExact OracleComp

set_option maxRecDepth 16384
set_option maxHeartbeats 800000
attribute [local irreducible] ArtifactEncoding.decode execute

/-- Setup starts immediately after RANDOM (word 8419) and ends with `lui x20,2` (word 8428):
`x9 = 4032` (entry base `E0-64`), `x21 = 2^19` (tile stride), `x22 = 4096` (bump), `x20 = 8192` tiles. -/
def ops : List Instr := [
  .ADDI .x5 .x0 0, .ADDI .x17 .x0 4095,
  .LUI .x19 0x48000, .ADDIW .x19 .x19 1736, .SLLI .x19 .x19 2, .LUI .x9 1, .ADDIW .x9 .x9 4032,
  .LUI .x21 0x80, .LUI .x22 1, .LUI .x20 2]

def before (s : MachineState) (n : Nat) := (ops.take n).foldl execInstrBr s

private def opcode (n : Nat) := ops[n]?.getD .EBREAK

private theorem decoded (i : Fin 10) :
    decodeInstruction (Artifact.commitCode.get 32 ⟨8419+i.val, by have := i.isLt; omega⟩) =
      some (.base (opcode i.val)) := by fin_cases i <;> rfl

private theorem pc_op (s : MachineState) (i : Fin 10) :
    (execInstrBr s (opcode i.val)).pc = s.pc + 4 := by fin_cases i <;> rfl

private theorem succ (s : MachineState) (i : Fin 10) :
    before s (i.val+1) = execInstrBr (before s i.val) (opcode i.val) := by fin_cases i <;> rfl

private theorem valid (s : MachineState) (i : Fin 10) :
    ordinaryStep (before s i.val) (.base (opcode i.val)) = some (before s (i.val+1)) := by
  rw [succ s i]
  fin_cases i <;> rfl

/-- Model: 9f1819fe `pc_before` (this file), words 8419+n. -/
theorem pc_before (s : MachineState) (pc : s.pc = addr 8419) (n : Nat) (le : n ≤ 10) :
    (before s n).pc = addr (8419+n) := by
  induction n with
  | zero => exact pc
  | succ n ih =>
    let i : Fin 10 := ⟨n,by omega⟩
    rw [succ s i,pc_op _ i,ih (by omega)]
    exact (addr_next (8419+n)).symm

/-- The tag counters `x23` (A = i&255) and `x24` (i>>8) start at zero: the ABI zeroes them and the
seed does not write them. -/
theorem registers (s : MachineState) (base : s.getReg .x8 = 5637150448)
    (zeroA : s.getReg .x23 = 0) (zeroB : s.getReg .x24 = 0) :
    let t := before s 10
    t.getReg .x5 = 0 ∧ t.getReg .x8 = 5637150448 ∧ t.getReg .x9 = 4032 ∧ t.getReg .x17 = -1 ∧
    t.getReg .x19 = 4831845152 ∧ t.getReg .x20 = 8192 ∧ t.getReg .x21 = 524288 ∧
    t.getReg .x22 = 4096 ∧ t.getReg .x23 = 0 ∧ t.getReg .x24 = 0 := by
  have reg : s.regs .x8 = 5637150448 := base
  have regA : s.regs .x23 = 0 := zeroA
  have regB : s.regs .x24 = 0 := zeroB
  simp [before,ops,execInstrBr,MachineState.setPC,MachineState.setReg,MachineState.getReg,signExtend12,reg,
    regA,regB]

theorem memory (s : MachineState) : (before s 10).mem = s.mem := by
  simp [before,ops,execInstrBr,MachineState.setPC,MachineState.setReg]

/-- Model: 9f1819fe `setup` (this file): 10 plain steps at words 8419..8428 (`fetch_at`). -/
theorem setup (o : Oracle) (s : MachineState) (pc : s.pc = addr 8419) :
    Segment o im 10 s (before s 10) := by
  have traceTo (n : Nat) (le : n ≤ 10) : Segment o im n s (before s n) := by
    induction n with
    | zero => exact CommitExact.empty o im s
    | succ n ih =>
      let i : Fin 10 := ⟨n,by omega⟩
      have f := fetch_at ⟨8419+n,by omega⟩ _ (decoded i) (before s n) (pc_before s pc n (by omega))
      exact CommitExact.compose (ih (by omega)) (plain o im _ _ _ f (valid s i))
  exact traceTo 10 (by decide)

end CommitGolfCandidate.Reconstruction.CommitTile
