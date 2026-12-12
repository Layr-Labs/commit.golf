import CommitGolf.Riscv

/- Local component checks for the two private images. -/
namespace GradedFusionTrial
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
deriving instance DecidableEq for CommitGolf.Riscv.Instruction

def wordPC (n : Nat) : Word := BitVec.ofNat 64 (4096 + 4*n)
def heap (n : Nat) : Word := BitVec.ofNat 64 (4294971424 + 32*n)

-- The first ten words follow the fused loop; the last three are the graded
-- parent's original T1 block. compare_trials.py checks these values in the image.
def handoffWords : Array Nat := #[
  0x00101537, 0x00c51513, 0x7ff50513, 0x7e150513, 0x00101637,
  0x80160613, 0x00c61613, 0x00004337, 0xfff30313, 0x4a17106f,
  0x00200937, 0x00990933, 0x8452b06f]

def jumpOffset (a b : Nat) : BitVec 21 := BitVec.ofInt 21 (4 * ((b : Int) - a))
def handoffOps : List Instr := [
  .LUI .x10 257, .SLLI .x10 .x10 12, .ADDI .x10 .x10 2047, .ADDI .x10 .x10 2017,
  .LUI .x12 257, .ADDI .x12 .x12 2049, .SLLI .x12 .x12 12,
  .LUI .x6 4, .ADDI .x6 .x6 4095, .JAL .x0 (jumpOffset 142056 258576),
  .LUI .x18 512, .ADD .x18 .x18 .x9, .JAL .x0 (jumpOffset 258578 40995)]

theorem handoffDecodes : ∀ i : Fin 13,
    decodeInstruction (BitVec.ofNat 32 handoffWords[i.val]!) = some (.base (handoffOps[i.val]?.getD .EBREAK)) ∧
    instructionCycles (.base (handoffOps[i.val]?.getD .EBREAK)) = 1 := by decide +kernel

theorem handoffRegisters (s : MachineState) (pc : s.pc = wordPC 142047)
    (td : s.getReg .x9 = 4294971424) :
    let t := handoffOps.foldl execInstrBr s
    t.pc = wordPC 40995 ∧ t.getReg .x10 = heap (2*262143) ∧ t.getReg .x12 = heap 262143 ∧
    t.getReg .x6 = 16383 ∧ t.getReg .x18 = heap 65536 ∧ t.mem = s.mem ∧
    t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
    t.getReg .x5 = s.getReg .x5 ∧ t.getReg .x11 = s.getReg .x11 ∧ t.getReg .x13 = s.getReg .x13 := by
  have h9 : s.regs .x9 = 4294971424 := td
  simp [handoffOps, jumpOffset, execInstrBr, MachineState.setReg, MachineState.setPC,
    MachineState.getReg, wordPC, heap, h9, pc]
  decide +kernel

-- Fold x20 = 2048 into the effective address of SB. The ADD writes only x28.
def markAdd (s : MachineState) := execInstrBr s (.ADD .x28 .x28 .x20)

theorem markAddress (s : MachineState) (base : s.getReg .x20 = 2048) :
    (markAdd s).getReg .x28 + signExtend12 2304#12 = s.getReg .x28 + signExtend12 256#12 := by
  change ((s.setReg .x28 (s.getReg .x28 + s.getReg .x20)).getReg .x28 + _) = _
  rw [MachineState.getReg_setReg_eq (by decide : Reg.x28 ≠ .x0), base]
  change (s.getReg .x28 + 2048#64) + 18446744073709549824#64 = s.getReg .x28 + 256#64
  bv_omega

theorem markAccess (s : MachineState) (base : s.getReg .x20 = 2048) :
    memoryArgumentsValid (markAdd s) (.SB .x28 .x30 2304#12) =
    memoryArgumentsValid s (.SB .x28 .x30 256#12) := by
  change accessValid ((markAdd s).getReg .x28 + _) 1 = accessValid (s.getReg .x28 + _) 1
  rw [markAddress s base]

theorem markMemory (s : MachineState) (base : s.getReg .x20 = 2048) :
    (execInstrBr (markAdd s) (.SB .x28 .x30 2304#12)).mem =
    (execInstrBr s (.SB .x28 .x30 256#12)).mem := by
  have value : (markAdd s).getReg .x30 = s.getReg .x30 := rfl
  simp only [execInstrBr, markAddress s base, value, MachineState.setPC, MachineState.setByte]
  rfl

def narrowSteps (n : Nat) := 6*n + 2*((n+2047)/2048)
def narrowCycles (n stop : Nat) := narrowSteps n - narrowSteps stop + 7*(n-stop)

-- Updated donor after shortening each of its 2048 setup blocks by nine cycles.
theorem measuredAccounting :
    (1257857043 - 9*2048) + 2*2048 + 10 + 3 + narrowCycles 262143 65537 + 16 + 3518261 +
      narrowCycles 255 1 + 17 + 11 = 1263920395 ∧
    52448 + 39 + 686*128 = 140295 ∧
    (1263920395 + 140295) * 66760 = 84388691664400 ∧
    (1270420997 + (52448-128)) * 66760 = 84816798642920 := by decide +kernel

theorem openingBudget (k : Nat) (bound : k ≤ 2^24) :
    62*k + k ≤ 100*k ∧ 7000000000 + 39 + 249*k < 17179934720 := by omega

end GradedFusionTrial
