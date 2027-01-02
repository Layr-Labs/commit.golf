import CommitGolfCandidate.C20P.MarkSegB

/-! # C20-P. Decoded check-image facts used by the pre-record proof (all `decide +kernel`). -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def tailA : List Instr :=
  [.ADDI .x1 .x0 392, .MUL .x1 .x16 .x1, .ADDI .x2 .x0 24, .MUL .x2 .x26 .x2, .ADD .x1 .x1 .x2,
   .SLLI .x2 .x6 3, .ADD .x1 .x1 .x2, .ADD .x22 .x15 .x1]
def tailB : List Instr :=
  [.SUB .x3 .x26 .x6, .ADDI .x2 .x0 46, .MUL .x3 .x3 .x2, .ADDI .x2 .x0 572, .MUL .x2 .x16 .x2,
   .ADD .x2 .x2 .x3, .ADDI .x3 .x0 8, .MUL .x3 .x27 .x3, .SUB .x2 .x2 .x3, .ADDI .x2 .x2 7,
   .SRLI .x2 .x2 3, .ADD .x25 .x1 .x2]
def tailC : List Instr := [.ADDI .x23 .x0 0, .ADDI .x24 .x0 0, .ADDI .x5 .x0 0]

theorem i15301 : instr 15301 = some (.JAL .x0 2053432) := by decide +kernel
theorem cA : covers 4371 tailA = true := by decide +kernel
theorem cB : covers 4379 tailB = true := by decide +kernel
theorem cC : covers 4393 tailC = true := by decide +kernel
theorem i4391 : instr 4391 = some (.BEQ .x25 .x17 8) := by decide +kernel
theorem i4392 : instr 4392 = some (.JAL .x0 10816) := by decide +kernel
theorem i15 : instr 15 = some (.SB .x4 .x3 (BitVec.ofNat 12 1536)) := by decide +kernel
theorem i17 : instr 17 = some (.SB .x4 .x3 (BitVec.ofNat 12 1280)) := by decide +kernel
theorem i19 : instr 19 = some (.SB .x4 .x3 (BitVec.ofNat 12 1152)) := by decide +kernel
theorem i23 : instr 23 = some (.SB .x4 .x3 (BitVec.ofNat 12 1056)) := by decide +kernel
theorem i27 : instr 27 = some (.SB .x4 .x3 (BitVec.ofNat 12 1040)) := by decide +kernel
theorem i28 : instr 28 = some (.SB .x0 .x3 (BitVec.ofNat 12 1025)) := by decide +kernel
theorem c13 : covers 13 [.LD .x4 .x1 0, .SRLI .x4 .x4 15] = true := by decide +kernel
theorem c16 : covers 16 [.SRLI .x4 .x4 (BitVec.ofNat 6 1)] = true := by decide +kernel
theorem c18 : covers 18 [.SRLI .x4 .x4 (BitVec.ofNat 6 1)] = true := by decide +kernel
theorem c20 : covers 20 [.ADDI .x6 .x0 (BitVec.ofNat 12 43), .MUL .x4 .x4 .x6, .SRLI .x4 .x4 8] = true := by
  decide +kernel
theorem c24 : covers 24 [.ADDI .x6 .x0 (BitVec.ofNat 12 52), .MUL .x4 .x4 .x6, .SRLI .x4 .x4 8] = true := by
  decide +kernel
theorem c29 : covers 29 [.ADDI .x1 .x1 8, .ADDI .x2 .x2 4095] = true := by decide +kernel
theorem i31 : instr 31 = some (.BNE .x2 .x0 8120) := by decide +kernel
theorem c32 : covers 32 [.LUI .x20 2, .ADDI .x21 .x20 0, .ADDI .x26 .x0 0, .ADDI .x27 .x0 0,
  .ADDI .x6 .x0 0] = true := by decide +kernel
theorem i37 : instr 37 = some (.JAL .x0 28340) := by decide +kernel
theorem c7 : covers 7 [.ADDI .x8 .x11 0, .LUI .x9 4, .ADDI .x18 .x13 0, .ADDI .x1 .x13 0,
  .ADDI .x2 .x16 0, .ADDI .x3 .x0 1] = true := by decide +kernel
theorem i0 : instr 0 = some (.BNE .x16 .x0 28) := by decide +kernel

end C20P
