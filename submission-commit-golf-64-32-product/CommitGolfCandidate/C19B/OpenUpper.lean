import CommitGolfCandidate.C19B.OpenPiece

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Address arithmetic for siblings loaded from the retained part of the tree. -/
def tagPath : List Instr := [
  .LUI .x26 4096, .ADD .x26 .x26 .x19]
def highAt (i : BitVec 6) : List Instr :=
  [.SRLI .x1 .x26 i,.XORI .x1 .x1 1,.SLLI .x1 .x1 5,.ADD .x27 .x9 .x1]

end C19B.Op
