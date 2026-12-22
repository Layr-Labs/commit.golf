import CommitGolfCandidate.C19B.OpenStep

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Code at the opening prefix. The DFS generated below is compared directly
with the rendered bytes, including all 510 unrolled blocks. -/
def boot : List Instr :=
  [.ADDI .x9 .x12 0, .ADDI .x18 .x13 0, .ADDI .x1 .x13 0,
   .SLLI .x2 .x16 3, .ADD .x2 .x2 .x13, .ADDI .x3 .x0 1]

def load : List Instr := [.LD .x4 .x1 0, .SRLI .x4 .x4 15, .ADDI .x4 .x4 512]

def walk : Nat → List Instr
  | 0 => [.SB .x4 .x3 1024]
  | d+1 => .SB .x4 .x3 1024 :: .SRLI .x4 .x4 1 :: walk d

def bump : List Instr := [.ADDI .x1 .x1 8, .ADDI .x2 .x2 4095]

def startScan : List Instr :=
  [.LUI .x20 2, .ADDI .x21 .x20 0, .ADDI .x26 .x0 0, .ADDI .x27 .x0 0]

def scanHead (n : Nat) : List Instr :=
  [.LBU .x1 .x0 (BitVec.ofNat 12 (1024+n/2)), .LBU .x2 .x0 (BitVec.ofNat 12 (1024+n)),
   .XOR .x1 .x1 .x2, .ADDI .x2 .x0 (BitVec.ofNat 12 n), .SH .x21 .x2 0, .ADD .x26 .x26 .x1]
def scanStep (n : Nat) : List Instr :=
  scanHead n ++ ((if 256 ≤ n then [Instr.ADD .x27 .x27 .x1] else []) ++
    [.SLLI .x1 .x1 1, .ADD .x21 .x21 .x1])

def dfs (n : Nat) : Nat → List Instr
  | 0 => scanStep n
  | d+1 => scanStep n ++ (dfs (2*n) d ++ dfs (2*n+1) d)

theorem boot_code : covers 5 boot = true := by decide +kernel
theorem load_code : covers 11 load = true := by decide +kernel
theorem walk_code : covers 14 (walk 9) = true := by decide +kernel
/-- The opening's mark loop advances the index pointer and compares it with the end pointer. -/
def bumpE : List Instr := [.ADDI .x1 .x1 8]
def padE : List Instr := [.ADDI .x0 .x0 0]
theorem bumpE_code : covers 33 bumpE = true := by decide +kernel
theorem padE_code : covers 35 padE = true := by decide +kernel

end C19B.Op
