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

/-- The opening's own mark loop: the group register holds `idx >>> 15` without the `+512`
bias, which is folded into the store offsets `1024 + (512 >>> j)`. The root flag is the same
for every index and is stored once before the loop. -/
def loadF : List Instr := [.LD .x4 .x1 0, .SRLI .x4 .x4 15]

def walkF : Nat → Nat → List Instr
  | 0, b => [.SB .x4 .x3 (BitVec.ofNat 12 (1024+b))]
  | k+1, b => .SB .x4 .x3 (BitVec.ofNat 12 (1024+b)) :: .SRLI .x4 .x4 1 :: walkF k (b/2)

def rootE : List Instr := [.SB .x0 .x3 1025]

theorem boot_code : covers 8 boot = true := by decide +kernel
theorem rootE_code : covers 14 rootE = true := by decide +kernel
theorem loadF_code : covers 15 loadF = true := by decide +kernel
theorem walkF_code : covers 17 (walkF 1 512) = true := by decide +kernel
/-- The opening's mark loop advances the index pointer and compares it with the end pointer. -/
def bumpE : List Instr := [.ADDI .x1 .x1 8]
theorem bumpE_code : covers 20 bumpE = true := by decide +kernel

/-- The flag of a node from 15 down to 2 is derived from the two child flags: a node is marked
precisely when one of its children is. -/
def derive (m : Nat) : List Instr :=
  [.LHU .x1 .x0 (BitVec.ofNat 12 (1024+2*m)), .SLTU .x1 .x0 .x1,
   .SB .x0 .x1 (BitVec.ofNat 12 (1024+m))]

def down : Nat → List Instr
  | 0 => []
  | c+1 => derive (c+2) ++ down c

/-- A load of the 2, 4 or 8 consecutive height-1 flag bytes below one node. -/
def ldI (j : Nat) (rd : Reg) (off : BitVec 12) : Instr :=
  if j = 1 then .LHU rd .x0 off else if j = 2 then .LWU rd .x0 off else .LD rd .x0 off

def span (j : Nat) : Nat := if j = 1 then 2 else if j = 2 then 4 else 8

/-- The flag of a node from 31 down to 16 is derived from its sixteen height-1 flag bytes. -/
def wide (n : Nat) : List Instr :=
  [ldI 3 .x1 (BitVec.ofNat 12 (1024+span 3*(2*n))), ldI 3 .x2 (BitVec.ofNat 12 (1024+span 3*(2*n+1))),
   .ADD .x1 .x1 .x2, .SLTU .x1 .x0 .x1, .SB .x0 .x1 (BitVec.ofNat 12 (1024+n))]

def wides : Nat → List Instr
  | 0 => []
  | c+1 => wide (c+16) ++ wides c

/-- The block after the mark loop: nodes 31..16, then nodes 15..2. -/
def fill : List Instr := wides 16 ++ down 14

-- P93: word 22 is now `jal 4937`; the fill block (22..143) is dead code.

end C19B.Op
