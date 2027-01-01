import CommitGolfCandidate.C19B.OpenLength

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! P93 generator G (opening words 4937..8828), entered by `jal` from word 22.

* T marks: for `j < 22` the 12 height-16 flag bytes `1280+12j ..` (4 bytes for `j = 21`) are read as
  a dword and a word, or-ed, and `sltu` stores the mark of `T_j` at byte `TA j`.
* U marks: the 8 bytes `1056+8u` (the five T marks of `U_u`) give the mark of `U_u` at byte `1040+u`.
* Queue init `x20 = x21 = 8192`, `x27 = 0`, `x6 = 0`.
* For each `U_u`: emit `16+u` when unmarked; for each `T_j` below: emit `32+j` when `T_j` is unmarked
  below a marked `U_u`; for each height-17 node `128+c` below: emit `128+c` when unmarked below a marked
  `T_j`, then the R1 gated pair block of `128+c` (heights 16 and 15).
* Sizes: `x26 = cnt`, `x22 = x15 + 8(49k+3cnt+x6)`, `x2 = 572k + 46(cnt-x6) - 8 x27`, jump to word 4388. -/

def TA (j : Nat) : Nat := 1056 + 8*(j/5) + j%5

def tMark (j : Nat) : List Instr :=
  (if j < 21 then
    (if j%2 = 0 then [Instr.LD .x1 .x0 (BitVec.ofNat 12 (1280+12*j)), .LWU .x2 .x0 (BitVec.ofNat 12 (1280+12*j+8))]
     else [Instr.LWU .x1 .x0 (BitVec.ofNat 12 (1280+12*j)), .LD .x2 .x0 (BitVec.ofNat 12 (1280+12*j+4))]) ++
    [Instr.OR .x1 .x1 .x2]
  else [Instr.LWU .x1 .x0 (BitVec.ofNat 12 (1280+12*j))]) ++
  [Instr.SLTU .x1 .x0 .x1, .SB .x0 .x1 (BitVec.ofNat 12 (TA j))]

def uMark (u : Nat) : List Instr :=
  [.LD .x1 .x0 (BitVec.ofNat 12 (1056+8*u)), .SLTU .x1 .x0 .x1, .SB .x0 .x1 (BitVec.ofNat 12 (1040+u))]

def tMarks : Nat → List Instr
  | 0 => []
  | j+1 => tMarks j ++ tMark j

def uMarks : Nat → List Instr
  | 0 => []
  | u+1 => uMarks u ++ uMark u

def genInit : List Instr := [.LUI .x20 2, .ADDI .x21 .x20 0, .ADDI .x27 .x0 0, .ADDI .x6 .x0 0]

/-- Append the id `n` to the queue (and count it in `x6` when it is a 256-bit node). -/
def em (n : Nat) (wide : Bool) : List Instr :=
  [.ADDI .x3 .x0 (BitVec.ofNat 12 n), .SH .x21 .x3 0, .ADDI .x21 .x21 2] ++
  (if wide then [Instr.ADDI .x6 .x6 1] else [])

/-- One sibling pair at height 15 below the height-16 node `256+2c+i` (R1 `pairB`). -/
def leafPair (c i : Nat) : List Instr :=
  [.LBU .x1 .x0 (BitVec.ofNat 12 (1536+4*c+2*i)), .LBU .x2 .x0 (BitVec.ofNat 12 (1537+4*c+2*i)),
   .BEQ .x1 .x2 20, .ADDI .x3 .x1 (BitVec.ofNat 12 (512+4*c+2*i)), .SH .x21 .x3 0, .ADDI .x21 .x21 2,
   .ADDI .x27 .x27 1]

/-- The block of the height-17 node `128+c` (marks of `T` in `x7`). -/
def cBlock (c : Nat) : List Instr :=
  [.LBU .x4 .x0 (BitVec.ofNat 12 (1280+2*c)), .LBU .x5 .x0 (BitVec.ofNat 12 (1281+2*c)),
   .OR .x1 .x4 .x5, .BEQ .x1 .x7 16] ++ em (128+c) false ++
  (.BEQ .x4 .x0 32 :: (leafPair c 0 ++ (.BEQ .x4 .x5 20 ::
    ([.ADDI .x3 .x4 (BitVec.ofNat 12 (256+2*c)), .SH .x21 .x3 0, .ADDI .x21 .x21 2, .ADDI .x27 .x27 1] ++
    (.BEQ .x5 .x0 32 :: leafPair c 1)))))

/-- `cBlocks c0 m`: the blocks of `c0, .., c0+m-1`. -/
def cBlocks (c0 : Nat) : Nat → List Instr
  | 0 => []
  | m+1 => cBlocks c0 m ++ cBlock (c0+m)

/-- Number of height-17 children of `T_j` and of T children of `U_u`. -/
def nC (j : Nat) : Nat := min 6 (128 - 6*j)
def nT (u : Nat) : Nat := min 5 (22 - 5*u)

def tBlock (j : Nat) : List Instr :=
  [.LBU .x7 .x0 (BitVec.ofNat 12 (TA j)), .BEQ .x7 .x8 20] ++ em (32+j) true ++ cBlocks (6*j) (nC j)

def tBlocks (j0 : Nat) : Nat → List Instr
  | 0 => []
  | m+1 => tBlocks j0 m ++ tBlock (j0+m)

def uBlock (u : Nat) : List Instr :=
  [.LBU .x8 .x0 (BitVec.ofNat 12 (1040+u)), .BNE .x8 .x0 20] ++ em (16+u) true ++ tBlocks (5*u) (nT u)

def uBlocks : Nat → List Instr
  | 0 => []
  | u+1 => uBlocks u ++ uBlock u

def sizes : List Instr :=
  [.SUB .x26 .x21 .x20, .SRLI .x26 .x26 1, .SLLI .x1 .x16 4, .ADD .x1 .x1 .x26, .SLLI .x2 .x1 1,
   .ADD .x1 .x1 .x2, .ADD .x1 .x1 .x16, .ADD .x1 .x1 .x6, .SLLI .x1 .x1 3, .ADD .x22 .x15 .x1,
   .ADDI .x2 .x0 572, .MUL .x2 .x16 .x2, .SUB .x3 .x26 .x6, .ADDI .x4 .x0 46, .MUL .x3 .x3 .x4,
   .ADD .x2 .x2 .x3, .SLLI .x3 .x27 3, .SUB .x2 .x2 .x3]

def genCode : List Instr := tMarks 22 ++ uMarks 5 ++ genInit ++ uBlocks 5 ++ sizes

theorem genCode_len : genCode.length = 3891 := by decide +kernel

theorem gen_code : covers 4937 genCode = true := by decide +kernel

theorem gen_exit : covers 8828 [.JAL .x0 (BitVec.ofNat 21 (2097152 - 4*(8828-4388)))] = true := by
  decide +kernel

theorem gen_entry : covers 22 [.JAL .x0 (BitVec.ofNat 21 (4*(4937-22)))] = true := by decide +kernel

end C19B.Op
