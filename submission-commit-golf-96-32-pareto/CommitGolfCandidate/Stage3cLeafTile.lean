import CommitGolfCandidate.Stage3cLeafAccount
import CommitGolfCandidate.Stage3cCode
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
set_option Elab.async false

/-- Signed 12-bit encoding of a cursor offset stored as a bias-2048 immediate. -/
def immRaw (off : Nat) : Nat := if off ≥ 2048 then off - 2048 else off + 2048

/-- The row cursor advances after local leaves 41 and 83. A 42-leaf
    block uses 3864 bytes, leaving 24 more bytes of displacement per block. -/
def rowOffset (j : Nat) := 184 * (j / 2) - rowBlock j * 3840
def rowReg (j : Nat) : Reg := if j = 127 then .x25 else .x26

def srcOff (n c : Nat) : Nat :=
  let m := n % 16
  let odd := n % 2
  match c with
  | 0 => 256 * m
  | 1 => 256 * m + 64
  | 2 => 256 * m + 160
  | _ => rowOffset n + (if odd = 0 then 0 else 88)

def dstOff (n c : Nat) : Nat :=
  let m := n % 16
  let odd := n % 2
  match c with
  | 0 => 256 * m + 64
  | 1 => rowOffset n + (if odd = 0 then 0 else 120)
  | 2 => rowOffset n + (if odd = 0 then 0 else 120) + 32
  | _ => 96 * ((n % 64) / 2) + 32 * (n % 2)

def srcReg (c : Nat) : Reg := if c = 3 then .x22 else .x21
def dstReg (c : Nat) : Reg := if c = 0 then .x21 else if c = 3 then .x23 else .x22

def callInstr (n c part : Nat) : Instr :=
  match part with
  | 0 => .ADDI .x10 (srcReg c) (BitVec.ofNat 12 (immRaw (srcOff n c)))
  | 1 => .ADDI .x12 (dstReg c) (BitVec.ofNat 12 (immRaw (dstOff n c)))
  | _ => .ECALL

/-- One 128-leaf tile. Eight message moves, three row moves, two node
    moves and the two control words follow the 1536 call instructions. -/
def tileOp (i : Nat) : Instr :=
  if i < 192 then
    let t := i - 0
    callInstr (0 + t / 12) (t % 12 / 3) (t % 12 % 3)
  else if i = 192 then .ADD .x21 .x21 .x25
  else if i < 385 then
    let t := i - 193
    callInstr (16 + t / 12) (t % 12 / 3) (t % 12 % 3)
  else if i = 385 then .ADD .x21 .x21 .x25
  else if i < 506 then
    let t := i - 386
    callInstr (32 + t / 12) (t % 12 / 3) (t % 12 % 3)
  else if i = 506 then .ADD .x22 .x22 .x26
  else if i < 579 then
    let t := i - 507
    callInstr (42 + t / 12) (t % 12 / 3) (t % 12 % 3)
  else if i = 579 then .ADD .x21 .x21 .x25
  else if i < 772 then
    let t := i - 580
    callInstr (48 + t / 12) (t % 12 / 3) (t % 12 % 3)
  else if i = 772 then .ADD .x21 .x21 .x25
  else if i = 773 then .ADD .x23 .x23 .x6
  else if i < 966 then
    let t := i - 774
    callInstr (64 + t / 12) (t % 12 / 3) (t % 12 % 3)
  else if i = 966 then .ADD .x21 .x21 .x25
  else if i < 1015 then
    let t := i - 967
    callInstr (80 + t / 12) (t % 12 / 3) (t % 12 % 3)
  else if i = 1015 then .ADD .x22 .x22 .x26
  else if i < 1160 then
    let t := i - 1016
    callInstr (84 + t / 12) (t % 12 / 3) (t % 12 % 3)
  else if i = 1160 then .ADD .x21 .x21 .x25
  else if i < 1353 then
    let t := i - 1161
    callInstr (96 + t / 12) (t % 12 / 3) (t % 12 % 3)
  else if i = 1353 then .ADD .x21 .x21 .x25
  else if i < 1546 then
    let t := i - 1354
    callInstr (112 + t / 12) (t % 12 / 3) (t % 12 % 3)
  else if i = 1546 then .ADD .x21 .x21 .x25
  else if i = 1547 then .ADD .x22 .x22 .x25
  else if i = 1548 then .ADD .x23 .x23 .x6
  else if i = 1549 then .BEQ .x23 .x20 (BitVec.ofNat 13 12)
  else .JAL .x0 (BitVec.ofNat 21 2090952)

theorem tile_span : 4126 + 1551 = 5677 := by decide

theorem tile_decode : ∀ i : Fin 1551,
    decoded (4126 + i.val) = some (.base (tileOp i.val)) := by
  decide +kernel

end CommitGolfCandidate.Chained.BinaryMachine
