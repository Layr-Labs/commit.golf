import CommitGolfCandidate.S4BranchRun
import CommitGolfCandidate.RungATypes
set_option Elab.async false
namespace CommitGolfCandidate.RungA
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open R4b (NRegs Agree number)
open S4.Machine (W indexBase proofBase valueBase)
open Late (nodeAddress rowAddress levelCount)
def zeroRegs : NRegs
  | .x0 | .x1 | .x3 | .x4 | .x26 | .x30 | .x31=>some 0
  | .x2=>some 68719454832 | .x14=>some valueBase | .x15=>some proofBase | .x17=>some 17179869184
  | _=>none
def abi (k : Nat) : NRegs := fun reg=> match reg with
  | .x10=>some 4096 | .x11=>some 4294971392 | .x12=>some tdAddress | .x13=>some indexBase | .x16=>some k
  | .x2=>some 68719454832 | .x14=>some valueBase | .x15=>some proofBase | .x17=>some 17179869184 | _=>some 0
def baseRegs (k r : Nat) : NRegs := fun reg=>match reg with
  | .x5=>some 0 | .x8=>some tdAddress | .x9=>some (indexBase+8*r) | .x11=>some 96 | .x13=>some 0
  | .x16=>some k | .x18=>some (k-r) | .x23=>some 96 | .x24=>some Late.rowBase | .x25=>some 184 | .x27=>some 16777216
  | _=>zeroRegs reg
def finishRegs (k : Nat) : NRegs := fun reg=>match reg with
  | .x8=>some tdAddress | .x9=>some (indexBase+8*k) | .x16=>some k | _=>zeroRegs reg
def stageRegs (k r g h : Nat) : NRegs := fun reg=>match reg with
  | .x19=>some (96*g) | .x20=>some (if h=0 then Late.rowBase+184*(12*g)+1024 else rowAddress (h-1) (baseIndex g h))
  | .x21=>some (nodeAddress h (baseIndex g h)) | .x22=>if h=0 then none else some (baseIndex g h)
  | .x6=>if h=0 then none else some (levelCount h) | _=>baseRegs k r reg
def loaded (k r i : Nat) : NRegs := fun reg=>if reg=.x19 then some i else baseRegs k r reg
def beforeHead (k r i h : Nat) := if h=0 then loaded k r i else stageRegs k r (i/96) (h-1)
def Includes (small big : NRegs) := ∀ reg n,small reg=some n → big reg=some n
theorem Agree.weaken {a b : NRegs} {s : MachineState} (h : R4b.Agree b s) (sub : Includes a b) : R4b.Agree a s :=
  fun r n eq=>h r n (sub r n eq)
def initOps : List Op := [.pos .x8 .x12 0,
  .pos .x9 .x13 0,
  .pos .x18 .x16 0]
def constantsOps : List Op := [.pos .x5 .x0 0,
  .pos .x11 .x0 96,
  .pos .x13 .x0 0,
  .hi .x24 352,
  .pos .x24 .x24 1,
  .shl .x24 .x24 12,
  .pos .x24 .x24 32,
  .pos .x25 .x0 184,
  .pos .x23 .x0 96,
  .hi .x27 4096]
def leafHeadOps : List Op := [.div .x19 .x19 .x23,
  .mul .x19 .x19 .x23,
  .shr .x6 .x19 1,
  .mul .x6 .x6 .x25,
  .add .x20 .x24 .x6,
  .pos .x20 .x20 1024,
  .shl .x6 .x19 5,
  .add .x21 .x8 .x6]
def oneHeadOps : List Op := [.pos .x6 .x0 3,
  .div .x22 .x19 .x6,
  .hi .x6 1365,
  .pos .x6 .x6 1366,
  .pos .x7 .x0 0,
  .add .x7 .x8 .x7,
  .pos .x28 .x0 96,
  .mul .x28 .x22 .x28,
  .add .x20 .x7 .x28,
  .hi .x7 131072,
  .pos .x7 .x7 64,
  .add .x7 .x8 .x7,
  .shr .x28 .x22 1,
  .pos .x29 .x0 96,
  .mul .x28 .x28 .x29,
  .add .x21 .x7 .x28]
def twoHeadOps : List Op := [.shr .x22 .x22 1,
  .hi .x6 683,
  .neg .x6 .x6 1365,
  .hi .x7 131072,
  .pos .x7 .x7 64,
  .add .x7 .x8 .x7,
  .pos .x28 .x0 96,
  .mul .x28 .x22 .x28,
  .add .x20 .x7 .x28,
  .hi .x7 196608,
  .pos .x7 .x7 96,
  .add .x7 .x8 .x7,
  .shr .x28 .x22 1,
  .pos .x29 .x0 96,
  .mul .x28 .x28 .x29,
  .add .x21 .x7 .x28]
def threeHeadOps : List Op := [.shr .x22 .x22 1,
  .hi .x6 341,
  .pos .x6 .x6 1366,
  .hi .x7 196608,
  .pos .x7 .x7 96,
  .add .x7 .x8 .x7,
  .pos .x28 .x0 96,
  .mul .x28 .x22 .x28,
  .add .x20 .x7 .x28,
  .hi .x7 229376,
  .pos .x7 .x7 160,
  .add .x7 .x8 .x7,
  .shr .x28 .x22 1,
  .pos .x29 .x0 96,
  .mul .x28 .x28 .x29,
  .add .x21 .x7 .x28]
def updateOps : List Op := [.pos .x9 .x9 8,
  .neg .x18 .x18 1]
def restoreOps : List Op := [.pos .x12 .x8 0,
  .shl .x6 .x16 3,
  .sub .x13 .x9 .x6,
  .pos .x5 .x0 0,
  .pos .x7 .x0 0,
  .pos .x8 .x0 0,
  .pos .x9 .x0 0,
  .pos .x18 .x0 0,
  .pos .x19 .x0 0,
  .pos .x20 .x0 0,
  .pos .x21 .x0 0,
  .pos .x22 .x0 0,
  .pos .x24 .x0 0,
  .pos .x25 .x0 0,
  .pos .x23 .x0 0,
  .pos .x27 .x0 0,
  .pos .x28 .x0 0,
  .pos .x29 .x0 0,
  .hi .x10 1,
  .hi .x11 256,
  .pos .x11 .x11 1,
  .shl .x11 .x11 12,
  .pos .x6 .x0 128]

def fourHeadOps : List Op := [.shr .x22 .x22 1, .hi .x6 171, .neg .x6 .x6 1365, .hi .x7 229376, .pos .x7 .x7 160, .add .x7 .x8 .x7, .pos .x28 .x0 96, .mul .x28 .x22 .x28, .add .x20 .x7 .x28, .hi .x7 245760, .pos .x7 .x7 192, .add .x7 .x8 .x7, .shr .x28 .x22 1, .pos .x29 .x0 96, .mul .x28 .x28 .x29, .add .x21 .x7 .x28]
def fiveHeadOps : List Op := [.shr .x22 .x22 1, .hi .x6 85, .pos .x6 .x6 1366, .hi .x7 245760, .pos .x7 .x7 192, .add .x7 .x8 .x7, .pos .x28 .x0 96, .mul .x28 .x22 .x28, .add .x20 .x7 .x28, .hi .x7 253952, .pos .x7 .x7 256, .add .x7 .x8 .x7, .shr .x28 .x22 1, .pos .x29 .x0 96, .mul .x28 .x28 .x29, .add .x21 .x7 .x28]
def headOps (h : Nat) := if h=2 then twoHeadOps else if h=3 then threeHeadOps else if h=4 then fourHeadOps else fiveHeadOps
def headPC (h : Nat) := if h=0 then 17871 else if h=1 then 18023 else if h=2 then 18087 else 18131
def headSteps (h : Nat) := if h=0 then 8 else 16
def headCycles (h : Nat) := if h=0 then 17 else if h=1 then 25 else 22
def firstCell (h : Nat) := headPC h+headSteps h
def cellPC (h j : Nat) := firstCell h+(if 2≤h then 7 else 6)*j
def testReg (h : Nat) := if h=0 then Reg.x6 else .x7
def limReg (h : Nat) := if h=0 then Reg.x27 else .x6
def testOps (h n : Nat) : List Op := [.pos (testReg h) (if h=0 then .x19 else .x22) n]
def originOff (n : Nat) := 184*(n/2)+88*(n%2)
def pointers (h n : Nat) : List Op :=
  [if h=0 then (if originOff n<1024 then .neg .x10 .x20 (1024-originOff n) else .pos .x10 .x20 (originOff n-1024))
    else .pos .x10 .x20 (96*n),
   .pos .x12 .x21 (if h=0 then 32*n else 96*(n/2)+32*(n%2))]
end CommitGolfCandidate.RungA
