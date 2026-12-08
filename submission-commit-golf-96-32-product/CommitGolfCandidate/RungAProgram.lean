import CommitGolfCandidate.S4BranchRun
import CommitGolfCandidate.RungATypes
set_option Elab.async false
namespace CommitGolfCandidate.RungA
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open R4b (NRegs Agree number)
open S4.Machine (W indexBase proofBase valueBase)
open Late (nodeAddress rowAddress levelCount)
/-! The rebuild prelude, opening words 17856..18116.

Per position the loop loads the index, computes the group `g = i/24`, `3g` (x19) and the two base pointers of the
leaf stage, and branches on `g = 699050` (the final, partial group). A regular group runs every cell of its four
stages without range tests (all of them are in range); the final group runs a copy (from 18024) with only its
in-range cells (16, 6, 3, 2) and jumps back to the update. The input and output base registers alternate between
x20 and x21 from stage to stage (a stage's output base is the next stage's input base), and the level bases are
constants (x29, x30, x31), so a stage head is two instructions. -/
def zeroRegs : NRegs
  | .x0=>some 0 | .x15=>some proofBase
  | _=>none
def abi (k : Nat) : NRegs := fun reg=> match reg with
  | .x10=>some 4096 | .x11=>some 4294971392 | .x12=>some tdAddress | .x13=>some indexBase | .x16=>some k
  | .x2=>some 68719460304 | .x14=>some valueBase | .x15=>some proofBase | .x17=>some 17179869184 | _=>some 0
def baseRegs (k r : Nat) : NRegs := fun reg=>match reg with
  | .x5=>some 0 | .x8=>some tdAddress | .x9=>some (indexBase+8*r) | .x11=>some 96 | .x13=>some 0
  | .x16=>some k | .x18=>some (k*2^3+indexBase) | .x23=>some 24 | .x24=>some (Late.rowBase+1024) | .x25=>some 2208
  | .x26=>some 699050 | .x29=>some (tdAddress+536870976) | .x30=>some (tdAddress+805306464)
  | .x31=>some (tdAddress+939524256)
  | _=>zeroRegs reg
def finishRegs (k : Nat) : NRegs := fun reg=>match reg with
  | .x9=>some (indexBase+8*k) | .x16=>some k | _=>zeroRegs reg
/-- The input base of stage `h` (leaf rows biased by 1024, else the row of the stage's first node). -/
def inVal (g h : Nat) := if h=0 then Late.rowBase+184*(12*g)+1024 else rowAddress (h-1) (baseIndex g h)
def outVal (g h : Nat) := nodeAddress h (baseIndex g h)
def inReg (h : Nat) := if h%2=0 then Reg.x20 else .x21
def outReg (h : Nat) := if h%2=0 then Reg.x21 else .x20
def stageRegs (k r g h : Nat) : NRegs := fun reg=>match reg with
  | .x19=>some (3*g) | .x22=>some g
  | .x20=>some (if h%2=0 then inVal g h else outVal g h)
  | .x21=>some (if h%2=0 then outVal g h else inVal g h)
  | _=>baseRegs k r reg
def loaded (k r i : Nat) : NRegs := fun reg=>if reg=.x19 then some i else baseRegs k r reg
def beforeHead (k r i h : Nat) := if h=0 then loaded k r i else stageRegs k r (i/24) (h-1)
def Includes (small big : NRegs) := ∀ reg n,small reg=some n → big reg=some n
theorem Agree.weaken {a b : NRegs} {s : MachineState} (h : R4b.Agree b s) (sub : Includes a b) : R4b.Agree a s :=
  fun r n eq=>h r n (sub r n eq)
def initOps : List Op := [.pos .x8 .x12 0,
  .pos .x9 .x13 0,
  .shl .x18 .x16 3,
  .add .x18 .x18 .x13]
theorem initSite : Site 17856 initOps 4 4 := by decide +kernel
def constantsOps : List Op := [.pos .x11 .x0 96,
  .pos .x13 .x0 0,
  .hi .x24 352,
  .pos .x24 .x24 1,
  .shl .x24 .x24 12,
  .pos .x24 .x24 1056,
  .hi .x25 1,
  .neg .x25 .x25 1888,
  .pos .x23 .x0 24,
  .hi .x29 131072,
  .pos .x29 .x29 64,
  .add .x29 .x8 .x29,
  .hi .x30 196608,
  .pos .x30 .x30 96,
  .add .x30 .x8 .x30,
  .hi .x31 229376,
  .pos .x31 .x31 160,
  .add .x31 .x8 .x31,
  .hi .x26 171,
  .neg .x26 .x26 1366]
theorem constantsSite : Site 17861 constantsOps 20 20 := by decide +kernel
def leafHeadOps : List Op := [.div .x22 .x19 .x23,
  .shl .x6 .x22 1,
  .add .x19 .x6 .x22,
  .mul .x6 .x22 .x25,
  .add .x20 .x24 .x6,
  .shl .x6 .x19 8,
  .add .x21 .x8 .x6]
def oneHeadOps : List Op := [.shl .x6 .x19 7, .add .x20 .x29 .x6]
def twoHeadOps : List Op := [.shl .x6 .x19 6, .add .x21 .x30 .x6]
def threeHeadOps : List Op := [.shl .x6 .x19 5, .add .x20 .x31 .x6]
/-- The final-group branch: `beq x22,x26` (g = 699050) to the final copy at 18024. -/
theorem finalSite : S4.Machine.conditional .opening 17889 18024 .x22 .x26 true := by decide
def updateOps : List Op := [.pos .x9 .x9 8]
theorem updateSite : Site 18016 updateOps 1 1 := by decide +kernel
/-- The latch compares the index cursor `x9` with the end pointer `x18`. -/
theorem latchSite : S4.Machine.conditional .opening 18017 17881 .x9 .x18 false := by decide
/-- The final copy rejoins the update. -/
theorem backJump : S4.Machine.directs .opening 18116 18016 := by decide
/-- Only `x13` is restored; the writer reads no other register that the prelude changed. -/
def restoreOps : List Op := [.shl .x6 .x16 3,
  .sub .x13 .x9 .x6,
  .pos .x6 .x0 128]
theorem restoreSite : Site 18018 restoreOps 3 3 := by decide +kernel
theorem modeSite : S4.Machine.conditional .opening 18021 18023 .x16 .x6 false := by decide
theorem batchJump : S4.Machine.directs .opening 18022 16353 := by decide
theorem ordinaryJump : S4.Machine.directs .opening 18023 5275 := by decide

/-- Cells per stage: every cell of a regular group (`fin = false`), the in-range cells of the final group. -/
def count (fin : Bool) (h : Nat) := if fin then (if h=0 then 16 else if h=1 then 6 else if h=2 then 3 else 2) else sizeAt h
def headOps (h : Nat) := if h=0 then leafHeadOps else if h=1 then oneHeadOps else if h=2 then twoHeadOps else threeHeadOps
def headPC (fin : Bool) (h : Nat) := if h=0 then 17882 else
  if fin then (if h=1 then 18072 else if h=2 then 18092 else 18106) else (if h=1 then 17962 else if h=2 then 17988 else 18006)
def headSteps (h : Nat) := if h=0 then 7 else 2
def headCycles (h : Nat) := if h=0 then 13 else 2
def firstCell (fin : Bool) (h : Nat) := if h=0 then (if fin then 18024 else 17890) else headPC fin h+2
def cellPC (fin : Bool) (h j : Nat) := firstCell fin h+(2+hashLength h)*j
/-- Where a bank ends: the next head, or the update (regular) / the jump back to it (final). -/
def bankEnd (fin : Bool) (h : Nat) := if h<3 then headPC fin (h+1) else if fin then 18116 else 18016
def originOff (n : Nat) := 184*(n/2)+88*(n%2)
def pointers (h n : Nat) : List Op :=
  [if h=0 then (if originOff n<1024 then .neg .x10 .x20 (1024-originOff n) else .pos .x10 .x20 (originOff n-1024))
    else .pos .x10 (inReg h) (96*n),
   .pos .x12 (outReg h) (if h=0 then 32*n else 96*(n/2)+32*(n%2))]
def CellROM (fin : Bool) (h n : Nat) : Prop :=
  let p:=cellPC fin h n
  Site p (pointers h n) 2 2 ∧ hashSite (p+2) h ∧ p+2+hashLength h=cellPC fin h (n+1)
instance (fin : Bool) (h n : Nat):Decidable (CellROM fin h n):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))
set_option maxRecDepth 6000 in
theorem cellSite : ∀ fin : Bool,∀ h : Fin 4,∀ n : Fin 24,n.val<count fin h → CellROM fin h n:=by decide +kernel
theorem allHead : ∀ fin : Bool,∀ h : Fin 4, Site (headPC fin h) (headOps h) (headSteps h) (headCycles h):=by decide +kernel
theorem lastCell : ∀ fin : Bool,∀ h : Fin 4,cellPC fin h (count fin h)=bankEnd fin h:=by decide
theorem countLe : ∀ fin : Bool,∀ h : Fin 4,count fin h≤sizeAt h:=by decide
end CommitGolfCandidate.RungA
