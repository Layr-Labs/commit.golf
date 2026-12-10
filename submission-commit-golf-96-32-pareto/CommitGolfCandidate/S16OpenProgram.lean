import CommitGolfCandidate.S4Inputs
import CommitGolfCandidate.S4BranchRun
import CommitGolfCandidate.RungAArithmetic
import CommitGolfCandidate.S16ReadSet
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open S4.Machine (W indexBase proofBase valueBase)
open R4b (NRegs Agree number)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000
def initOps : List Op := [
  .pos .x8 .x12 0,
  .pos .x9 .x13 0,
  .pos .x18 .x16 0]
theorem initSite : Site 0 initOps 3 3 := by decide +kernel
def constantsOps : List Op := [
  .pos .x5 .x0 0,
  .pos .x11 .x0 96,
  .pos .x13 .x0 0,
  .hi .x30 4,
  .neg .x30 .x30 1,
  .pos .x23 .x0 54,
  .pos .x25 .x0 184,
  .hi .x24 352,
  .pos .x24 .x24 1,
  .shl .x24 .x24 12,
  .pos .x24 .x24 32]
theorem constantsSite : Site 5 constantsOps 11 11 := by decide +kernel
def leafHeadOps : List Op := [
  .div .x19 .x6 .x23,
  .mul .x20 .x19 .x23,
  .shr .x6 .x20 1,
  .mul .x6 .x6 .x25,
  .add .x21 .x24 .x6,
  .pos .x21 .x21 1984,
  .shl .x6 .x20 5,
  .add .x22 .x8 .x6,
  .hi .x26 4096]
theorem leafHeadSite : Site 17 leafHeadOps 9 18 := by decide +kernel
def slideOps : List Op := [
  .hi .x31 1,
  .neg .x31 .x31 48,
  .add .x21 .x21 .x31]
theorem slideSite : Site 290 slideOps 3 3 := by decide +kernel
def oneHeadOps : List Op := [
  .pos .x6 .x0 18,
  .mul .x20 .x19 .x6,
  .pos .x6 .x0 96,
  .mul .x6 .x20 .x6,
  .hi .x21 256,
  .pos .x21 .x21 1,
  .shl .x21 .x21 12,
  .pos .x21 .x21 32,
  .add .x21 .x21 .x6,
  .shl .x6 .x20 5,
  .hi .x22 288,
  .pos .x22 .x22 1,
  .shl .x22 .x22 12,
  .pos .x22 .x22 96,
  .add .x22 .x22 .x6,
  .hi .x26 1365,
  .pos .x26 .x26 1366]
theorem oneHeadSite : Site 353 oneHeadOps 17 23 := by decide +kernel
def twoHeadOps : List Op := [
  .pos .x6 .x0 6,
  .mul .x20 .x19 .x6,
  .pos .x6 .x0 96,
  .mul .x6 .x20 .x6,
  .hi .x21 288,
  .pos .x21 .x21 1,
  .shl .x21 .x21 12,
  .pos .x21 .x21 96,
  .add .x21 .x21 .x6,
  .shl .x6 .x20 5,
  .hi .x22 299,
  .neg .x22 .x22 1365,
  .shl .x22 .x22 12,
  .pos .x22 .x22 2047,
  .pos .x22 .x22 865,
  .add .x22 .x22 .x6,
  .hi .x26 455,
  .pos .x26 .x26 456]
theorem twoHeadSite : Site 478 twoHeadOps 18 24 := by decide +kernel
def nextRecordOps : List Op := [
  .pos .x9 .x9 8,
  .neg .x18 .x18 1]
theorem nextRecordSite : Site 532 nextRecordOps 2 2 := by decide +kernel
def restoreOps : List Op := [
  .hi .x10 1,
  .hi .x11 256,
  .pos .x11 .x11 1,
  .shl .x11 .x11 12,
  .hi .x12 256,
  .pos .x12 .x12 1,
  .shl .x12 .x12 12,
  .pos .x12 .x12 32,
  .hi .x13 456,
  .pos .x13 .x13 1,
  .shl .x13 .x13 12,
  .pos .x13 .x13 32,
  .pos .x5 .x0 0,
  .pos .x6 .x0 0,
  .pos .x7 .x0 0,
  .pos .x28 .x0 0,
  .pos .x29 .x0 0,
  .pos .x30 .x0 0,
  .pos .x31 .x0 0,
  .pos .x8 .x0 0,
  .pos .x9 .x0 0,
  .pos .x18 .x0 0,
  .pos .x19 .x0 0,
  .pos .x20 .x0 0,
  .pos .x21 .x0 0,
  .pos .x22 .x0 0,
  .pos .x23 .x0 0,
  .pos .x24 .x0 0,
  .pos .x25 .x0 0,
  .pos .x26 .x0 0]
theorem restoreSite : Site 536 restoreOps 30 30 := by decide +kernel

def cellPC (h n : Nat) :=
  if h=0 then 26+6*n+(if n≥44 then 3 else 0)
  else (if h=1 then 370 else 496)+6*n
def checkIndex (n : Nat) : List Op := [.pos .x6 .x20 n]
def originOff (n : Nat) := 184*((n%44)/2)+88*(n%2)
def ptrOps (h n : Nat) : List Op :=
  [if h=0 then if originOff n<1984 then .neg .x10 .x21 (1984-originOff n) else .pos .x10 .x21 (originOff n-1984)
   else .pos .x10 .x21 (96*n),.pos .x12 .x22 (32*n)]

def cellSites (h n : Nat) : Prop :=
  let p:=cellPC h n
  Site p (checkIndex n) 1 1 ∧ S4.Machine.stands .opening (p+1) (.BLTU .x6 .x26 8)=true ∧
    S4.Machine.directs .opening (p+2) (p+6) ∧ Site (p+3) (ptrOps h n) 2 2 ∧
    S4.Machine.stands .opening (p+5) .ECALL=true
instance (h n : Nat) : Decidable (cellSites h n) := inferInstanceAs (Decidable (_ ∧ _))
theorem allCells (h : Fin 3) (n : Fin 54) (fit : n.val<members h) : cellSites h n := by
  revert h n;decide +kernel

def keptRegs (k : Nat) : NRegs
  | .x0 | .x1 | .x3 | .x4 | .x27=>some 0
  | .x2=>some 68719476736 | .x14=>some valueBase | .x15=>some proofBase | .x16=>some k | .x17=>some 17179869184
  | _=>none
def abi (k : Nat) : NRegs := fun q=>match q with
  | .x10=>some 4096 | .x11=>some 4294971392 | .x12=>some 4294971424 | .x13=>some indexBase
  | .x2|.x14|.x15|.x16|.x17=>keptRegs k q | _=>some 0
def loopRegs (k r : Nat) : NRegs := fun q=>match q with
  | .x8=>some 4294971424 | .x9=>some (indexBase+8*r) | .x18=>some (k-r)
  | .x5|.x13=>some 0 | .x11=>some 96 | .x23=>some 54 | .x25=>some 184 | .x24=>some Late.rowBase
  | _=>keptRegs k q
def loaded (k r i : Nat) : NRegs := fun q=>if q=.x6 then some i else loopRegs k r q
def stageRegs (k r g h : Nat) (slide : Bool) : NRegs := fun q=>match q with
  | .x19=>some g | .x20=>some (members h*g) | .x26=>some (width h)
  | .x21=>some (if h=0 then Late.rowBase+184*(27*g)+1984+(if slide then 4048 else 0) else base (h-1)+96*(members h*g))
  | .x22=>some (base h+32*(members h*g)) | _=>loopRegs k r q
def Includes (a b : NRegs) := ∀ q n,a q=some n → b q=some n
theorem forget {x y : NRegs} {s : MachineState} (ag : Agree y s) (keep : Includes x y) : Agree x s :=
  fun q n mem=>ag q n (keep q n mem)
end CommitGolfCandidate.S16.Open
