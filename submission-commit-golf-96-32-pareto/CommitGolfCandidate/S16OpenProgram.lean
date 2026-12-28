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
  .hi .x26 76,
  .neg .x26 .x26 607,
  .pos .x23 .x0 54,
  .hi .x25 1,
  .neg .x31 .x25 48,
  .pos .x25 .x25 872,
  .pos .x20 .x0 1728,
  .pos .x30 .x0 576,
  .pos .x7 .x0 192,
  .hi .x24 393216,
  .add .x24 .x8 .x24,
  .pos .x24 .x24 1984,
  .hi .x28 131072,
  .add .x28 .x8 .x28,
  .pos .x28 .x28 64,
  .hi .x29 174763,
  .add .x29 .x8 .x29,
  .neg .x29 .x29 1216]
theorem constantsSite : Site 261 constantsOps 21 21 := by decide +kernel
def leafHeadOps : List Op := [
  .div .x19 .x6 .x23,
  .mul .x6 .x19 .x25,
  .add .x21 .x24 .x6,
  .mul .x6 .x19 .x20,
  .add .x22 .x8 .x6]
theorem leafHeadSite : Site 283 leafHeadOps 5 14 := by decide +kernel
def slideOps : List Op := [
  .add .x21 .x21 .x31]
theorem slideSite : Site 421 slideOps 1 1 := by decide +kernel
def oneHeadOps : List Op := [
  .pos .x21 .x22 0,
  .mul .x6 .x19 .x30,
  .add .x22 .x28 .x6]
theorem oneHeadSite : Site 453 oneHeadOps 3 6 := by decide +kernel
def twoHeadOps : List Op := [
  .pos .x21 .x22 0,
  .mul .x6 .x19 .x7,
  .add .x22 .x29 .x6]
theorem twoHeadSite : Site 511 twoHeadOps 3 6 := by decide +kernel
def nextRecordOps : List Op := [
  .pos .x9 .x9 8,
  .neg .x18 .x18 1]
theorem nextRecordSite : Site 533 nextRecordOps 2 2 := by decide +kernel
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
  if h=0 then 288+3*n+(if 10≤n then 1 else 0)+(if 44≤n then 2 else 0)
  else if h=1 then 456+3*n+(if 4≤n then 1 else 0)
  else 514+3*n+(if 2≤n then 1 else 0)
def originOff (n : Nat) := 184*((n%44)/2)+88*(n%2)
def ptrOps (h n : Nat) : List Op :=
  [if h=0 then if originOff n<1984 then .neg .x10 .x21 (1984-originOff n) else .pos .x10 .x21 (originOff n-1984)
   else .pos .x10 .x21 (96*n),.pos .x12 .x22 (32*n)]

def cellSites (h n : Nat) : Prop :=
  let p:=cellPC h n
  Site p (ptrOps h n) 2 2 ∧ S4.Machine.stands .opening (p+2) .ECALL=true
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
  | .x5|.x13=>some 0 | .x11=>some 96 | .x23=>some 54 | .x25=>some 4968 | .x24=>some 5905586144
  | .x20=>some 1728 | .x26=>some 310689 | .x31=>some 4048
  | .x28=>some 4831842400 | .x29=>some 5010799456 | .x30=>some 576 | .x7=>some 192
  | _=>keptRegs k q
def loaded (k r i : Nat) : NRegs := fun q=>if q=.x6 then some i else loopRegs k r q
def stageRegs (k r g h : Nat) (slide : Bool) : NRegs := fun q=>match q with
  | .x19=>some g
  | .x21=>some (if h=0 then Late.rowBase+184*(27*g)+1984+(if slide then 4048 else 0) else base (h-1)+96*(members h*g))
  | .x22=>some (base h+32*(members h*g)) | _=>loopRegs k r q
def Includes (a b : NRegs) := ∀ q n,a q=some n → b q=some n
theorem forget {x y : NRegs} {s : MachineState} (ag : Agree y s) (keep : Includes x y) : Agree x s :=
  fun q n mem=>ag q n (keep q n mem)
end CommitGolfCandidate.S16.Open
