import CommitGolfCandidate.S10Header
import CommitGolfCandidate.S10ROM
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine (W indexBase proofBase)
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def abiRegs : HMap
  | .x0=>some 0 | .x12=>some (W tdBase) | .x13=>some (W indexBase) | .x15=>some (W proofBase) | .x16=>some 128 | _=>none

def emptyRegs : HMap | .x0=>some 0 | _=>none
def fastSetup : List HOp := [
  .addi .x19 .x15 0,
  .addi .x24 .x0 512,
  .addi .x25 .x0 1,
  .addi .x27 .x0 3,
  .addi .x1 .x0 7,
  .slli .x1 .x1 11,
  .addi .x1 .x1 2047,
  .slli .x1 .x1 11,
  .addi .x1 .x1 2039,
  .slli .x1 .x1 11,
  .addi .x1 .x1 2000,
  .addi .x2 .x0 7,
  .slli .x2 .x2 11,
  .addi .x2 .x2 2047,
  .slli .x2 .x2 11,
  .addi .x2 .x2 2043,
  .slli .x2 .x2 11,
  .addi .x2 .x2 2000,
  .addi .x16 .x1 56,
  .addi .x11 .x0 3,
  .slli .x11 .x11 11,
  .addi .x11 .x11 0,
  .addi .x3 .x0 1408,
  .slli .x3 .x3 11,
  .addi .x3 .x3 2,
  .slli .x3 .x3 11,
  .addi .x3 .x3 3688,
  .addi .x4 .x0 6,
  .addi .x10 .x0 92,
  .addi .x9 .x0 2]
theorem fastSetupFacts : hValid abiRegs fastSetup ∧ scan 20055 (fastSetup.map HOp.code) ∧ (fastSetup.map HOp.code).length=30 ∧ clocks (fastSetup.map HOp.code)=30 := by decide +kernel
def capInit : List HOp := [
  .addi .x28 .x0 7,
  .slli .x28 .x28 11,
  .addi .x28 .x28 2047,
  .slli .x28 .x28 11,
  .addi .x28 .x28 2035,
  .slli .x28 .x28 11,
  .addi .x28 .x28 4064]
theorem capInitFacts : hValid (emptyRegs) capInit ∧ scan 46753 (capInit.map HOp.code) ∧ (capInit.map HOp.code).length=7 ∧ clocks (capInit.map HOp.code)=7 := by decide +kernel
def exitRegs : List HOp := [
  .addi .x11 .x0 33,
  .slli .x11 .x11 11,
  .addi .x11 .x11 1796,
  .addi .x5 .x0 1,
  .addi .x10 .x0 0]
theorem exitRegsFacts : hValid (emptyRegs) exitRegs ∧ scan 51232 (exitRegs.map HOp.code) ∧ (exitRegs.map HOp.code).length=5 ∧ clocks (exitRegs.map HOp.code)=5 := by decide +kernel
def bootRegs:=hFinal abiRegs fastSetup
def expected (r : Reg) : Option Word := match r with
  | .x9=>some 2 | .x19 | .x15=>some (W proofBase) | .x24=>some 512 | .x25=>some 1 | .x20=>none
  | r=>(fixed 0 r).map W

theorem bootKnown (r : Reg) (v : Word) (h : expected r=some v) : bootRegs r=some v := by
  cases r <;> cases h <;> decide +kernel
theorem capConst : hFinal emptyRegs capInit .x28=some (W capBase) := by decide +kernel
theorem capUnwritten (r : Reg) (diff : r≠.x28) : some r∉capInit.map HOp.dst := by cases r <;> first | decide | contradiction
theorem exitKnown : hFinal emptyRegs exitRegs .x5=some 1 ∧ hFinal emptyRegs exitRegs .x10=some 0 ∧ hFinal emptyRegs exitRegs .x11=some (W 69380) := by decide +kernel
theorem exitNoStores : exitRegs.all (fun op=>op.dst.isSome) := by decide
end CommitGolfCandidate.S10
