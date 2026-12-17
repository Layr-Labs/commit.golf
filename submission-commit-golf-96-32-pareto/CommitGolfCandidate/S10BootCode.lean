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
def legacySetup : List HOp := [
  .addi .x8 .x12 0,
  .addi .x9 .x13 0,
  .addi .x18 .x15 0,
  .addi .x19 .x15 0,
  .lui .x6 393216,
  .addi .x6 .x6 72,
  .add .x20 .x8 .x6,
  .addi .x21 .x0 1024,
  .addi .x23 .x0 0,
  .addi .x24 .x0 0,
  .addi .x25 .x0 3,
  .addi .x26 .x0 1,
  .addi .x27 .x0 64]
theorem legacySetupFacts : hValid (abiRegs) legacySetup ∧ scan 8 (legacySetup.map HOp.code) ∧ (legacySetup.map HOp.code).length=13 ∧ clocks (legacySetup.map HOp.code)=13 := by decide +kernel
def legacyTable : List HOp := [
  .lui .x3 1,
  .addi .x3 .x3 2048,
  .addi .x6 .x0 0,
  .add .x6 .x8 .x6,
  .sd .x6 0,
  .lui .x6 131072,
  .addi .x6 .x6 64,
  .add .x6 .x8 .x6,
  .sd .x6 8,
  .lui .x6 196608,
  .addi .x6 .x6 96,
  .add .x6 .x8 .x6,
  .sd .x6 16,
  .lui .x6 229376,
  .addi .x6 .x6 160,
  .add .x6 .x8 .x6,
  .sd .x6 24,
  .lui .x6 245760,
  .addi .x6 .x6 192,
  .add .x6 .x8 .x6,
  .sd .x6 32,
  .lui .x6 253952,
  .addi .x6 .x6 256,
  .add .x6 .x8 .x6,
  .sd .x6 40,
  .lui .x6 258048,
  .addi .x6 .x6 288,
  .add .x6 .x8 .x6,
  .sd .x6 48,
  .lui .x6 260096,
  .addi .x6 .x6 352,
  .add .x6 .x8 .x6,
  .sd .x6 56,
  .lui .x6 261120,
  .addi .x6 .x6 384,
  .add .x6 .x8 .x6,
  .sd .x6 64,
  .lui .x6 261632,
  .addi .x6 .x6 448,
  .add .x6 .x8 .x6,
  .sd .x6 72,
  .lui .x6 261888,
  .addi .x6 .x6 480,
  .add .x6 .x8 .x6,
  .sd .x6 80,
  .lui .x6 262016,
  .addi .x6 .x6 544,
  .add .x6 .x8 .x6,
  .sd .x6 88,
  .lui .x6 262080,
  .addi .x6 .x6 576,
  .add .x6 .x8 .x6,
  .sd .x6 96,
  .lui .x6 262112,
  .addi .x6 .x6 640,
  .add .x6 .x8 .x6,
  .sd .x6 104,
  .lui .x6 262128,
  .addi .x6 .x6 672,
  .add .x6 .x8 .x6,
  .sd .x6 112,
  .lui .x6 262136,
  .addi .x6 .x6 736,
  .add .x6 .x8 .x6,
  .sd .x6 120,
  .lui .x6 262140,
  .addi .x6 .x6 768,
  .add .x6 .x8 .x6,
  .sd .x6 128,
  .lui .x6 262142,
  .addi .x6 .x6 832,
  .add .x6 .x8 .x6,
  .sd .x6 136,
  .lui .x6 262143,
  .addi .x6 .x6 864,
  .add .x6 .x8 .x6,
  .sd .x6 144,
  .lui .x6 262144,
  .addi .x6 .x6 2976,
  .add .x6 .x8 .x6,
  .sd .x6 152,
  .lui .x6 262144,
  .addi .x6 .x6 4032,
  .add .x6 .x8 .x6,
  .sd .x6 160,
  .lui .x6 262144,
  .addi .x6 .x6 512,
  .add .x6 .x8 .x6,
  .sd .x6 168,
  .lui .x6 262144,
  .addi .x6 .x6 800,
  .add .x6 .x8 .x6,
  .sd .x6 176,
  .lui .x6 262144,
  .addi .x6 .x6 992,
  .add .x6 .x8 .x6,
  .sd .x6 184,
  .lui .x6 262144,
  .addi .x6 .x6 1088,
  .add .x6 .x8 .x6,
  .sd .x6 192]
theorem legacyTableFacts : hValid (hFinal abiRegs legacySetup) legacyTable ∧ scan 43 (legacyTable.map HOp.code) ∧ (legacyTable.map HOp.code).length=101 ∧ clocks (legacyTable.map HOp.code)=101 := by decide +kernel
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
  .addi .x16 .x0 7,
  .slli .x16 .x16 11,
  .addi .x16 .x16 2047,
  .slli .x16 .x16 11,
  .addi .x16 .x16 2047,
  .slli .x16 .x16 11,
  .addi .x16 .x16 2000,
  .addi .x11 .x0 3,
  .slli .x11 .x11 11,
  .addi .x11 .x11 0,
  .addi .x3 .x0 1408,
  .slli .x3 .x3 11,
  .addi .x3 .x3 2,
  .slli .x3 .x3 11,
  .addi .x3 .x3 104,
  .addi .x4 .x0 1024,
  .slli .x4 .x4 11,
  .addi .x4 .x4 2,
  .slli .x4 .x4 11,
  .addi .x4 .x4 32,
  .addi .x5 .x0 184,
  .addi .x10 .x0 96,
  .addi .x9 .x0 2]
theorem fastSetupFacts : hValid (hFinal (hFinal abiRegs legacySetup) legacyTable) fastSetup ∧ scan 19788 (fastSetup.map HOp.code) ∧ (fastSetup.map HOp.code).length=41 ∧ clocks (fastSetup.map HOp.code)=41 := by decide +kernel
def capInit : List HOp := [
  .addi .x28 .x0 7,
  .slli .x28 .x28 11,
  .addi .x28 .x28 2047,
  .slli .x28 .x28 11,
  .addi .x28 .x28 2037,
  .slli .x28 .x28 11,
  .addi .x28 .x28 624]
theorem capInitFacts : hValid (emptyRegs) capInit ∧ scan 46240 (capInit.map HOp.code) ∧ (capInit.map HOp.code).length=7 ∧ clocks (capInit.map HOp.code)=7 := by decide +kernel
def exitRegs : List HOp := [
  .addi .x11 .x0 33,
  .slli .x11 .x11 11,
  .addi .x11 .x11 1796,
  .addi .x5 .x0 1,
  .addi .x10 .x0 0]
theorem exitRegsFacts : hValid (emptyRegs) exitRegs ∧ scan 51232 (exitRegs.map HOp.code) ∧ (exitRegs.map HOp.code).length=5 ∧ clocks (exitRegs.map HOp.code)=5 := by decide +kernel
def bootRegs:=hFinal (hFinal (hFinal abiRegs legacySetup) legacyTable) fastSetup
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
