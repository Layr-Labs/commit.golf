import CommitGolfCandidate.S10Header
import CommitGolfCandidate.S10ROM
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine (W indexBase proofBase)
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def abiRegs : HMap
  | .x0=>some 0 | .x2=>some (W topBase) | .x9=>some (W (indexBase+1024)) | .x13=>some (W indexBase) | .x15=>some (W proofBase) | .x16=>some 128 | _=>none

def emptyRegs : HMap | .x0=>some 0 | _=>none
/-- The prelude leaves the top table in x2 and the batch end in x9.
    The flag loads fit x0-relative offsets, and XORing the high mask
    with −64 produces 8128 for x3. -/
def fastSetup : List HOp := [
  .addi .x19 .x15 0,
  .addi .x25 .x0 8,
  .lui .x4 10923,
  .slli .x1 .x16 29,
  .lui .x5 1048574,
  .add .x11 .x1 .x5,
  .addi .x11 .x11 4048,
  .add .x1 .x11 .x5,
  .addi .x16 .x1 3712,
  .addi .x4 .x4 2731,
  .addi .x10 .x0 92,
  .xori .x3 .x5 4032]
theorem fastSetupFacts : hValid abiRegs fastSetup ∧ scan 21267 (fastSetup.map HOp.code) ∧ (fastSetup.map HOp.code).length=12 ∧ clocks (fastSetup.map HOp.code)=12 := by decide +kernel
/-- The tile leaves the hole base and the high mask intact. Since
    capBase = holeBase - 8192 - 2032, the residual fits one signed ADDI. -/
def capMap : HMap
  | .x5=>some (W clear13Mask) | .x16=>some (W holeBase) | _=>none
def capInit : List HOp := [
  .add .x28 .x16 .x5,
  .addi .x28 .x28 2064]
theorem capInitFacts : hValid capMap capInit ∧ scan 45420 (capInit.map HOp.code) ∧ (capInit.map HOp.code).length=2 ∧ clocks (capInit.map HOp.code)=2 := by decide +kernel
def exitRegs : List HOp := [
  .lui .x11 17,
  .addi .x11 .x11 3817,
  .addi .x5 .x0 1,
  .addi .x10 .x0 0]
theorem exitRegsFacts : hValid (emptyRegs) exitRegs ∧ scan 49193 (exitRegs.map HOp.code) ∧ (exitRegs.map HOp.code).length=4 ∧ clocks (exitRegs.map HOp.code)=4 := by decide +kernel
def bootRegs:=hFinal abiRegs fastSetup
def expected (r : Reg) : Option Word := match r with
  | .x9=>some (W (indexBase+1024)) | .x19 | .x15=>some (W proofBase) | .x25=>some 8 | .x20=>none
  | r=>(fixed 0 r).map W

theorem bootKnown (r : Reg) (v : Word) (h : expected r=some v) : bootRegs r=some v := by
  cases r <;> cases h <;> decide +kernel
theorem capConst : hFinal capMap capInit .x28=some (W capBase) := by decide +kernel
theorem capUnwritten (r : Reg) (diff : r≠.x28) : some r∉capInit.map HOp.dst := by cases r <;> first | decide | contradiction
theorem exitKnown : hFinal emptyRegs exitRegs .x5=some 1 ∧ hFinal emptyRegs exitRegs .x10=some 0 ∧ hFinal emptyRegs exitRegs .x11=some (W 69353) := by decide +kernel
theorem exitNoStores : exitRegs.all (fun op=>op.dst.isSome) := by decide
end CommitGolfCandidate.S10
