import CommitGolfCandidate.GradedFusion.FusionOpener
import CommitGolfCandidate.Counting

namespace GradedFusion.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open CommitGolfCandidate.F64.GradedRebuild (trialOpening openFetch trialOpenWord)
open TwoPermutationPrototype.RV64.C3P (cpc)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

def emptySetup : List Instr := [mov .x9 .x13,mov .x18 .x16,mov .x19 .x15,.LUI .x20 1,.ADDI .x20 .x20 2048]
def emptyExit : List Instr := [mov .x11 .x0,.ADDI .x5 .x0 1,mov .x10 .x0]
private theorem setupCode : fixedCode 1 emptySetup := by decide +kernel
private theorem exitCode : fixedCode 7 emptyExit := by decide +kernel
private theorem forkWord : decodeInstruction (trialOpenWord 6) = some (.base (.BNE .x18 .x0 20)) := by decide +kernel
private theorem exitWord : decodeInstruction (trialOpenWord 10) = some (.base .ECALL) := by decide +kernel

theorem emptyMachine (o : Oracle) (s : MachineState) (pc : s.pc = cpc 0) (zero : s.getReg .x16 = 0)
    (fuel : Nat) :
    ∃ t : MachineState, t.getReg .x11 = 0 ∧
      o.run (execute trialOpening (14+fuel) s true) = pure (⟨.success,t,14,0⟩,0) := by
  let a := emptyState s
  let b := Entry.runOpsC a emptySetup
  have first := emptyEntry o s pc zero
  have setup : DetRun o trialOpening a 5 b 5 0 := block o a 1 emptySetup rfl (by decide) setupCode
    (by intro j h t; change j+1<5 at h
        have bound : j<4 := by omega
        interval_cases j <;> rfl)
    (by intro j h t; change j<5 at h; interval_cases j <;> rfl)
    (by intro j h; change j<5 at h; interval_cases j <;> rfl)
  have atFork : b.pc=cpc 6 := rfl
  have z18 : b.getReg .x18 = 0 := by
    simpa [b,a,emptyState,Entry.runOpsC,emptySetup,mov,execInstrBr,TwoPermutationPrototype.Opening.getReg_setReg,
      MachineState.getReg_setPC,signExtend12] using zero
  let c := b.setPC (cpc 7)
  have fork : DetRun o trialOpening b 1 c 1 0 := by
    apply DetRun.step1 (instr := .base (.BNE .x18 .x0 20))
    · exact (openFetch (by decide) atFork).trans forkWord
    · simp only [ordinaryStep,memoryArgumentsValid,memAccess,ite_true,execInstrBr,z18,show b.getReg .x0=0 by rfl]
      change some (b.setPC (b.pc+4)) = some c
      rw [atFork]; rfl
  let t := Entry.runOpsC c emptyExit
  have done : DetRun o trialOpening c 3 t 3 0 := block o c 7 emptyExit rfl (by decide) exitCode
    (by intro j h u; change j+1<3 at h
        have bound : j<2 := by omega
        interval_cases j <;> rfl)
    (by intro j h u; change j<3 at h; interval_cases j <;> rfl)
    (by intro j h; change j<3 at h; interval_cases j <;> rfl)
  have total : DetRun o trialOpening s 13 t 13 0 := ((first.trans setup).trans fork).trans done
  have halt := (openFetch (s:=t) (i:=10) (by decide) (by rfl)).trans exitWord
  have x5 : t.getReg .x5 = 1 := rfl
  have x10 : t.getReg .x10 = 0 := rfl
  refine ⟨t,rfl,?_⟩
  rw [show 14+fuel=13+(fuel+1) by omega,total]
  simp only [execute,halt,x5,x10,ite_eq_right (by decide : (1:Word) ≠ 0),ite_true,oracle_run_pure,map_pure,Execution.charge]

end GradedFusion.Opening
