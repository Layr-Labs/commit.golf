import CommitGolfCandidate.S5Trace

set_option Elab.async false
namespace CommitGolfCandidate.S5Machine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

def emptyCheckPath (accept : Bool) : PathCode := [
  (0,.ADDI .x8 .x11 0),(1,.ADDI .x9 .x13 0),(2,.ADDI .x18 .x14 0),(3,.ADDI .x19 .x15 0),
  (4,.ADD .x20 .x15 .x17),(5,.ADDI .x21 .x0 0),(6,.ADDI .x22 .x0 0),(7,.ADDI .x23 .x16 0),
  (8,.BNE .x23 .x0 16),(9,.BEQ .x17 .x0 8)] ++
  (if accept then [(11,.JAL .x0 8108),(2038,.ADDI .x5 .x0 1),(2039,.ADDI .x10 .x0 0)]
   else [(10,.JAL .x0 8124),(2041,.ADDI .x5 .x0 1),(2042,.ADDI .x10 .x0 1)])

private theorem checking_sites (a : Bool) : (emptyCheckPath a).all (matchesWord .check) := by cases a <;> decide +kernel

private theorem empty_check_state (s : MachineState) (pc : s.pc=pcAt 0) (empty : s.getReg .x16=0) (a : Bool)
    (val : (s.getReg .x17==0)=a) :
    pathReady s (emptyCheckPath a) ∧
    let t:=pathEnd s (emptyCheckPath a)
    t.pc=pcAt (if a then 2040 else 2043) ∧ t.getReg .x5=1 ∧ t.getReg .x10=(if a then 0 else 1) := by
  change s.regs .x16=0 at empty
  change (s.regs .x17==0)=a at val
  cases a <;> simp +decide [emptyCheckPath,pathReady,pathEnd,pc,empty,val,ordinaryStep,instructionCycles,
    memoryArgumentsValid,memAccess,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,pcAt,signExtend12] at * <;> simp_all +decide

theorem empty_check_run (s : MachineState) (pc : s.pc=pcAt 0) (empty : s.getReg .x16=0)
    (a : Bool) (val : (s.getReg .x17==0)=a) (fuel : Nat) :
    execute (image .check) (fuel+14) s false=pure ⟨if a then .success else .failure,pathEnd s (emptyCheckPath a),14,0⟩ := by
  obtain ⟨valid,last,sel,code⟩:=empty_check_state s pc empty a val
  have haltSite : Site .check (if a then 2040 else 2043) .ECALL := by
    cases a <;> apply site (by decide) <;> rfl
  rw [show fuel+14=(fuel+1)+(emptyCheckPath a).length by cases a <;> rfl,path_run _ _ _ _ (checking_sites a) valid]
  rw [execute,haltSite _ last,sel,code]
  cases a <;> rfl
end CommitGolfCandidate.S5Machine
