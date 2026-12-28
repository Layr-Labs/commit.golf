import CommitGolfCandidate.S16OpenProgram
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open S4.Machine (W indexBase proofBase valueBase)
open R4b (NRegs Agree number)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000
def afterInit (k : Nat) : NRegs := fun q=>match q with
  | .x8=>some 4294971424 | .x9=>some indexBase | .x18=>some k | _=>keptRegs k q

theorem initFacts (k : Nat) :
    okList (abi k) initOps ∧ Includes (afterInit k) (finalRegs (abi k) initOps) := by
  constructor
  · simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,initOps,afterInit] <;> omega
  · intro q val eq;cases q <;> simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,initOps,afterInit] at eq ⊢ <;> omega

set_option maxHeartbeats 3400000 in
theorem constantsFacts (k : Nat) :
    okList (afterInit k) constantsOps ∧ Includes (loopRegs k 0) (finalRegs (afterInit k) constantsOps) := by
  constructor
  · simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,constantsOps,afterInit] <;> omega
  · intro q val eq;cases q <;> simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,constantsOps,afterInit] at eq ⊢ <;> omega

theorem restoreFacts (k : Nat) :
    okList (keptRegs k) restoreOps ∧ Includes (abi k) (finalRegs (keptRegs k) restoreOps) := by
  constructor
  · simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,restoreOps] <;> omega
  · intro q val eq;cases q <;> simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,restoreOps] at eq ⊢ <;> omega

theorem nextFacts (k r : Nat) (more : r<k) :
    okList (loopRegs k r) nextRecordOps ∧ Includes (loopRegs k (r+1)) (finalRegs (loopRegs k r) nextRecordOps) := by
  constructor
  · simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,nextRecordOps] <;> omega
  · intro q val eq;cases q <;> simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,nextRecordOps] at eq ⊢ <;> omega
end CommitGolfCandidate.S16.Open
