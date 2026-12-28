import CommitGolfCandidate.S16OpenProgram
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open S4.Machine (W indexBase proofBase valueBase)
open R4b (NRegs Agree number)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

theorem leafFacts (k r i : Nat) (bound : i<16777216) :
    okList (loaded k r i) leafHeadOps ∧ Includes (stageRegs k r (i/54) 0 false) (finalRegs (loaded k r i) leafHeadOps) := by
  constructor
  · simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,leafHeadOps] <;> omega
  · intro q val eq;cases q <;> simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,leafHeadOps] at eq ⊢ <;> omega

theorem slideFacts (k r g : Nat) :
    okList (stageRegs k r g 0 false) slideOps ∧ Includes (stageRegs k r g 0 true) (finalRegs (stageRegs k r g 0 false) slideOps) := by
  constructor
  · simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,slideOps] <;> omega
  · intro q val eq;cases q <;> simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,slideOps] at eq ⊢ <;> omega

theorem oneFacts (k r g : Nat) :
    okList (stageRegs k r g 0 true) oneHeadOps ∧ Includes (stageRegs k r g 1 false) (finalRegs (stageRegs k r g 0 true) oneHeadOps) := by
  constructor
  · simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,oneHeadOps] <;> omega
  · intro q val eq;cases q <;> simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,oneHeadOps] at eq ⊢ <;> omega

theorem twoFacts (k r g : Nat) :
    okList (stageRegs k r g 1 false) twoHeadOps ∧ Includes (stageRegs k r g 2 false) (finalRegs (stageRegs k r g 1 false) twoHeadOps) := by
  constructor
  · simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,twoHeadOps] <;> omega
  · intro q val eq;cases q <;> simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,keptRegs,abi,loopRegs,loaded,stageRegs,members,width,base,radix,LENGTH,LOG_LENGTH,indexBase,proofBase,valueBase,Late.rowBase,twoHeadOps] at eq ⊢ <;> omega
end CommitGolfCandidate.S16.Open
