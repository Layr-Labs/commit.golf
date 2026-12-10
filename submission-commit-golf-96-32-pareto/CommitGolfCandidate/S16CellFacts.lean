import CommitGolfCandidate.S16OpenProgram
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open S4.Machine (W indexBase proofBase valueBase)
open R4b (NRegs Agree number)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

def shifted (h n : Nat) := decide (h=0 ∧ 44≤n)
def cellSrc (h j : Nat) := if h=0 then RungA.finalRowAddress j else base (h-1)+96*j
def addrs (h g n : Nat) := cellSrc h (members h*g+n)
def CellFacts (k r g h n : Nat) : Prop :=
  let v:=stageRegs k r g h (shifted h n)
  let w:=finalRegs v (checkIndex n)
  let u:=finalRegs w (ptrOps h n)
  okList v (checkIndex n) ∧ Includes v w ∧ w .x6=some (members h*g+n) ∧ w .x26=some (width h) ∧
    okList w (ptrOps h n) ∧ Includes v u ∧ u .x10=some (addrs h g n) ∧ u .x12=some (base h+32*(members h*g+n))
theorem cell0 (k r g n : Nat) (bg : g≤310689) (bn : n<members 0) : CellFacts k r g 0 n := by
  have nn : n<54:=bn
  have bounds := (by decide +kernel : ∀ v : Fin 54,originOff v.val≤3952 ∧
    184*(v.val/2)+88*(v.val%2)=(if 44≤v.val then 4048 else 0)+originOff v.val) ⟨n,nn⟩
  change originOff n≤3952 ∧ 184*(n/2)+88*(n%2)=(if 44≤n then 4048 else 0)+originOff n at bounds
  unfold originOff at bounds
  by_cases slide : 44≤n <;> by_cases small : 184*((n%44)/2)+88*(n%2)<1984
  all_goals simp only [slide,ite_true,ite_false] at bounds
  all_goals unfold CellFacts;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (intro q val eq;cases q <;> simp [CellFacts,okList,Op.ok,Op.put,Op.inputs,Op.dst,Op.val,finalRegs,number,checkIndex,ptrOps,stageRegs,loopRegs,keptRegs,shifted,originOff,addrs,cellSrc,members,base,width,radix,LENGTH,LOG_LENGTH,Late.rowBase,RungA.finalRowAddress,slide,small] at eq ⊢ <;> omega) | (simp [CellFacts,okList,Op.ok,Op.put,Op.inputs,Op.dst,Op.val,finalRegs,number,checkIndex,ptrOps,stageRegs,loopRegs,keptRegs,shifted,originOff,addrs,cellSrc,members,base,width,radix,LENGTH,LOG_LENGTH,Late.rowBase,RungA.finalRowAddress,slide,small] at bn ⊢ <;> omega)
theorem cell1 (k r g n : Nat) (bg : g≤310689) (bn : n<members 1) : CellFacts k r g 1 n := by
  all_goals unfold CellFacts;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (intro q val eq;cases q <;> simp [CellFacts,okList,Op.ok,Op.put,Op.inputs,Op.dst,Op.val,finalRegs,number,checkIndex,ptrOps,stageRegs,loopRegs,keptRegs,shifted,originOff,addrs,cellSrc,members,base,width,radix,LENGTH,LOG_LENGTH,Late.rowBase,RungA.finalRowAddress] at eq ⊢ <;> omega) | (simp [CellFacts,okList,Op.ok,Op.put,Op.inputs,Op.dst,Op.val,finalRegs,number,checkIndex,ptrOps,stageRegs,loopRegs,keptRegs,shifted,originOff,addrs,cellSrc,members,base,width,radix,LENGTH,LOG_LENGTH,Late.rowBase,RungA.finalRowAddress] at bn ⊢ <;> omega)
theorem cell2 (k r g n : Nat) (bg : g≤310689) (bn : n<members 2) : CellFacts k r g 2 n := by
  all_goals unfold CellFacts;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (intro q val eq;cases q <;> simp [CellFacts,okList,Op.ok,Op.put,Op.inputs,Op.dst,Op.val,finalRegs,number,checkIndex,ptrOps,stageRegs,loopRegs,keptRegs,shifted,originOff,addrs,cellSrc,members,base,width,radix,LENGTH,LOG_LENGTH,Late.rowBase,RungA.finalRowAddress] at eq ⊢ <;> omega) | (simp [CellFacts,okList,Op.ok,Op.put,Op.inputs,Op.dst,Op.val,finalRegs,number,checkIndex,ptrOps,stageRegs,loopRegs,keptRegs,shifted,originOff,addrs,cellSrc,members,base,width,radix,LENGTH,LOG_LENGTH,Late.rowBase,RungA.finalRowAddress] at bn ⊢ <;> omega)
theorem cellFacts (k r g h n : Nat) (bg : g≤310689) (bh : h<3) (bn : n<members h) :
    CellFacts k r g h n := by interval_cases h <;> first | exact cell0 k r g n bg bn | exact cell1 k r g n bg bn | exact cell2 k r g n bg bn
end CommitGolfCandidate.S16.Open
