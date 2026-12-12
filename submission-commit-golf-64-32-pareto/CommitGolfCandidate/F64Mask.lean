import CommitGolfCandidate.F64HashTypes
import CommitGolfCandidate.TwoPermutationPackedParentMask

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
set_option Elab.async false
set_option maxHeartbeats 450000
attribute [local irreducible] execute readBuffer writeBits DetRun

theorem validSlice (a k n : Nat) (bound : a+32≤MEMORY_BYTES)
    (fit : k+n≤32) (align : (a+k)%n=0) : accessValid (W (a+k)) n=true := by
  have small : a+k<2^64 := by unfold MEMORY_BYTES at bound; omega
  have value : (W (a+k)).toNat=a+k := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  have end_ : a+k+n≤MEMORY_BYTES := by omega
  simp only [accessValid,rangeValid,value,align,end_,decide_true,Bool.and_self]

private theorem advancePC {s : MachineState} {ip : Nat} (p : s.pc=W (4096+4*ip)) (j : Nat) :
    s.pc+W (4*j)=W (4096+4*(ip+j)) := by rw [p,←BitVec.ofNat_add];congr 1;omega

private theorem halfReg (s : MachineState) (addr : Word) (v : BitVec 16) (r : Reg) :
    (s.setHalfword addr v).getReg r=s.getReg r := by cases r <;> rfl

private theorem wordReg (s : MachineState) (addr : Word) (v : BitVec 32) (r : Reg) :
    (s.setWord32 addr v).getReg r=s.getReg r := by cases r <;> rfl

theorem halfStep (o : Oracle) (im : Image) (s : MachineState) (ip a : Nat)
    (here : s.pc=W (4096+4*ip)) (code : Site im ip (.SH .x12 .x0 30))
    (dst : s.getReg .x12=W a) (aligned : a%8=0) (fits : a+32≤MEMORY_BYTES) :
    let t:=(s.setHalfword (W (a+30)) 0).setPC (s.pc+4)
    DetRun o im s 1 t 1 0 ∧ (∀ r, t.getReg r=s.getReg r) := by
  intro t
  have ea : s.getReg .x12+signExtend12 30=W (a+30) := by rw [dst];exact (BitVec.ofNat_add ..).symm
  have safe : memoryArgumentsValid s (.SH .x12 .x0 30)=true := by
    change accessValid (s.getReg .x12+signExtend12 30) 2=true
    rw [ea];exact validSlice _ _ _ fits (by decide) (by omega)
  have next : ordinaryStep s (.base (.SH .x12 .x0 30))=some t := by
    simp only [ordinaryStep,safe,ite_true]
    change some ((s.setHalfword (s.getReg .x12+signExtend12 30) 0).setPC (s.pc+4))=_
    rw [ea]
  exact ⟨DetRun.step1 (oracle:=o) (img:=im) (s:=s) (s':=t) (code s here) next rfl,halfReg s (W (a+30)) 0⟩

theorem maskStep (o : Oracle) (im : Image) (s : MachineState) (ip a : Nat)
    (here : s.pc=W (4096+4*ip)) (dst : s.getReg .x12=W a) (m : s.getReg .x27=16383)
    (aligned : a%8=0) (fits : a+32≤MEMORY_BYTES)
    (load : Site im ip (.LHU .x7 .x12 28)) (band : Site im (ip+1) (.AND .x7 .x7 .x27))
    (store : Site im (ip+2) (.SW .x12 .x7 28)) :
    ∃ t, DetRun o im s 3 t 3 0 ∧ t.pc=s.pc+12 ∧
      (∀ r : Reg, r≠.x7 → t.getReg r=s.getReg r) ∧
      t.mem=(s.setWord32 (W (a+28)) (((s.getHalfword (W (a+28))).zeroExtend 64 &&& 16383).truncate 32)).mem := by
  let val : Word := (s.getHalfword (W (a+28))).zeroExtend 64
  let u := (s.setReg .x7 val).setPC (s.pc+4)
  let v := (u.setReg .x7 (val &&& 16383)).setPC (u.pc+4)
  let t := (v.setWord32 (W (a+28)) ((val &&& 16383).truncate 32)).setPC (v.pc+4)
  have ea : s.getReg .x12+signExtend12 28=W (a+28) := by rw [dst];exact (BitVec.ofNat_add ..).symm
  have safe : memoryArgumentsValid s (.LHU .x7 .x12 28)=true := by
    change accessValid (s.getReg .x12+signExtend12 28) 2=true
    rw [ea];exact validSlice _ _ _ fits (by decide) (by omega)
  have ld : ordinaryStep s (.base (.LHU .x7 .x12 28))=some u := by
    simp only [ordinaryStep,safe,ite_true]
    change some ((s.setReg .x7 ((s.getHalfword (s.getReg .x12+signExtend12 28)).zeroExtend 64)).setPC (s.pc+4))=_
    rw [ea]
  have va : u.getReg .x7=val := rfl
  have vb : u.getReg .x27=16383 := m
  have an : ordinaryStep u (.base (.AND .x7 .x7 .x27))=some v := by
    change some ((u.setReg .x7 (u.getReg .x7 &&& u.getReg .x27)).setPC (u.pc+4))=_
    rw [va,vb]
  have ea' : v.getReg .x12+signExtend12 28=W (a+28) := ea
  have ok : memoryArgumentsValid v (.SW .x12 .x7 28)=true := by
    change accessValid (v.getReg .x12+signExtend12 28) 4=true
    rw [ea'];exact validSlice _ _ _ fits (by decide) (by omega)
  have st : ordinaryStep v (.base (.SW .x12 .x7 28))=some t := by
    simp only [ordinaryStep,ok,ite_true]
    change some ((v.setWord32 (v.getReg .x12+signExtend12 28) ((val &&& 16383).truncate 32)).setPC _)=_
    rw [ea']
  have pu : u.pc=W (4096+4*(ip+1)) := advancePC here 1
  have pv : v.pc=W (4096+4*(ip+2)) := by
    change (s.pc+4)+4=_
    rw [BitVec.add_assoc];exact advancePC here 2
  have r1 : DetRun o im s 1 u 1 0 := DetRun.step1 (load _ here) ld rfl
  have r2 : DetRun o im u 1 v 1 0 := DetRun.step1 (band _ pu) an rfl
  have r3 : DetRun o im v 1 t 1 0 := DetRun.step1 (store _ pv) st rfl
  refine ⟨t,(r1.trans r2).trans r3,?_,?_,?_⟩
  · change s.pc+4+4+4=s.pc+12;rw [BitVec.add_assoc,BitVec.add_assoc];rfl
  · intro r hr;change (v.setWord32 (W (a+28)) ((val &&& 16383).truncate 32)).getReg r=_
    rw [wordReg]
    simp only [v,u,MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  · rfl

end CommitGolfCandidate.F64
