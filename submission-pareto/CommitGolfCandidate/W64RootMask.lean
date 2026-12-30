import CommitGolfCandidate.K3CUMask
import CommitGolfCandidate.TwoPermutationOpeningCopy
import CommitGolfCandidate.W64Hash

namespace CommitGolfCandidate.W64.Hash
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] writeBits

private def applyMask (s : MachineState) (tmp key : Reg) :=
  execInstrBr (execInstrBr (execInstrBr s (.LHU tmp .x12 28)) (.AND tmp tmp key)) (.SW .x12 tmp 28)

private def storeMask (s : MachineState) :=
  let addr := s.getReg .x12+signExtend12 28
  let half := (s.getHalfword addr).zeroExtend 64
  (s.setWord32 addr ((half &&& (16383 : Word)).truncate 32)).mem

private theorem mask_effect (s : MachineState) (tmp key : Reg) (nz : tmp≠.x0)
    (kp : key≠tmp) (dp : Reg.x12≠tmp) (mask : s.getReg key=16383) :
    (applyMask s tmp key).mem=storeMask s := by
  simp only [applyMask,execInstrBr,MachineState.getReg_setPC, MachineState.getReg_setReg_eq nz,
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm kp),MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm dp),mask,storeMask]
  cases tmp <;> rfl

theorem root_mask_memory (s : MachineState) (n : Nat) (answer : BitVec 256)
    (target : s.getReg .x12=wordAddress (treeWord n)) (mask : s.getReg .x1=16383) (inside : n<2^24) :
    (applyMask (parentWritten s n answer) .x10 .x1).mem=(parentWritten s n (pad238 answer)).mem := by
  let shadow := s.setReg .x6 16383
  have here (x : BitVec 256) : (parentWritten s n x).mem=(parentWritten shadow n x).mem :=
    write_bits_memory_congr s shadow _ x rfl
  have copy : shadow.getReg .x12=wordAddress (treeWord n) := by
    simp [shadow,Opening.getReg_setReg,target]
  have key : shadow.getReg .x6=16383 := MachineState.getReg_setReg_eq (by decide)
  have old := t238_mask_memory shadow n answer copy key inside
  change (applyMask (parentWritten shadow n answer) .x31 .x6).mem=_ at old
  have wk (st : MachineState) (r : Reg) : (parentWritten st n answer).getReg r=st.getReg r :=
    writeBits_register ..
  rw [mask_effect _ _ _ (by decide) (by decide) (by decide) ((wk ..).trans key)] at old
  rw [mask_effect _ _ _ (by decide) (by decide) (by decide) ((wk ..).trans mask)]
  apply Eq.trans _ (old.trans (here _).symm)
  have addr := (wk s .x12).trans (target.trans (copy.symm.trans (wk shadow .x12).symm))
  simp only [storeMask,addr,MachineState.setWord32,MachineState.getHalfword,MachineState.setMem,
    MachineState.getMem,here]

end CommitGolfCandidate.W64.Hash
