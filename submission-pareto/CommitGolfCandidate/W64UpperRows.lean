import CommitGolfCandidate.W64UpperRun
import CommitGolfCandidate.TwoPermutationOpeningCopy

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64
open TwoPermutationPrototype TwoPermutationPrototype.Grouped
set_option Elab.async false
set_option autoImplicit false
attribute [local irreducible] execute t238Mask

theorem keeps (s : MachineState) (n : Nat) (y : BitVec 256) (r : Reg)
    (h10 : r≠.x10) (h12 : r≠.x12) (h31 : r≠.x31) :
    (after s n y).getReg r = s.getReg r := by
  simp only [after,execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg,
    Ne.symm h10,Ne.symm h12,h10,h12,false_and,ite_false,mask_keeps_register s n y r h31]

theorem next_regs (s : MachineState) (n : Nat) (y : BitVec 256) (r : ParentRegs s n) :
    ParentRegs (after s n y) (n+1) := by
  constructor
  · simp only [after,execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg,reduceCtorEq,
      ite_false,ite_true,mask_keeps_register _ _ _ .x10 (by decide),r.source]
    change wordAddress (treeWord (2*n)) + 64 = wordAddress (treeWord (2*(n+1)))
    change BitVec.ofNat 64 (8*treeWord (2*n))+BitVec.ofNat 64 64=_
    rw [←BitVec.ofNat_add];apply congrArg;unfold treeWord;omega
  · simp only [after,execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg,reduceCtorEq,
      ite_false,ite_true,mask_keeps_register _ _ _ .x12 (by decide),r.target]
    change BitVec.ofNat 64 (8*treeWord n)+BitVec.ofNat 64 32=BitVec.ofNat 64 (8*treeWord (n+1))
    rw [←BitVec.ofNat_add];apply congrArg;unfold treeWord;omega
  · exact (keeps s n y _ (by decide) (by decide) (by decide)).trans r.selector
  · exact (keeps s n y _ (by decide) (by decide) (by decide)).trans r.size
  · exact (keeps s n y _ (by decide) (by decide) (by decide)).trans r.primitive
  · exact (keeps s n y _ (by decide) (by decide) (by decide)).trans r.heap

theorem next_pc (s : MachineState) (n : Nat) (y : BitVec 256) (ip : Nat) (pc : s.pc=wordPC ip) :
    (after s n y).pc=wordPC (ip+6) := by
  unfold after t238Mask
  change (parentWritten s n y).pc+4+4+4+4+4=_
  rw [parentWritten,written_pc,pc]
  change BitVec.ofNat 64 (4096+4*ip)+4+4+4+4+4+4=BitVec.ofNat 64 (4096+4*(ip+6))
  rw [show 4096+4*(ip+6)=4096+4*ip+24 by omega,BitVec.ofNat_add]
  simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl

def rows : Nat → Nat → MachineState → OracleComp World MachineState
  | 0,_,s => pure s
  | k+1,n,s => do
    let y ← World.query (.inr (.inl (parentInput s n)))
    rows k (n+1) (after s n y)

theorem run_rows (d : Fin 16) (j n k fuel : Nat) (s : MachineState) (inside : j+k≤width d.val)
    (bound : n+k≤2^24) (r : ParentRegs s n) (mask : s.getReg .x6=16383)
    (pc : s.pc=wordPC (head d.val+6*j)) :
    let im := Artifact.submission.image .commit
    execute im (6*k+fuel) s true =
      (do let t ← rows k n s;let z ← execute im fuel t true;return z.charge (13*k) k) := by
  intro im
  induction k generalizing j n s with
  | zero => simp [rows,Execution.charge]
  | succ k ih =>
    rw [show 6*(k+1)+fuel=6+(6*k+fuel) by omega,
      row_execution im s n (6*k+fuel) _ pc (by omega) r mask (delivered_row d j (by omega))]
    simp only [rows,bind_assoc]
    apply bind_congr;intro y
    have ip : (after s n y).pc=wordPC (head d.val+6*(j+1)) := by
      rw [next_pc s n y _ pc];congr 1 <;> omega
    rw [ih (j+1) (n+1) (after s n y) (by omega) (by omega) (next_regs _ _ _ r)
      ((keeps _ _ _ .x6 (by decide) (by decide) (by decide)).trans mask) ip]
    simp only [bind_assoc,pure_bind];apply bind_congr;intro t;apply bind_congr;intro z
    apply congrArg pure;cases z;simp [Execution.charge];omega

end CommitGolfCandidate.W64.Upper
